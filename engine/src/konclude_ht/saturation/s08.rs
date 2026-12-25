//! `saturation::s08` — ATMOST / cardinality successor merging
//! (saturation port unit #8 of 12; manifest `03-saturation-calc.md`, "PU-SAT-8",
//! group G — the SHIQ-hard cardinality-merging core).
//!
//! Faithful port of the **group-G** methods of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp`
//! — the ATMOST/at-most successor-merging machinery, including the group-G
//! `getInverseRole` / `createAncestorSuccessorMergingExtension` / merge-subset
//! predicates that the group-F unit (`s06`) explicitly excluded as belonging here.
//!
//! Methods (cpp order; the trailing `CCalculationAlgorithmContextBase*` elided):
//!   * `getInverseRole`                                      [1175–1197]  (LIVE)
//!   * `createAncestorSuccessorMergingExtension`             [1202–1292]
//!   * `isLinkedIndividualSuccessorNodeMergingSubset(data)`  [1335–1339]
//!   * `isLinkedIndividualSuccessorNodeMergingSubset(nodes)` [1343–1366]  `_for_nodes`
//!   * `isSuccessorCreationRoleMergingSubset(linker)`        [1370–1380]
//!   * `isSuccessorCreationRoleMergingSubset(role)`          [1382–1391]  `_for_role`
//!   * `isIndividualNodeLabelMergingSubset`                  [1393–1416]
//!   * (`deactivateSubsetMergeableSuccessorLinks` [1421–1473] removed: unused dead code)
//!   * `markNominalATMOSTRestrictedAncestorsAsInsufficient`  [2824–2848]
//!   * `markATMOSTRestrictedAncestorsAsInsufficient`         [2852–2930]
//!   * `collectATMOSTConceptRelevantSuccessors`              [3779–3961]
//!   * `tryATMOSTConceptSuccessorMerging`                    [3969–4027]
//!   * `reconnectMergedLinkedSuccessors`                     [4034–4131]
//!   * `testMergedSuccessorLinkingProblematic`               [4136–4247]
//!   * `tryIndividiualATMOSTConceptSuccessorMerging`         [4250–4453]  (C++ typo preserved)
//!   * `isIndividualSuccessorLinkCardinalityMergeable(data)` [4467–4471]
//!   * `isIndividualSuccessorLinkCardinalityMergeable(nodes)`[4473–4493] `_for_nodes`
//!   * `getSuccessorLinkSimplyMergeableCardinalityCount`     [4498–4580]
//!   * `isIndividualSuccessorLinkCardinalityExtendedMergeable(data)`  [4599–4603]
//!   * `isIndividualSuccessorLinkCardinalityExtendedMergeable(nodes)` [4605–4635] `_for_nodes`
//!   * `getIndividualNodeQualifiedSuccessorCount`            [4637–4713]
//!   * `isIndividualNodeLabelMergingProblematic`             [4716–4803]
//!   * `getSuccessorLinkExtendedMergeableCardinalityCount`   [4808–4831]
//!
//! ## Context convention
//!
//! The saturation `.h` declares every method with the SHARED
//! `CCalculationAlgorithmContextBase* calcAlgContext` (NOT a distinct saturation
//! context), so per `PORT.md` the port threads
//! `calc_alg_context: &mut super::super::completion::context::CalculationAlgorithmContextBase`.
//! Saturation nodes resolve through `ctx.process_context().sat_node(id)` / `_mut`;
//! the per-test databox through `ctx.processing_data_box()` / `_mut`; the static
//! TBox/RBox roles/concepts through `ctx.ontology_arenas()`. The member back-handle
//! `mCalcAlgContext` aliases the passed `calcAlgContext` (same object); the port
//! routes all access through the parameter. Sibling methods are `self.x(...)`.
//!
//! KONCLUDE-PORT-NOTE[ownership]: each method is a member, so `&mut self`. A
//! `CIndividualSaturationProcessNode*&` in/out reference becomes `&mut SatNodeId`;
//! a by-value `CIndividualSaturationProcessNode*` becomes `SatNodeId`; `CRole*` →
//! `RoleId`. `cint64&` / `bool&` out-params become `&mut Cint64` / `&mut bool`;
//! a `CSaturationSuccessorData**` out-pointer stays opaque until the merge-distinct
//! containers are ported.
//!
//! KONCLUDE-PORT-NOTE[overload]: C++ overloads (Rust cannot) are disambiguated by
//! a suffix on the worker overload — `_for_nodes` (the explicit-node merge-subset /
//! cardinality-mergeable workers) and `_for_role` (the single-role creation-role
//! subset worker). The short dispatcher keeps the plain name and calls the worker,
//! mirroring the s06 `_for_succ_data` and completion-layer `_by_id` conventions.
//!
//! ## Deferral landscape
//!
//! Like the group-F unit, this whole cardinality-merging core sits on the
//! not-yet-ported **successor-extension / merging satellite tower** (no Rust struct
//! yet — only `process::stubs` / manifest markers). Every body but `getInverseRole`
//! immediately dereferences one or more of:
//!   * `CSaturationSuccessorData` (`mSuccIndiNode` / `mActiveCount` / `mSuccCount` /
//!     `mCreationRoleLinker` / `mVALUENominalConnection` / `mVALUENominalID` /
//!     `mSuccNodeDataMap`), `CLinkedRoleSaturationSuccessorData` / `...Hash`;
//!   * `CSaturationATMOSTSuccessorMergingData` / `CSaturationATMOSTSuccessorMergingHashData`
//!     (the merging worklist + found/mergeable/min cardinalities + distinct hash/set
//!     + remaining-mergeable-cardinality hash);
//!   * `CIndividualSaturationSuccessorLinkDataLinker` (the merge link-data chain) +
//!     `CSaturationIndividualNodeExtensionResolveData` / `...SuccessorExtensionData` /
//!     `...FUNCTIONALConceptsExtensionData`;
//!   * `CRoleBackwardSaturationPropagationHash(Data)` / `CBackwardSaturationPropagationLink`
//!     / `CBackwardSaturationPropagationReapplyDescriptor`;
//!   * `CReapplyConceptSaturationLabelSet` / `CConceptSaturationDescriptor` /
//!     `CCriticalPredecessorRoleCardinalityHash` / `CSaturationConceptDataItem` /
//!     `CConceptRoleBranchingTrigger`;
//! and on sibling methods owned by OTHER saturation units: `collectLinkedSuccessorNodes`,
//! `addConceptFilteredToIndividual`, `preprocessResolvedIndividualNode`,
//! `addNewLinkedExtensionProcessingRole`, `installBackwardPropagationLink`,
//! `getResolvedIndividualNodeExtension`, `getCorrectedNode`,
//! `updateDirectAddingIndividualStatusFlags`, `setInsufficientNodeOccured`,
//! `addCriticalConceptForDependentNodes`, `createIndividualSaturationSuccessorLinkDataLinker`,
//! `testAutomateTransitionOperandsAddable`.
//!
//! Following the convention (`s06`, `completion::u17`): each deferred method below
//! carries the faithful name + signature + context threading, and a `// W4-DEFER[api]`
//! body that transcribes the C++ control flow structurally so a later wave fills it
//! without re-reading the source. Unported satellite/sibling handles appear as
//! opaque `Cint64` (`INVALID` == the C++ `nullptr`). Logic is documented, never
//! dropped. Only `getInverseRole` (pure `CRole` model logic) is ported LIVE.
//!
//! ## Post-W4.5 reconcile status (saturation un-defer wave)
//!
//! Re-evaluated after the W4.5 saturation satellites + node-resolution +
//! dependency-factory landed: **no group-G method un-defers in this wave.** Every
//! body but `getInverseRole` still sits on at least one part of the merging tower
//! that is NOT yet ported, so all `// W4-DEFER[api]` bodies stay faithful skeletons.
//! The narrowed, still-missing blockers (what each remaining un-defer is waiting on):
//!   * the **ATMOST merging satellites** — `CSaturationATMOSTSuccessorMergingData` /
//!     `...HashData` (merged linked-successor hash, merge-distinct hash/set, the
//!     remaining-mergeable-cardinality hash) and the databox ATMOST-merging
//!     process-linker queue (`hasSaturationATMOSTMergingProcessLinker`);
//!   * the **ATMOST mutating merge surface** beyond subset deactivation —
//!     `increaseLinkedSuccessorCount` and the process-owned merge-distinct multimap
//!     view needed to wire the larger group-G bodies into live `tryIndividiual...`.
//!   * the **FUNCTIONAL/ALL successor-extension data** + `getRoleBackwardPropagationHash`
//!     + `CCriticalPredecessorRoleCardinalityHash` (all still opaque `Cint64` in sat1);
//!   * the **deep** `CReapplyConceptSaturationLabelSet` bodies (`containsConcept`,
//!     `getConceptDescriptorAndReapplyQueue`) — only simple accessors are ported;
//!   * the **status-flag masks** are now available on
//!     `IndividualSaturationProcessNodeStatusFlags` (see the focused sat1
//!     regression for `INDSATFLAGINSUFFICIENT` / `hasInsufficientFlag` /
//!     `hasClashedFlag`); no longer a group-G blocker.
//! No live (non-deferred) site calls these group-G methods, so the signatures stay
//! as-is until that coordinated reconcile.

#![allow(dead_code)]
#![allow(unused_variables)]

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::model::op::{
    CCALL, CCAND, CCAQAND, CCAQSOME, CCATLEAST, CCATMOST, CCATOM, CCBOTTOM, CCBRANCHAQAND,
    CCFS_AQALL_TYPE, CCFS_SOME_TYPE, CCF_ATLEAST, CCF_ATMOST, CCF_SELF, CCIMPLALL, CCIMPLAQAND,
    CCOR, CCSOME, CCSUB, CCTOP, CCVALUE,
};
use super::super::model::substrate::{Cint64, Id, INVALID};
use super::super::model::{ConceptId, NegLink, RoleChainId, RoleId};
use super::super::process::sat_node::IndividualSaturationProcessNodeStatusFlags;
use super::super::process::SatNodeId;
use super::satellites::{
    BackwardSaturationPropagationLink, BackwardSaturationPropagationLinkId,
    ConceptSaturationDescriptorId, ImplicationReapplyConceptSaturationDescriptorId,
    IndividualSaturationSuccessorLinkDataLinkerId, LinkedRoleSaturationSuccessorDataId,
    LinkedRoleSaturationSuccessorHashId, ReapplyConceptSaturationLabelSetId,
    SaturationSuccessorDataId,
};

const CCT_ATMOST: Cint64 = 1;

impl super::algorithm::SaturationTaskHandleAlgorithm {
    // =======================================================================
    // Inverse-role resolution (cpp 1175–1197). PORTED LIVE — pure CRole logic.
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getInverseRole`.
    /// cpp 1175–1197.
    ///
    /// Resolves `role`'s inverse: the explicit inverse if present, otherwise a
    /// negated (== inverse) entry of its inverse-equivalent-role list, otherwise a
    /// negated indirect super-role whose own indirect super-role list contains
    /// `role` negated (the role inverse reachable through the super-role lattice).
    /// Returns `RoleId::NONE` (== `nullptr`) when none is found.
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: the `CSortedNegLinker<CRole*>` chains are the
    /// model's `Vec<NegLink<RoleId>>`; each list is snapshotted with `.to_vec()`
    /// before iterating so the nested inner-role borrow does not alias the outer
    /// borrow of `calc_alg_context` (behaviour identical, matching `s03`).
    pub fn get_inverse_role(
        &mut self,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> RoleId {
        let mut inv_role: RoleId = calc_alg_context
            .ontology_arenas()
            .role(role)
            .get_inverse_role();
        if inv_role.is_none() {
            let inv_eq_role_list = calc_alg_context
                .ontology_arenas()
                .role(role)
                .get_inverse_equivalent_role_list()
                .to_vec();
            for inv_eq_role_linker_it in &inv_eq_role_list {
                if inv_role.is_some() {
                    break;
                }
                if inv_eq_role_linker_it.negated {
                    inv_role = inv_eq_role_linker_it.target;
                }
            }
        }
        if inv_role.is_none() {
            // KONCLUDE-PORT-NOTE[identity]: self-inclusive super-role list (see s02).
            let super_role_list = Self::saturation_indirect_super_roles(role, calc_alg_context);
            for inv_super_role_linker_it in &super_role_list {
                if inv_role.is_some() {
                    break;
                }
                if inv_super_role_linker_it.negated {
                    let inv_super_role = inv_super_role_linker_it.target;
                    // KONCLUDE-PORT-NOTE[identity]: self-inclusive super-role list (see s02).
                    let super_super_role_list =
                        Self::saturation_indirect_super_roles(inv_super_role, calc_alg_context);
                    for super_super_role_linker_it in &super_super_role_list {
                        if inv_role.is_some() {
                            break;
                        }
                        if super_super_role_linker_it.negated
                            && super_super_role_linker_it.target == role
                        {
                            inv_role = inv_super_role;
                        }
                    }
                }
            }
        }
        inv_role
    }

    /// Exact RBox implication check: returns `true` iff `sub_role ⊑* super_role`
    /// and every positive and negative indirect super-role of `super_role` is
    /// already an indirect super-role of `sub_role`. When true, an active
    /// `(sub_role, x, c)` edge on any node already supplies `(super_role, x, >=c)`
    /// and every super-role / backward propagation link of `super_role`.
    fn rbox_role_subsumes_all_super_roles(
        sub_role: RoleId,
        super_role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if sub_role.is_none() || super_role.is_none() {
            return false;
        }
        if sub_role == super_role {
            return true;
        }
        let sub_supers = Self::saturation_indirect_super_roles(sub_role, calc_alg_context);
        if !sub_supers
            .iter()
            .any(|l| !l.negated && l.target == super_role)
        {
            return false;
        }
        let sup_supers = Self::saturation_indirect_super_roles(super_role, calc_alg_context);
        sup_supers.iter().all(|s| sub_supers.contains(s))
    }

    // =======================================================================
    // Ancestor↔successor functional-merging extension (cpp 1202–1292).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::createAncestorSuccessorMergingExtension`.
    /// cpp 1202–1292.
    ///
    /// When a functional role forces a successor and an ancestor of `indiProcSatNode`
    /// to coincide, forwards the successor node's label onto the ancestor and rewires
    /// the ancestor's inverse-role successor links toward `indiProcSatNode` (adding
    /// extension successors on non-negated inverse-creation-super-roles, installing a
    /// backward-propagation link on negated ones), recording the forwarding on the
    /// successor's FUNCTIONAL-concepts extension data so it happens once per
    /// (ancestor, creation-role). Returns whether anything was newly forwarded.
    pub fn create_ancestor_successor_merging_extension(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        // `CIndividualSaturationProcessNode* succSatNode`
        succ_sat_node: SatNodeId,
        // `CIndividualSaturationProcessNode* ancSatNode`
        anc_sat_node: SatNodeId,
        // `CXNegLinker<CRole*>* creationRoleLinker` — satellite-owned linker.
        creation_role_linker: &[NegLink<RoleId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context
            .process_context()
            .sat_node(anc_sat_node)
            .indirect_status_flags
            .has_clashed_flag()
        {
            return false;
        }
        let mut anc_sat_node_ref = anc_sat_node;
        self.collect_linked_successor_nodes(&mut anc_sat_node_ref, calc_alg_context, INVALID);
        let inv_role = self.get_inverse_role(role, calc_alg_context);
        let anc_linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(anc_sat_node, true);
        let mut anc_succ_link_data = SaturationSuccessorDataId::NONE;
        if anc_linked_succ_hash.is_some() {
            let anc_succ_data = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(anc_linked_succ_hash)
                .get_linked_role_successor_data(inv_role);
            if anc_succ_data.is_some() {
                let indi_id = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node)
                    .get_individual_id();
                anc_succ_link_data = calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_data(anc_succ_data)
                    .get_successor_node_data_map()
                    .get(&indi_id)
                    .copied()
                    .unwrap_or(SaturationSuccessorDataId::NONE);
            }
        }

        if anc_succ_link_data.is_some()
            && calc_alg_context
                .process_context()
                .sat_succ_data(anc_succ_link_data)
                .get_active_count()
                >= 1
        {
            let anc_succ_count = calc_alg_context
                .process_context()
                .sat_succ_data(anc_succ_link_data)
                .succ_count
                .max(1);
            let mut updated = false;
            let func_con_ext_data = calc_alg_context
                .process_context_mut()
                .sat_node_functional_concepts_extension_data(succ_sat_node, true);
            if succ_sat_node != anc_sat_node
                && !calc_alg_context
                    .process_context()
                    .sat_indi_node_functional_concept_ext_data(func_con_ext_data)
                    .has_individual_node_forwarding_predecessor_merged_node(anc_sat_node)
            {
                let succ_con_set = calc_alg_context
                    .process_context()
                    .sat_node(succ_sat_node)
                    .reapply_con_sat_label_set;
                if succ_con_set.is_some() {
                    // w6: the chain as it stands now (newest first), then the
                    // automaton-lane members (none when the lane is off).
                    let succ_con_sat_des_list = calc_alg_context
                        .process_context()
                        .sat_label_descriptors_until(
                            succ_con_set,
                            ConceptSaturationDescriptorId::NONE,
                        );
                    for con_sat_des_it in succ_con_sat_des_list {
                        let (concept, negation) = {
                            let con_sat_des_ref = calc_alg_context
                                .process_context()
                                .con_sat_desc(con_sat_des_it);
                            (con_sat_des_ref.get_concept(), con_sat_des_ref.get_negation())
                        };
                        let mut anc_node_ref = anc_sat_node;
                        self.add_concept_filtered_to_individual(
                            concept,
                            negation,
                            &mut anc_node_ref,
                            calc_alg_context,
                        );
                    }
                }
                calc_alg_context
                    .process_context_mut()
                    .sat_node_mut(succ_sat_node)
                    .add_copy_depending_individual_node_linker(NegLink {
                        target: anc_sat_node,
                        negated: false,
                    });
                self.preprocess_resolved_individual_node(anc_sat_node, calc_alg_context);
            }

            let mut anc_links_updated = false;
            for creation_role_linker_it in creation_role_linker.iter().copied() {
                if !creation_role_linker_it.negated {
                    let creation_role = creation_role_linker_it.target;
                    let (already_merged, prev_forwarded_count) = {
                        let ext = calc_alg_context
                            .process_context()
                            .sat_indi_node_functional_concept_ext_data(func_con_ext_data);
                        (
                            ext.has_individual_node_forwarding_predecessor_merged(
                                anc_sat_node,
                                creation_role,
                            ),
                            ext.get_individual_node_forwarding_predecessor_merged_count(
                                anc_sat_node,
                                *indi_proc_sat_node,
                                creation_role,
                            ),
                        )
                    };
                    let inv_creation_role =
                        self.get_inverse_role(creation_role, calc_alg_context);
                    let needs_link_or_card_bump =
                        inv_creation_role.is_some() && prev_forwarded_count < anc_succ_count;
                    if !already_merged || needs_link_or_card_bump {
                        updated = true;
                        {
                            let ext = calc_alg_context
                                .process_context_mut()
                                .sat_indi_node_functional_concept_ext_data_mut(func_con_ext_data);
                            if !already_merged {
                                ext.set_individual_node_forwarding_predecessor_merged(
                                    anc_sat_node,
                                    creation_role,
                                );
                            }
                            if needs_link_or_card_bump {
                                ext.set_individual_node_forwarding_predecessor_merged_count(
                                    anc_sat_node,
                                    *indi_proc_sat_node,
                                    creation_role,
                                    anc_succ_count,
                                );
                            }
                        }
                        if needs_link_or_card_bump {
                            // Exact RBox identity only (a48 MINOR-2: removed the
                            // `687c4e8b2` `already_covered_by_own_link` shortcut
                            // that skipped strict sub-role covers and hid OLDER-A).
                            // When `inv_role ⊑* inv_creation_role` (and every
                            // super-role of `inv_creation_role` is already a
                            // super-role of `inv_role`), the active `(inv_role, x)`
                            // edge at `anc_succ_count` already implies
                            // `(inv_creation_role, x)` on `anc_sat_node` and on
                            // every dependent without adding any new role obligation.
                            let inv_role_implies_ext = Self::rbox_role_subsumes_all_super_roles(
                                inv_role,
                                inv_creation_role,
                                calc_alg_context,
                            );
                            if inv_role_implies_ext {
                                debug_assert!(
                                    calc_alg_context
                                        .process_context()
                                        .linked_role_successor_hash_has_active_linked_successor(
                                            anc_linked_succ_hash,
                                            inv_creation_role,
                                            *indi_proc_sat_node,
                                            None,
                                            anc_succ_count,
                                        ),
                                    "RBox identity inv_role ⊑* inv_creation_role requires active (inv_creation_role, succ) >= anc_succ_count"
                                );
                                self.register_multiple_cardinality_successor_link(
                                    anc_sat_node,
                                    *indi_proc_sat_node,
                                    anc_succ_count,
                                    calc_alg_context,
                                );
                            } else {
                                let already_all_resolved = self
                                    .try_bump_already_all_resolved_extension_successor(
                                        anc_sat_node,
                                        inv_creation_role,
                                        *indi_proc_sat_node,
                                        anc_succ_count,
                                        calc_alg_context,
                                    );
                                if already_all_resolved == Some(true) {
                                    anc_links_updated = true;
                                }
                                // KONCLUDE-PORT-NOTE[identity]: self-inclusive super-role list (see s02).
                                let inv_creation_super_roles =
                                    Self::saturation_indirect_super_roles(
                                        inv_creation_role,
                                        calc_alg_context,
                                    );
                                // Exact already-active check (`Some(inv_creation_role)`, NOT `None`,
                                // so a strict sub-role `s ⊑ inv_creation_role` never matches and
                                // `a48 MINOR-2` cannot recur): if every positive super-role bucket
                                // on `anc_sat_node` already holds `*indi_proc_sat_node` with exact
                                // creation role `inv_creation_role` at `>= anc_succ_count`, mutating
                                // `anc_linked_succ_hash` and re-queuing `anc_sat_node` is a no-op.
                                // We still install negated backward links and ALWAYS record the
                                // obligation for DP-3 verification below.
                                let already_exact_active_all_supers =
                                    already_all_resolved.is_none()
                                        && inv_creation_super_roles.iter().all(|l| {
                                            l.negated
                                                || calc_alg_context
                                                    .process_context()
                                                    .linked_role_successor_hash_has_active_linked_successor(
                                                        anc_linked_succ_hash,
                                                        l.target,
                                                        *indi_proc_sat_node,
                                                        Some(inv_creation_role),
                                                        anc_succ_count,
                                                    )
                                        });
                                for inv_creation_super_role_it in inv_creation_super_roles {
                                    let creation_super_role = inv_creation_super_role_it.target;
                                    if !inv_creation_super_role_it.negated {
                                        if already_all_resolved.is_none()
                                            && !already_exact_active_all_supers
                                        {
                                            calc_alg_context
                                                .process_context_mut()
                                                .linked_role_successor_hash_add_extension_successor(
                                                    anc_linked_succ_hash,
                                                    creation_super_role,
                                                    *indi_proc_sat_node,
                                                    inv_creation_role,
                                                    anc_succ_count,
                                                );
                                            anc_links_updated = true;
                                            let mut anc_node_ref = anc_sat_node;
                                            self.add_new_linked_extension_processing_role(
                                                creation_super_role,
                                                &mut anc_node_ref,
                                                true,
                                                true,
                                                calc_alg_context,
                                            );
                                        }
                                    } else if prev_forwarded_count == 0 {
                                        let mut back_prop_link =
                                            BackwardSaturationPropagationLink::new();
                                        back_prop_link.init_backward_propagation_link(
                                            anc_sat_node,
                                            creation_super_role,
                                        );
                                        let back_prop_link = calc_alg_context
                                            .process_context_mut()
                                            .alloc_backward_sat_prop_link(back_prop_link);
                                        self.install_backward_propagation_link(
                                            anc_sat_node,
                                            *indi_proc_sat_node,
                                            creation_super_role,
                                            back_prop_link,
                                            true,
                                            false,
                                            calc_alg_context,
                                        );
                                    } else {
                                        self.record_predecessor_merge_recheck(
                                            *indi_proc_sat_node,
                                            creation_super_role,
                                            anc_sat_node,
                                            calc_alg_context,
                                        );
                                    }
                                }
                                if already_all_resolved.is_none() {
                                    self.register_multiple_cardinality_successor_link(
                                        anc_sat_node,
                                        *indi_proc_sat_node,
                                        anc_succ_count,
                                        calc_alg_context,
                                    );
                                }
                                // Unconditionally record the new strict role obligation
                                // on `anc_sat_node` so the monotone post-fixpoint
                                // verifier checks both `anc_sat_node` itself (OLDER-A)
                                // and all its transitive copy/merge dependents (OLDER-1).
                                self.record_predecessor_merged_extension_on_node(
                                    anc_sat_node,
                                    inv_role,
                                    inv_creation_role,
                                    *indi_proc_sat_node,
                                    anc_succ_count,
                                    calc_alg_context,
                                );
                            }
                        }
                    }
                }
            }
            if anc_links_updated
                && (self.has_critical_atmost
                    || calc_alg_context
                        .process_context()
                        .sat_node(anc_sat_node)
                        .direct_status_flags
                        .get_flags()
                        & IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYRESTRICTED
                        != 0)
            {
                self.mark_reopen_for_critical_recheck(calc_alg_context);
            }
            return updated;
        }
        false
    }

    /// Check whether `target_sat_node` already resolved `(succ_sat_node, inv_creation_role)`
    /// through its ALL-concept successor extension to a distinct node `last_resolved != succ_sat_node`.
    ///
    /// If so, raw `succ_sat_node` was already deactivated and replaced by `last_resolved`
    /// (carrying all of `target_sat_node`'s `∀` fillers). Re-inserting raw `succ_sat_node` into
    /// `linked_succ_hash` would revive an un-extended successor that `update_successor_role_all_concepts_extensions`
    /// will not re-queue when cardinality and `∀` concepts are unchanged, falsely tripping
    /// `is_critical_all_concept_descriptor_insufficient`. Instead, raise `required_successor_cardinality`
    /// on the existing ALL-extension record and re-queue extension processing only if the
    /// required cardinality increased.
    fn try_bump_already_all_resolved_extension_successor(
        &mut self,
        target_sat_node: SatNodeId,
        inv_creation_role: RoleId,
        succ_sat_node: SatNodeId,
        anc_succ_count: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Option<bool> {
        let succ_ext = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(target_sat_node, false);
        if succ_ext.is_none() {
            return None;
        }
        let all_ext = calc_alg_context
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, false);
        if all_ext.is_none() {
            return None;
        }
        let linked_succ_indi_all_ext = calc_alg_context
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(
                all_ext,
                succ_sat_node,
                false,
            );
        if linked_succ_indi_all_ext.is_none() {
            return None;
        }
        let all_con_succ_ext_data = calc_alg_context
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(
                linked_succ_indi_all_ext,
                inv_creation_role,
                false,
            );
        if all_con_succ_ext_data.is_none() {
            return None;
        }
        let (last_resolved, prev_req) = {
            let ext = calc_alg_context
                .process_context()
                .sat_successor_all_concept_ext_data(all_con_succ_ext_data);
            (
                ext.get_last_resolved_individual_node(),
                ext.get_required_successor_cardinality(),
            )
        };
        if last_resolved.is_none() || last_resolved == succ_sat_node {
            return None;
        }
        debug_assert!(
            last_resolved.is_some() && last_resolved != succ_sat_node,
            "try_bump_already_all_resolved invariant: ALL-extension resolved to distinct node"
        );
        let card_raised = prev_req < anc_succ_count;
        if card_raised {
            calc_alg_context
                .process_context_mut()
                .sat_successor_all_concept_ext_data_mut(all_con_succ_ext_data)
                .add_required_successor_cardinality(anc_succ_count);
            if !calc_alg_context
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
            let mut node_ref = target_sat_node;
            self.add_successor_extension_to_processing_queue(&mut node_ref, calc_alg_context);
        }
        if anc_succ_count > 1 {
            self.register_multiple_cardinality_successor_link(
                target_sat_node,
                last_resolved,
                anc_succ_count,
                calc_alg_context,
            );
        }
        Some(card_raised)
    }

    pub(super) fn has_predecessor_merged_extension_link(
        &self,
        node: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if node.is_none() {
            return false;
        }
        let pc = calc_alg_context.process_context();
        let ext = pc.sat_node(node).indi_extension_data;
        if ext.is_none() {
            return false;
        }
        let linked = pc.indi_sat_node_ext_data(ext).linked_role_succ_hash;
        linked.is_some()
            && pc
                .linked_role_sat_succ_hash(linked)
                .has_predecessor_merged_extension_link
    }

    /// Record that `origin_sat_node` received a genuinely new predecessor-merge
    /// extension link `(inv_creation_role, succ_node, req_count)` triggered by
    /// `origin_sat_node`'s active `(inv_role, succ_node)` edge.
    ///
    /// Read `(has_label_set, concept_count, descriptor_chain_head)` for `node` in O(1).
    #[inline]
    pub(super) fn sat_node_label_count_and_head(
        node: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> (bool, Cint64, ConceptSaturationDescriptorId) {
        if node.is_none() {
            return (false, 0, ConceptSaturationDescriptorId::NONE);
        }
        let pc = calc_alg_context.process_context();
        let ls = pc.sat_node(node).reapply_con_sat_label_set;
        if ls.is_none() {
            (false, 0, ConceptSaturationDescriptorId::NONE)
        } else {
            let ls_ref = pc.reapply_con_sat_label_set(ls);
            (
                true,
                ls_ref.get_concept_count(),
                ls_ref.get_concept_saturation_description_linker(),
            )
        }
    }

    /// Record an exact monotonicity certificate `(src, dep) -> (c_src, head_src)`
    /// certifying that `is_individual_node_label_merging_subset(src, dep, true)`
    /// holds right now with `dep` having an allocated label set.
    pub(super) fn record_predecessor_merged_extension_dep_verified(
        &mut self,
        src: SatNodeId,
        dep: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if src.is_none() || dep.is_none() || src == dep {
            return;
        }
        let (_, src_count, src_head) = Self::sat_node_label_count_and_head(src, calc_alg_context);
        let (dep_has, dep_count, _) = Self::sat_node_label_count_and_head(dep, calc_alg_context);
        if !dep_has || src_count > dep_count {
            return;
        }
        #[cfg(debug_assertions)]
        debug_assert!(
            self.is_individual_node_label_merging_subset(src, dep, true, calc_alg_context),
            "extra_dep_verified_src_count invariant violated at registration ({:?} -> {:?})",
            src,
            dep
        );
        self.predecessor_merged_extension_dep_verified_src_count
            .entry((src, dep))
            .and_modify(|entry| {
                if src_count >= entry.0 {
                    *entry = (src_count, src_head);
                }
            })
            .or_insert((src_count, src_head));
    }

    /// Exact check for `is_individual_node_label_merging_subset(src, dep, true)` on
    /// an `extra_dep_edges` entry using an optional monotonicity certificate
    /// `(ver_count, ver_head)` recorded when `L(src) <= L(dep)` was proven.
    ///
    /// Returns `(is_subset, path_kind)` where `path_kind` is:
    /// - `0`: exact O(1) skip (`count_now == ver_count && head_now == ver_head`)
    /// - `1`: incremental prefix scan (`count_now > ver_count`, scanned only newly prepended concepts)
    /// - `2`: full `is_individual_node_label_merging_subset` scan.
    fn is_extra_dep_label_subset_with_verified(
        &mut self,
        src: SatNodeId,
        dep: SatNodeId,
        verified: Option<(Cint64, ConceptSaturationDescriptorId)>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> (bool, u8) {
        if let Some((ver_count, ver_head)) = verified {
            let (_, src_count, src_head) =
                Self::sat_node_label_count_and_head(src, calc_alg_context);
            let (dep_has, dep_count, _) =
                Self::sat_node_label_count_and_head(dep, calc_alg_context);
            if dep_has {
                debug_assert!(
                    src_count >= ver_count,
                    "saturation label concept_count decreased on {:?}: {} < {}",
                    src,
                    src_count,
                    ver_count
                );
                if src_count == ver_count && src_head == ver_head {
                    #[cfg(debug_assertions)]
                    debug_assert!(
                        self.is_individual_node_label_merging_subset(
                            src,
                            dep,
                            true,
                            calc_alg_context
                        ),
                        "DP-3 extra_dep_edges exact O(1) skip mismatch on ({:?} -> {:?}): ver=({}, {:?})",
                        src,
                        dep,
                        ver_count,
                        ver_head
                    );
                    return (true, 0);
                }
                if src_count > ver_count {
                    let fast_opt = if src_count > dep_count {
                        Some(false)
                    } else {
                        let dep_con_set = calc_alg_context
                            .process_context()
                            .sat_node(dep)
                            .reapply_con_sat_label_set;
                        let delta = src_count - ver_count;
                        let mut cur = src_head;
                        let mut steps: Cint64 = 0;
                        let mut prefix_ok = true;
                        while cur.is_some() && cur != ver_head && steps < delta {
                            let (concept, negation, con_code, next_des) = {
                                let pc = calc_alg_context.process_context();
                                let con_des_ref = pc.con_sat_desc(cur);
                                let concept = con_des_ref.get_concept();
                                let negation = con_des_ref.get_negation();
                                let con_code = calc_alg_context
                                    .ontology_arenas()
                                    .concept(concept)
                                    .get_operator_code();
                                (
                                    concept,
                                    negation,
                                    con_code,
                                    con_des_ref.get_next_concept_desciptor(),
                                )
                            };
                            let check_containment = (!negation
                                && con_code != CCAND
                                && con_code != CCAQAND
                                && con_code != CCIMPLAQAND
                                && con_code != CCBRANCHAQAND)
                                || (negation && con_code != CCOR);
                            if check_containment
                                && Self::sat_label_set_contains_concept_get_negation(
                                    dep_con_set,
                                    concept,
                                    calc_alg_context,
                                ) != Some(negation)
                            {
                                prefix_ok = false;
                                break;
                            }
                            cur = next_des;
                            steps += 1;
                        }
                        if !prefix_ok {
                            Some(false)
                        } else if cur == ver_head && steps == delta {
                            Some(true)
                        } else {
                            None
                        }
                    };
                    if let Some(fast_res) = fast_opt {
                        #[cfg(debug_assertions)]
                        debug_assert_eq!(
                            fast_res,
                            self.is_individual_node_label_merging_subset(
                                src,
                                dep,
                                true,
                                calc_alg_context
                            ),
                            "DP-3 extra_dep_edges incremental prefix scan mismatch on ({:?} -> {:?}): ver=({}, {:?}), now=({}, {:?})",
                            src,
                            dep,
                            ver_count,
                            ver_head,
                            src_count,
                            src_head
                        );
                        return (fast_res, 1);
                    }
                }
            }
        }
        (
            self.is_individual_node_label_merging_subset(src, dep, true, calc_alg_context),
            2,
        )
    }

    /// Sets `has_predecessor_merged_extension_link` immediately so merge/exemption
    /// rules treat `origin_sat_node` conservatively during saturation, and queues
    /// `(origin_sat_node, inv_role, inv_creation_role, succ_node, req_count)` for
    /// the bounded post-fixpoint verifier `verify_predecessor_merged_extension_copy_dependents`.
    pub(super) fn record_predecessor_merged_extension_on_node(
        &mut self,
        origin_sat_node: SatNodeId,
        inv_role: RoleId,
        inv_creation_role: RoleId,
        succ_node: SatNodeId,
        req_count: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if origin_sat_node.is_none()
            || inv_role.is_none()
            || inv_creation_role.is_none()
            || succ_node.is_none()
        {
            return;
        }
        let origin_linked = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(origin_sat_node, true);
        let mut flipped_predecessor_merged_flag = false;
        if origin_linked.is_some() {
            let hash_mut = calc_alg_context
                .process_context_mut()
                .linked_role_sat_succ_hash_mut(origin_linked);
            if !hash_mut.has_predecessor_merged_extension_link {
                hash_mut.has_predecessor_merged_extension_link = true;
                flipped_predecessor_merged_flag = true;
            }
        }
        if flipped_predecessor_merged_flag
            && (self.has_critical_atmost
                || calc_alg_context
                    .process_context()
                    .sat_node(origin_sat_node)
                    .direct_status_flags
                    .get_flags()
                    & IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYRESTRICTED
                    != 0)
        {
            self.mark_reopen_for_critical_recheck(calc_alg_context);
        }
        self.predecessor_merged_extension_records.push((
            origin_sat_node,
            inv_role,
            inv_creation_role,
            succ_node,
            req_count,
        ));
    }

    /// Read-only check whether `dep` has any uncollected existential /
    /// cardinality / role-assertion successor links beyond what `dep_linked`
    /// already indexed. If `true`, `dep_linked` may be missing successors or
    /// higher cardinalities and cannot be trusted for uniqueness/multiplicity.
    fn dep_has_uncollected_successor_links(
        dep: SatNodeId,
        dep_linked: LinkedRoleSaturationSuccessorHashId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        let (last_role_assert, last_examined) = if dep_linked.is_some() {
            let hash = pc.linked_role_sat_succ_hash(dep_linked);
            (
                hash.get_last_examined_role_assertion_linker(),
                hash.get_last_examined_concept_descriptor(),
            )
        } else {
            (
                super::super::model::substrate::INVALID,
                ConceptSaturationDescriptorId::NONE,
            )
        };
        if dep_linked.is_some() {
            if pc.sat_node_ext_role_assertion_linker(dep).raw != last_role_assert {
                return true;
            }
        } else if pc.sat_node_ext_role_assertion_linker(dep).is_some() {
            return true;
        }
        let con_set = pc.sat_node(dep).reapply_con_sat_label_set;
        if con_set.is_none() {
            return false;
        }
        let mut it = pc
            .reapply_con_sat_label_set(con_set)
            .get_concept_saturation_description_linker();
        let arenas = calc_alg_context.ontology_arenas();
        let concept_count = arenas.concept_count() as usize;
        let desc_count = pc.con_sat_desc_count();
        while it.is_some() && it != last_examined {
            if it.index() >= desc_count {
                return true;
            }
            let desc = pc.con_sat_desc(it);
            let concept = desc.get_concept();
            let neg = desc.get_negation();
            if concept.is_some() && concept.index() < concept_count {
                let op = arenas.concept(concept).get_operator_code();
                if (!neg && matches!(op, CCSOME | CCAQSOME | CCATLEAST | CCVALUE))
                    || (neg && matches!(op, CCALL | CCATMOST))
                {
                    return true;
                }
            }
            it = desc.get_next_concept_desciptor();
        }
        false
    }

    /// Active non-nominal `succ_count` of `(role, target)` in `dep_linked`, if present.
    fn dep_active_successor_count(
        dep_linked: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        target: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<Cint64> {
        let pc = calc_alg_context.process_context();
        let role_data = pc
            .linked_role_sat_succ_hash(dep_linked)
            .get_linked_role_successor_data(role);
        if role_data.is_none() {
            return None;
        }
        let target_id = pc.sat_node(target).get_individual_id();
        let &sd_id = pc
            .linked_role_sat_succ_data(role_data)
            .get_successor_node_data_map()
            .get(&target_id)?;
        if sd_id.is_none() {
            return None;
        }
        let sd = pc.sat_succ_data(sd_id);
        if sd.active_count >= 1 && !sd.value_nominal_connection && sd.succ_indi_node == target {
            Some(sd.succ_count.max(1))
        } else {
            None
        }
    }

    /// Returns `Some(smallvec)` of all active non-nominal `(succ_node, max_succ_count)`
    /// entries under `role` in `dep_linked` (deduplicated and canonically sorted by
    /// `SatNodeId::raw`), or `None` if ANY active entry is a value/nominal connection
    /// or lacks a valid `succ_indi_node` (fail-closed).
    fn dep_active_role_successors(
        dep_linked: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<smallvec::SmallVec<[(SatNodeId, Cint64); 4]>> {
        let pc = calc_alg_context.process_context();
        let role_data = pc
            .linked_role_sat_succ_hash(dep_linked)
            .get_linked_role_successor_data(role);
        if role_data.is_none() {
            return Some(smallvec::SmallVec::new());
        }
        let mut out: smallvec::SmallVec<[(SatNodeId, Cint64); 4]> = smallvec::SmallVec::new();
        for &sd_id in pc
            .linked_role_sat_succ_data(role_data)
            .get_successor_node_data_map()
            .values()
        {
            if sd_id.is_none() {
                continue;
            }
            let sd = pc.sat_succ_data(sd_id);
            if sd.active_count < 1 {
                continue;
            }
            if sd.value_nominal_connection || sd.succ_indi_node.is_none() {
                return None;
            }
            let cnt = sd.succ_count.max(1);
            if let Some((_, prev_cnt)) = out.iter_mut().find(|(n, _)| *n == sd.succ_indi_node) {
                *prev_cnt = (*prev_cnt).max(cnt);
            } else {
                out.push((sd.succ_indi_node, cnt));
            }
        }
        out.sort_unstable_by_key(|(n, _)| n.raw);
        Some(out)
    }

    /// Returns `Some(vec)` of active non-nominal `(succ_node, positive_creation_roles)`
    /// entries under `role` in `linked`, or `None` if any active entry is a nominal/value
    /// connection, lacks a valid `succ_indi_node`, or has no positive creation roles.
    fn dep_active_role_successors_with_creation_roles(
        linked: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<smallvec::SmallVec<[(SatNodeId, smallvec::SmallVec<[RoleId; 2]>); 4]>> {
        let pc = calc_alg_context.process_context();
        let role_data = pc
            .linked_role_sat_succ_hash(linked)
            .get_linked_role_successor_data(role);
        if role_data.is_none() {
            return Some(smallvec::SmallVec::new());
        }
        let mut out: smallvec::SmallVec<[(SatNodeId, smallvec::SmallVec<[RoleId; 2]>); 4]> =
            smallvec::SmallVec::new();
        for &sd_id in pc
            .linked_role_sat_succ_data(role_data)
            .get_successor_node_data_map()
            .values()
        {
            if sd_id.is_none() {
                continue;
            }
            let sd = pc.sat_succ_data(sd_id);
            if sd.active_count < 1 {
                continue;
            }
            if sd.value_nominal_connection || sd.succ_indi_node.is_none() {
                return None;
            }
            let mut crs: smallvec::SmallVec<[RoleId; 2]> = smallvec::SmallVec::new();
            for (link, _) in pc.creation_roles_with_counts_iter(sd.creation_role_linker) {
                if !link.negated && link.target.is_some() && !crs.contains(&link.target) {
                    crs.push(link.target);
                }
            }
            if crs.is_empty() {
                return None;
            }
            out.push((sd.succ_indi_node, crs));
        }
        out.sort_unstable_by_key(|(n, _)| n.raw);
        Some(out)
    }

    /// True iff `node_a` and `node_b` carry at least one complementary signed concept
    /// pair (`+C` in one, `-C` in the other) in their deterministic saturation label
    /// sets, proving `L(node_a)^I ∩ L(node_b)^I = ∅` in every model `I`.
    fn labels_have_complementary_concept(
        node_a: SatNodeId,
        node_b: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if node_a == node_b || node_a.is_none() || node_b.is_none() {
            return false;
        }
        let pc = calc_alg_context.process_context();
        let set_a = pc.sat_node(node_a).reapply_con_sat_label_set;
        let set_b = pc.sat_node(node_b).reapply_con_sat_label_set;
        if set_a.is_none() || set_b.is_none() {
            return false;
        }
        let (iter_set, lookup_set) = if pc.reapply_con_sat_label_set(set_a).get_concept_count()
            <= pc.reapply_con_sat_label_set(set_b).get_concept_count()
        {
            (set_a, set_b)
        } else {
            (set_b, set_a)
        };
        // w6: the chain, then the automaton-lane members (none when the lane is off).
        for desc_it in pc.sat_label_descriptors_until(iter_set, ConceptSaturationDescriptorId::NONE)
        {
            let desc = pc.con_sat_desc(desc_it);
            let concept = desc.get_concept();
            let neg = desc.get_negation();
            if let Some(other_neg) = Self::sat_label_set_contains_concept_get_negation(
                lookup_set,
                concept,
                calc_alg_context,
            ) {
                if other_neg != neg {
                    return true;
                }
            }
        }
        false
    }

    /// True iff `node` has a direct at-most cardinality restriction (`CCATMOST`
    /// positive or `CCATLEAST` negative) either via its direct status flag or
    /// in its deterministic saturation label set.
    fn dep_has_cardinality_restriction(
        node: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if node.is_none() {
            return true;
        }
        let pc = calc_alg_context.process_context();
        let sn = pc.sat_node(node);
        if sn.direct_status_flags.has_flags_code(
            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYRESTRICTED,
            false,
        ) {
            return true;
        }
        let ls = sn.reapply_con_sat_label_set;
        if ls.is_none() {
            return false;
        }
        let onto = calc_alg_context.ontology_arenas();
        let mut desc_it = pc
            .reapply_con_sat_label_set(ls)
            .get_concept_saturation_description_linker();
        while desc_it.is_some() {
            let desc = pc.con_sat_desc(desc_it);
            let concept = desc.get_concept();
            if concept.is_some() {
                let op = onto.concept(concept).get_operator_code();
                let neg = desc.get_negation();
                if (!neg && op == CCATMOST) || (neg && op == CCATLEAST) {
                    return true;
                }
            }
            desc_it = desc.get_next_concept_desciptor();
        }
        false
    }

    #[inline]
    fn verify_shuffle_next(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn verify_shuffle_slice<T>(slice: &mut [T], rng: &mut Option<u64>) {
        if let Some(state) = rng.as_mut() {
            let n = slice.len();
            if n <= 1 {
                return;
            }
            for i in (1..n).rev() {
                let j = (Self::verify_shuffle_next(state) as usize) % (i + 1);
                slice.swap(i, j);
            }
        }
    }

    /// Read-only check whether `target_sat_node` already resolved `(succ_sat_node, inv_creation_role)`
    /// via ALL-extension to a distinct node `last_resolved != succ_sat_node` at `>= req_count`.
    fn has_already_all_resolved_extension_successor(
        target_sat_node: SatNodeId,
        inv_creation_role: RoleId,
        succ_sat_node: SatNodeId,
        req_count: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let succ_ext = calc_alg_context
            .process_context_mut()
            .sat_node_ext_successor_extension_data(target_sat_node, false);
        if succ_ext.is_none() {
            return false;
        }
        let all_ext = calc_alg_context
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, false);
        if all_ext.is_none() {
            return false;
        }
        let linked_succ_indi_all_ext = calc_alg_context
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(
                all_ext,
                succ_sat_node,
                false,
            );
        if linked_succ_indi_all_ext.is_none() {
            return false;
        }
        let all_con_succ_ext_data = calc_alg_context
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(
                linked_succ_indi_all_ext,
                inv_creation_role,
                false,
            );
        if all_con_succ_ext_data.is_none() {
            return false;
        }
        let ext = calc_alg_context
            .process_context()
            .sat_successor_all_concept_ext_data(all_con_succ_ext_data);
        let last_resolved = ext.get_last_resolved_individual_node();
        last_resolved.is_some()
            && last_resolved != succ_sat_node
            && ext.get_required_successor_cardinality() >= req_count
    }

    /// Complete missing backward-propagation links on copy-dependent nodes of
    /// predecessor-merged origins before DP-3 runs.
    ///
    /// When `copy_individual_saturation_node_data` copies an origin node whose
    /// `∃inv_role.u` concepts were already popped from its process queue, the
    /// copy `dep` collects `(inv_role, u)` into its own `linked_role_succ_hash`
    /// without installing a `BackwardSaturationPropagationLink(dep, role)` on
    /// `u`. Consequently `u`'s functional predecessor-merge never forwards its
    /// sub-role links `(inv_creation_role, u)` onto `dep`, leaving `dep` unable
    /// to fire `∀inv_creation_role.C` on `u`.
    ///
    /// Installing `BackwardSaturationPropagationLink(dep, role)` on `u` whenever
    /// `dep` already holds an active non-nominal `(inv_role, u)` edge and `u`
    /// has an active `role`-successor with an unforwarded sub-role is identical
    /// to what `apply_some_rule` does on direct creation (100% sound under SROIQ
    /// functional-role semantics) and lets saturation itself reach a complete
    /// fixpoint before the unchanged read-only DP-3 verifier certifies it.
    pub(super) fn repair_missing_predecessor_merge_backward_links(
        &mut self,
        rechecked: &mut crate::fxhash::FxHashSet<(SatNodeId, SatNodeId, RoleId, Cint64)>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.predecessor_merged_extension_records.is_empty() {
            return false;
        }
        let trace_level: u8 = std::env::var("KM_SAT_PRED_TRACE")
            .ok()
            .map(|v| v.parse::<u8>().unwrap_or(1))
            .unwrap_or(0);
        let pair_cap = calc_alg_context
            .process_context()
            .sat_node_count()
            .saturating_mul(8)
            .max(8192);

        // Group distinct origins per `inv_role`.
        let mut origins_by_inv_role: crate::fxhash::FxHashMap<RoleId, Vec<SatNodeId>> =
            crate::fxhash::FxHashMap::default();
        for &(origin, inv_role, _, _, _) in &self.predecessor_merged_extension_records {
            if origin.is_some() && inv_role.is_some() {
                origins_by_inv_role.entry(inv_role).or_default().push(origin);
            }
        }
        let mut inv_roles: Vec<RoleId> = origins_by_inv_role.keys().copied().collect();
        inv_roles.sort_unstable_by_key(|r| r.raw);

        let mut installed_count: usize = 0;
        let mut rechecked_count: usize = 0;
        let mut visited_pairs: usize = 0;

        for inv_role in inv_roles {
            let role = self.get_inverse_role(inv_role, calc_alg_context);
            if role.is_none() {
                continue;
            }
            let Some(mut queue) = origins_by_inv_role.remove(&inv_role) else {
                continue;
            };
            queue.sort_unstable_by_key(|n| n.raw);
            queue.dedup();
            let mut seen: crate::fxhash::FxHashSet<SatNodeId> =
                queue.iter().copied().collect();
            let mut head = 0usize;
            while head < queue.len() && visited_pairs < pair_cap {
                let cur = queue[head];
                head += 1;
                visited_pairs += 1;
                let mut neighbors: Vec<SatNodeId> = calc_alg_context
                    .process_context()
                    .sat_node(cur)
                    .get_copy_depending_individual_node_linker()
                    .iter()
                    .filter(|l| l.target.is_some() && l.target != cur)
                    .map(|l| l.target)
                    .collect();
                if let Some(ex) = self.predecessor_merged_extension_dependents.get(&cur) {
                    for &d in ex {
                        if d.is_some() && d != cur {
                            neighbors.push(d);
                        }
                    }
                }
                neighbors.sort_unstable_by_key(|n| n.raw);
                neighbors.dedup();
                for nxt in neighbors {
                    if seen.insert(nxt) {
                        queue.push(nxt);
                    }
                }
            }
            if visited_pairs >= pair_cap {
                break;
            }
            queue.sort_unstable_by_key(|n| n.raw);

            for dep in queue {
                {
                    let sn = calc_alg_context.process_context().sat_node(dep);
                    if sn.indirect_status_flags.has_clashed_flag()
                        || sn.get_reference_mode() == 1
                    {
                        continue;
                    }
                }
                let mut dep_linked = calc_alg_context
                    .process_context_mut()
                    .sat_node_ext_linked_role_successor_hash(dep, false);
                if dep_linked.is_none()
                    || Self::dep_has_uncollected_successor_links(dep, dep_linked, calc_alg_context)
                {
                    let mut dep_ref = dep;
                    self.collect_linked_successor_nodes(&mut dep_ref, calc_alg_context, INVALID);
                    dep_linked = calc_alg_context
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(dep, false);
                }
                if dep_linked.is_none() {
                    continue;
                }
                let Some(active_succs) =
                    Self::dep_active_role_successors(dep_linked, inv_role, calc_alg_context)
                else {
                    continue;
                };
                for (u, c_u) in active_succs {
                    if calc_alg_context
                        .process_context()
                        .sat_node(u)
                        .indirect_status_flags
                        .has_clashed_flag()
                    {
                        continue;
                    }
                    let u_linked = calc_alg_context
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(u, false);
                    if u_linked.is_none() {
                        continue;
                    }
                    let Some(u_role_succs) = Self::dep_active_role_successors_with_creation_roles(
                        u_linked,
                        role,
                        calc_alg_context,
                    ) else {
                        continue;
                    };
                    if u_role_succs.is_empty() {
                        continue;
                    }
                    // Check whether `(dep, u)` is missing any strict sub-role `inv(c')`
                    // from `u`'s active `role`-successors that is neither active on
                    // `(dep, u)` nor already ALL-resolved on `(dep, u)` at `>= c_u`.
                    let mut missing_subrole = false;
                    let mut missing_unforwarded = false;
                    for (v, crs) in &u_role_succs {
                        for &c_prime in crs {
                            let inv_cp = self.get_inverse_role(c_prime, calc_alg_context);
                            if inv_cp.is_none()
                                || Self::rbox_role_subsumes_all_super_roles(
                                    inv_role,
                                    inv_cp,
                                    calc_alg_context,
                                )
                            {
                                continue;
                            }
                            if Self::dep_active_successor_count(
                                dep_linked,
                                inv_cp,
                                u,
                                calc_alg_context,
                            )
                            .is_some_and(|c| c >= c_u)
                            {
                                continue;
                            }
                            if Self::has_already_all_resolved_extension_successor(
                                dep,
                                inv_cp,
                                u,
                                c_u,
                                calc_alg_context,
                            ) {
                                continue;
                            }
                            missing_subrole = true;
                            let func_ext = calc_alg_context
                                .process_context_mut()
                                .sat_node_functional_concepts_extension_data(*v, false);
                            let prev_fwd = if func_ext.is_some() {
                                calc_alg_context
                                    .process_context()
                                    .sat_indi_node_functional_concept_ext_data(func_ext)
                                    .get_individual_node_forwarding_predecessor_merged_count(
                                        dep, u, c_prime,
                                    )
                            } else {
                                0
                            };
                            if prev_fwd < c_u {
                                missing_unforwarded = true;
                                break;
                            }
                        }
                        if missing_unforwarded {
                            break;
                        }
                    }
                    if !missing_subrole {
                        continue;
                    }
                    let back_hash = calc_alg_context
                        .process_context_mut()
                        .sat_node_role_backward_propagation_hash(u, false);
                    let mut already_linked = false;
                    if back_hash.is_some() {
                        let mut link_it = calc_alg_context
                            .process_context()
                            .role_backward_sat_prop_hash(back_hash)
                            .get_role_backward_propagation_data_hash()
                            .get(&role)
                            .map(|data| data.link_linker)
                            .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
                        while link_it.is_some() {
                            let link = calc_alg_context
                                .process_context()
                                .backward_sat_prop_link(link_it);
                            if link.source_individual == dep {
                                already_linked = true;
                                break;
                            }
                            link_it = link.next;
                        }
                    }
                    if !already_linked {
                        let mut back_prop_link = BackwardSaturationPropagationLink::new();
                        back_prop_link.init_backward_propagation_link(dep, role);
                        let back_prop_link = calc_alg_context
                            .process_context_mut()
                            .alloc_backward_sat_prop_link(back_prop_link);
                        if self.install_backward_propagation_link(
                            dep,
                            u,
                            role,
                            back_prop_link,
                            true,
                            true,
                            calc_alg_context,
                        ) {
                            installed_count += 1;
                        }
                    } else if missing_unforwarded
                        && back_hash.is_some()
                        && rechecked.insert((dep, u, role, c_u))
                    {
                        self.queue_predecessor_merging_if_required(
                            u,
                            back_hash,
                            role,
                            true,
                            Some(dep),
                            calc_alg_context,
                        );
                        rechecked_count += 1;
                    }
                }
            }
        }

        if trace_level > 0 && (installed_count > 0 || rechecked_count > 0) {
            eprintln!(
                "SAT-PRED-REPAIR installed={} rechecked={}",
                installed_count, rechecked_count
            );
        }
        installed_count > 0 || rechecked_count > 0
    }

    /// Plain, monotone, order-independent post-fixpoint verifier (DP-3, zero new
    /// nodes, zero graph/label mutations during fixpoint, bounded by `pair_cap`).
    ///
    /// Computes the unique least fixpoint `(F*, M_direct*, M_indirect*)` over the
    /// static pair universe `P` (covering every `(origin, dep)` with `dep ∈ Reach(origin)`
    /// along the transitive closure of `copy_depending ∪ extra_deps`, including
    /// `(origin, origin)` to catch `OLDER-A` role-splitting, plus coinductive
    /// replacement pairs `(succ_node, cand)`).
    ///
    /// Never skips any pair based on `indirect_status_flags` (eliminating `a48 BLOCKER-1`).
    ///
    /// A record group `(succ_node, role_reqs)` is provably covered on non-stale `dep`
    /// iff `succ_node` is unflagged/unmarked and there exists a single witness `w`
    /// (either exact `w == succ_node`, or clean replacement `w != succ_node` with clean
    /// `succ_node`, `L(succ_node) <= L(w)`, active `(inv_role, w)` and `(inv_creation_role, w)`
    /// at `>= max(req_count, trigger_cnt)` for all roles, and coinductively `(succ_node, w) ∉ F`)
    /// AND every other active `inv_role`-successor `u != w` of `dep` is non-nominal and
    /// either (a) already carries active `(inv_creation_role, u)` at `>= c_u` (and if
    /// `L(succ_node) <= L(u)` with `succ_node ∈ dom(groups)`, clean and `(succ_node, u) ∉ F`),
    /// or (b) is unflagged/unmarked and provably disjoint from `succ_node` via complementary
    /// concepts in their saturation label sets (`L(u)^I ∩ L(succ_node)^I = ∅`).
    ///
    /// Any uncovered pair adds `dep` to `M_direct`, which closes monotonically under
    /// `copy_depending ∪ extra_deps` (fixing `a48 MINOR-3`) and feeds `M_indirect`
    /// (closed under `copy_depending ∪ extra_deps ∪ backward_sources`).
    ///
    /// Debug switch `KM_SAT_PRED_VERIFY_SHUFFLE=<u64>` randomizes all worklist and
    /// iteration orders to verify order-independence empirically.
    pub(super) fn verify_predecessor_merged_extension_copy_dependents(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let shuffle_seed: Option<u64> = std::env::var("KM_SAT_PRED_VERIFY_SHUFFLE")
            .ok()
            .and_then(|v| v.parse::<u64>().ok());
        self.verify_predecessor_merged_extension_copy_dependents_with_shuffle(
            shuffle_seed,
            calc_alg_context,
        );
    }

    pub(super) fn verify_predecessor_merged_extension_copy_dependents_with_shuffle(
        &mut self,
        shuffle_seed: Option<u64>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if self.predecessor_merged_extension_records.is_empty()
            && self.predecessor_merged_extension_dependents.is_empty()
        {
            return;
        }
        let mut records = std::mem::take(&mut self.predecessor_merged_extension_records);
        let raw_extra_deps = std::mem::take(&mut self.predecessor_merged_extension_dependents);
        let raw_extra_dep_verified =
            std::mem::take(&mut self.predecessor_merged_extension_dep_verified_src_count);

        let mut shuffle_rng: Option<u64> = shuffle_seed;
        let trace_level: u8 = std::env::var("KM_SAT_PRED_TRACE")
            .ok()
            .map(|v| v.parse::<u8>().unwrap_or(1))
            .unwrap_or(0);
        let t_verify_start = if trace_level > 0 {
            Some(std::time::Instant::now())
        } else {
            None
        };

        Self::verify_shuffle_slice(&mut records, &mut shuffle_rng);

        // Build deduplicated extra dependent edges `(src -> [dep, ...])` from s06 / DP-4.
        let mut extra_dep_edges: crate::fxhash::FxHashMap<SatNodeId, Vec<SatNodeId>> =
            crate::fxhash::FxHashMap::default();
        let mut extra_srcs: Vec<SatNodeId> = raw_extra_deps.keys().copied().collect();
        extra_srcs.sort_unstable_by_key(|n| n.raw);
        Self::verify_shuffle_slice(&mut extra_srcs, &mut shuffle_rng);
        for src in &extra_srcs {
            if src.is_none() {
                continue;
            }
            if let Some(deps) = raw_extra_deps.get(src) {
                let mut clean_deps: Vec<SatNodeId> = deps
                    .iter()
                    .copied()
                    .filter(|&d| d.is_some() && d != *src)
                    .collect();
                clean_deps.sort_unstable_by_key(|n| n.raw);
                clean_deps.dedup();
                Self::verify_shuffle_slice(&mut clean_deps, &mut shuffle_rng);
                if !clean_deps.is_empty() {
                    extra_dep_edges.insert(*src, clean_deps);
                }
            }
        }

        // Order-independent check on extra_deps: if `src` gained concepts after an s06
        // merge or DP-4 exemption such that `L(src) <= L(dep)` no longer holds, mark `dep`.
        let mut initial_direct_marks: Vec<SatNodeId> = Vec::new();
        let mut st_ex_eq: usize = 0;
        let mut st_ex_inc: usize = 0;
        let mut st_ex_full: usize = 0;
        for &src in &extra_srcs {
            if let Some(deps) = extra_dep_edges.get(&src) {
                for &dep in deps {
                    let (is_sub, kind) = self.is_extra_dep_label_subset_with_verified(
                        src,
                        dep,
                        raw_extra_dep_verified.get(&(src, dep)).copied(),
                        calc_alg_context,
                    );
                    match kind {
                        0 => st_ex_eq += 1,
                        1 => st_ex_inc += 1,
                        _ => st_ex_full += 1,
                    }
                    if !is_sub {
                        initial_direct_marks.push(dep);
                    }
                }
            }
        }

        // Canonical order-independent grouping:
        // origin -> [(succ_node, [(inv_role, inv_creation_role, max_req_count)])].
        let mut records_by_origin: crate::fxhash::FxHashMap<
            SatNodeId,
            Vec<(SatNodeId, Vec<(RoleId, RoleId, Cint64)>)>,
        > = crate::fxhash::FxHashMap::default();
        for (origin, inv_role, inv_creation_role, succ_node, req_count) in records {
            if origin.is_none()
                || inv_role.is_none()
                || inv_creation_role.is_none()
                || succ_node.is_none()
            {
                continue;
            }
            let groups = records_by_origin.entry(origin).or_default();
            if let Some((_, reqs)) = groups.iter_mut().find(|(s, _)| *s == succ_node) {
                if let Some((_, _, prev_cnt)) = reqs
                    .iter_mut()
                    .find(|(ir, icr, _)| *ir == inv_role && *icr == inv_creation_role)
                {
                    *prev_cnt = (*prev_cnt).max(req_count);
                } else {
                    reqs.push((inv_role, inv_creation_role, req_count));
                }
            } else {
                groups.push((succ_node, vec![(inv_role, inv_creation_role, req_count)]));
            }
        }
        let mut origins_order: Vec<SatNodeId> = records_by_origin.keys().copied().collect();
        origins_order.sort_unstable_by_key(|n| n.raw);
        for groups in records_by_origin.values_mut() {
            groups.sort_unstable_by_key(|(s, _)| s.raw);
            for (_, reqs) in groups.iter_mut() {
                reqs.sort_unstable_by_key(|(ir, icr, _)| (ir.raw, icr.raw));
                Self::verify_shuffle_slice(reqs, &mut shuffle_rng);
            }
            Self::verify_shuffle_slice(groups, &mut shuffle_rng);
        }
        Self::verify_shuffle_slice(&mut origins_order, &mut shuffle_rng);

        // Helper: collect direct dependent neighbors `copy_depending(u) ∪ extra_dep_edges[u]`.
        let dep_neighbors = |u: SatNodeId,
                             ctx: &CalculationAlgorithmContextBase,
                             extra: &crate::fxhash::FxHashMap<SatNodeId, Vec<SatNodeId>>|
         -> Vec<SatNodeId> {
            let mut out: Vec<SatNodeId> = ctx
                .process_context()
                .sat_node(u)
                .get_copy_depending_individual_node_linker()
                .iter()
                .filter(|l| l.target.is_some() && l.target != u)
                .map(|l| l.target)
                .collect();
            if let Some(ex) = extra.get(&u) {
                for &d in ex {
                    if d.is_some() && d != u {
                        out.push(d);
                    }
                }
            }
            out.sort_unstable_by_key(|n| n.raw);
            out.dedup();
            out
        };

        // Helper: full transitive dependent closure `Reach(origin)` including `origin`.
        let compute_reach = |origin: SatNodeId,
                             ctx: &CalculationAlgorithmContextBase,
                             extra: &crate::fxhash::FxHashMap<SatNodeId, Vec<SatNodeId>>|
         -> Vec<SatNodeId> {
            let mut seen: crate::fxhash::FxHashSet<SatNodeId> =
                crate::fxhash::FxHashSet::default();
            let mut out: Vec<SatNodeId> = Vec::new();
            if origin.is_some() {
                seen.insert(origin);
                out.push(origin);
            }
            let mut head = 0usize;
            while head < out.len() {
                let cur = out[head];
                head += 1;
                for nxt in dep_neighbors(cur, ctx, extra) {
                    if seen.insert(nxt) {
                        out.push(nxt);
                    }
                }
            }
            out.sort_unstable_by_key(|n| n.raw);
            out
        };

        // Pure read-only caches over the frozen post-fixpoint saturation graph
        // (zero semantic impact; avoids O(pairs * deg) rescans on large ontologies
        // such as `ore_ont_9724`). Every cached predicate is cross-checked against
        // fresh uncached evaluation in `#[cfg(debug_assertions)]`.
        let mut stale_cache: crate::fxhash::FxHashMap<SatNodeId, bool> =
            crate::fxhash::FxHashMap::default();
        let mut active_succs_cache: crate::fxhash::FxHashMap<
            (LinkedRoleSaturationSuccessorHashId, RoleId),
            Option<smallvec::SmallVec<[(SatNodeId, Cint64); 4]>>,
        > = crate::fxhash::FxHashMap::default();
        let mut subset_cache: crate::fxhash::FxHashMap<(SatNodeId, SatNodeId), bool> =
            crate::fxhash::FxHashMap::default();
        let mut delta_roles_cache: crate::fxhash::FxHashMap<(RoleId, RoleId), Vec<NegLink<RoleId>>> =
            crate::fxhash::FxHashMap::default();
        let mut dep_card_cache: crate::fxhash::FxHashMap<SatNodeId, bool> =
            crate::fxhash::FxHashMap::default();

        // Lazy static read-only RBox & concept summary over `OntologyArenas`
        // (O(|roles| + |concepts| + |role_chains|), 100% order-independent)
        // backing the Model-Theoretic Truth-Invariance predicate
        // `roles_delta_is_inert` (a48 MINOR-4) and Case (e) isomorphic subtree
        // replacement. Built on first call so ontologies that never invoke
        // Cases (d)/(e) (e.g. `obi`, `cdao`, OBOs) pay zero cost.
        struct InertRoleSummary {
            role_concepts: Vec<Vec<ConceptId>>,
            has_forbidden_pos_op: Vec<bool>,
            has_forbidden_neg_op: Vec<bool>,
            has_forbidden_rbox: Vec<bool>,
            role_in_chain_lhs: Vec<bool>,
            role_in_chain_or_nonsimple: Vec<bool>,
            role_has_disjoint: Vec<bool>,
            role_has_atmost_or_atleast: Vec<bool>,
            role_has_atmost_zero: Vec<bool>,
            any_atmost_or_atleast: bool,
            has_nonsimple_restricted_axiom: bool,
        }
        let build_inert_summary = |ctx: &CalculationAlgorithmContextBase| -> InertRoleSummary {
            let onto = ctx.ontology_arenas();
            let rc = onto.role_count() as usize;
            let mut role_concepts: Vec<Vec<ConceptId>> = vec![Vec::new(); rc];
            let mut has_forbidden_pos_op = vec![false; rc];
            let mut has_forbidden_neg_op = vec![false; rc];
            let mut has_forbidden_rbox = vec![false; rc];
            let mut role_in_chain_lhs = vec![false; rc];
            let mut role_in_chain_or_nonsimple = vec![false; rc];
            let mut role_has_disjoint = vec![false; rc];
            let mut role_has_atmost_or_atleast = vec![false; rc];
            let mut role_has_atmost_zero = vec![false; rc];
            let mut any_atmost_or_atleast = false;
            let mut is_nonsimple = vec![false; rc];
            let mut has_nonsimple_restricted_axiom = false;
            for rid_raw in 0..onto.role_count() {
                let r_idx = rid_raw as usize;
                let ro = onto.role(RoleId::new(rid_raw));
                let nonsimple = ro.transetive
                    || ro.complexity
                    || !ro.role_chain_super_sharing_linker.is_empty();
                if ro.transetive || !ro.role_chain_sub_sharing_linker.is_empty() {
                    role_in_chain_lhs[r_idx] = true;
                    let inv_r = ro.inverse_role;
                    if inv_r.is_some() && inv_r.index() < rc {
                        role_in_chain_lhs[inv_r.index()] = true;
                    }
                }
                if nonsimple {
                    is_nonsimple[r_idx] = true;
                    role_in_chain_or_nonsimple[r_idx] = true;
                    if ro.functional
                        || ro.inv_functional
                        || ro.asymmetric
                        || ro.irreflexive
                        || !ro.disjoint_roles.is_empty()
                    {
                        has_nonsimple_restricted_axiom = true;
                    }
                } else if !ro.role_chain_sub_sharing_linker.is_empty() {
                    role_in_chain_or_nonsimple[r_idx] = true;
                }
                if ro.functional
                    || ro.inv_functional
                    || ro.transetive
                    || ro.asymmetric
                    || ro.symmetric
                    || ro.reflexive
                    || ro.irreflexive
                    || ro.complexity
                    || ro.data_role
                    || !ro.disjoint_roles.is_empty()
                    || !ro.role_chain_super_sharing_linker.is_empty()
                    || !ro.role_chain_sub_sharing_linker.is_empty()
                {
                    has_forbidden_rbox[r_idx] = true;
                }
                if !ro.disjoint_roles.is_empty() {
                    role_has_disjoint[r_idx] = true;
                    let inv_r = ro.inverse_role;
                    if inv_r.is_some() && inv_r.index() < rc {
                        role_has_disjoint[inv_r.index()] = true;
                    }
                }
                for dj in &ro.disjoint_roles {
                    if dj.target.is_some() && dj.target.index() < rc {
                        let dj_idx = dj.target.index();
                        has_forbidden_rbox[dj_idx] = true;
                        role_has_disjoint[dj_idx] = true;
                        let inv_dj = onto.role(dj.target).inverse_role;
                        if inv_dj.is_some() && inv_dj.index() < rc {
                            role_has_disjoint[inv_dj.index()] = true;
                        }
                    }
                }
            }
            // Also catch a non-simple role that only appears as the target of
            // another role's `disjoint_roles` list.
            for r_idx in 0..rc {
                if is_nonsimple[r_idx] && role_has_disjoint[r_idx] {
                    has_nonsimple_restricted_axiom = true;
                }
            }
            for ch_raw in 0..onto.role_chain_count() {
                let ch = onto.role_chain(RoleChainId::new(ch_raw));
                for &r in ch
                    .role_chain_linker
                    .iter()
                    .chain(ch.inverse_role_chain_linker.iter())
                {
                    if r.is_some() && r.index() < rc {
                        has_forbidden_rbox[r.index()] = true;
                        role_in_chain_lhs[r.index()] = true;
                        role_in_chain_or_nonsimple[r.index()] = true;
                        let inv_r = onto.role(r).inverse_role;
                        if inv_r.is_some() && inv_r.index() < rc {
                            role_in_chain_lhs[inv_r.index()] = true;
                            role_in_chain_or_nonsimple[inv_r.index()] = true;
                        }
                    }
                }
            }
            for cid_raw in 0..onto.concept_count() {
                let cid = ConceptId::new(cid_raw);
                let c = onto.concept(cid);
                let r = c.get_role();
                if r.is_some() && r.index() < rc {
                    let op = c.get_operator_code();
                    role_concepts[r.index()].push(cid);
                    if !matches!(op, CCALL | CCIMPLALL) {
                        has_forbidden_pos_op[r.index()] = true;
                    }
                    if !matches!(op, CCALL | CCIMPLALL | CCSOME) {
                        has_forbidden_neg_op[r.index()] = true;
                    }
                    if matches!(op, CCATMOST | CCATLEAST) {
                        role_has_atmost_or_atleast[r.index()] = true;
                        any_atmost_or_atleast = true;
                        if op == CCATMOST && c.get_parameter() == 0 {
                            role_has_atmost_zero[r.index()] = true;
                        }
                        if is_nonsimple[r.index()] {
                            has_nonsimple_restricted_axiom = true;
                        }
                    }
                }
            }
            InertRoleSummary {
                role_concepts,
                has_forbidden_pos_op,
                has_forbidden_neg_op,
                has_forbidden_rbox,
                role_in_chain_lhs,
                role_in_chain_or_nonsimple,
                role_has_disjoint,
                role_has_atmost_or_atleast,
                role_has_atmost_zero,
                any_atmost_or_atleast,
                has_nonsimple_restricted_axiom,
            }
        };
        let mut inert_summary_cache: Option<InertRoleSummary> = None;

        // Pure read-only check that duplicating an existing edge `(dep --r_w--> w)`
        // into fresh disjoint isomorphic tree copies `(dep --r_w--> w_i)` cannot
        // violate any functionality, cardinality, or non-simple restricted axiom
        // in either forward (`dep -> w_i`) or backward (`w_i -> dep`) direction.
        let role_is_safe_to_duplicate = |r_w: RoleId,
                                           role: RoleId,
                                           summary: &InertRoleSummary,
                                           ctx: &CalculationAlgorithmContextBase|
         -> bool {
            let onto = ctx.ontology_arenas();
            let rc = onto.role_count() as usize;
            if role.is_none() || role.index() >= rc || !onto.role(role).functional {
                return false;
            }
            let supers = Self::saturation_indirect_super_roles(r_w, ctx);
            if supers.is_empty() {
                return false;
            }
            for sr in supers {
                if sr.target.is_none() || sr.target.index() >= rc {
                    return false;
                }
                let ro = onto.role(sr.target);
                if ro.data_role {
                    return false;
                }
                if !sr.negated {
                    if ro.functional || (ro.symmetric && ro.inv_functional) {
                        return false;
                    }
                    if ro.symmetric
                        && (ro.functional || summary.role_has_atmost_or_atleast[sr.target.index()])
                        && (!Self::rbox_role_subsumes_all_super_roles(sr.target, role, ctx)
                            || summary.role_has_atmost_zero[sr.target.index()])
                    {
                        return false;
                    }
                } else {
                    if ro.inv_functional {
                        return false;
                    }
                    if (ro.functional || summary.role_has_atmost_or_atleast[sr.target.index()])
                        && (!Self::rbox_role_subsumes_all_super_roles(sr.target, role, ctx)
                            || summary.role_has_atmost_zero[sr.target.index()])
                    {
                        return false;
                    }
                }
                if summary.role_in_chain_or_nonsimple[sr.target.index()]
                    && summary.has_nonsimple_restricted_axiom
                {
                    return false;
                }
            }
            true
        };

        // Pure read-only check that attaching a bundle of active roles `bundle`
        // simultaneously onto fresh disjoint isomorphic tree copies
        // `(dep --bundle--> w_i)` cannot violate any cardinality, functionality,
        // non-simple, disjointness, asymmetry, or cross-role chain axiom.
        let bundle_is_safe_to_duplicate = |bundle: &[RoleId],
                                           role: RoleId,
                                           dep_has_card: bool,
                                           summary: &InertRoleSummary,
                                           ctx: &CalculationAlgorithmContextBase|
         -> Result<(), &'static str> {
            if bundle.is_empty() {
                return Err("rw_unsafe_dup");
            }
            if dep_has_card && !summary.any_atmost_or_atleast {
                return Err("dep_card");
            }
            let onto = ctx.ontology_arenas();
            let rc = onto.role_count() as usize;
            let multi = bundle.len() > 1;
            for &r_w in bundle {
                if !role_is_safe_to_duplicate(r_w, role, summary, ctx) {
                    return Err("rw_unsafe_dup");
                }
                if multi || dep_has_card {
                    for sr in Self::saturation_indirect_super_roles(r_w, ctx) {
                        if sr.target.is_none() || sr.target.index() >= rc {
                            return Err("rw_unsafe_dup");
                        }
                        let ro = onto.role(sr.target);
                        if dep_has_card {
                            if !sr.negated {
                                if summary.role_has_atmost_or_atleast[sr.target.index()] {
                                    return Err("dep_card");
                                }
                            } else {
                                if ro.symmetric
                                    && summary.role_has_atmost_or_atleast[sr.target.index()]
                                {
                                    return Err("dep_card");
                                }
                                let inv_t = ro.inverse_role;
                                if inv_t.is_some()
                                    && inv_t.index() < rc
                                    && summary.role_has_atmost_or_atleast[inv_t.index()]
                                {
                                    return Err("dep_card");
                                }
                            }
                        }
                        if multi
                            && (summary.role_has_disjoint[sr.target.index()]
                                || ro.asymmetric
                                || summary.role_in_chain_lhs[sr.target.index()])
                        {
                            return Err("rw_unsafe_dup");
                        }
                    }
                }
            }
            Ok(())
        };

        // Pure non-recursive truth-invariance predicate over the frozen RBox and
        // saturated labels of `(dep, u)`: returns `true` iff adding every extra
        // positive role `r ∈ Δ⁺ = Super⁺_pos(target_inv_role) \ Super⁺_pos(inv_role)`
        // on `(dep, u)` and extra negative role `s ∈ Δ⁻` on `(u, dep)` violates ZERO
        // RBox axioms and leaves EVERY concept in `OntologyArenas` with the EXACT
        // same truth value on every element of the canonical saturation model.
        let mut inert_reject_trace_budget: usize = if trace_level >= 3 { 8 } else { 0 };
        let node_has_lit = |node: SatNodeId,
                            concept: ConceptId,
                            neg: bool,
                            ctx: &CalculationAlgorithmContextBase|
         -> bool {
            if concept.is_none() {
                return false;
            }
            let op = ctx.ontology_arenas().concept(concept).get_operator_code();
            if (op == CCTOP && !neg) || (op == CCBOTTOM && neg) {
                return true;
            }
            let ls = ctx.process_context().sat_node(node).reapply_con_sat_label_set;
            ls.is_some()
                && Self::sat_label_set_contains_concept_get_negation(ls, concept, ctx) == Some(neg)
        };
        let roles_delta_is_inert =
            |dep: SatNodeId,
             u: SatNodeId,
             inv_role: RoleId,
             target_inv_role: RoleId,
             delta_cache: &mut crate::fxhash::FxHashMap<(RoleId, RoleId), Vec<NegLink<RoleId>>>,
             summary_cache: &mut Option<InertRoleSummary>,
             reject_budget: &mut usize,
             ctx: &CalculationAlgorithmContextBase|
             -> bool {
                if inv_role == target_inv_role {
                    return true;
                }
                let dep_ls = ctx.process_context().sat_node(dep).reapply_con_sat_label_set;
                let u_ls = ctx.process_context().sat_node(u).reapply_con_sat_label_set;
                if dep_ls.is_none() || u_ls.is_none() {
                    return false;
                }
                let inert_summary = summary_cache.get_or_insert_with(|| build_inert_summary(ctx));
                let delta = delta_cache
                    .entry((inv_role, target_inv_role))
                    .or_insert_with(|| {
                        let base_supers = Self::saturation_indirect_super_roles(inv_role, ctx);
                        let ext_supers =
                            Self::saturation_indirect_super_roles(target_inv_role, ctx);
                        ext_supers
                            .into_iter()
                            .filter(|l| !base_supers.iter().any(|b| *b == *l))
                            .collect()
                    });
                let onto = ctx.ontology_arenas();
                let rc = onto.role_count() as usize;
                for link in delta.iter() {
                    let r = link.target;
                    if r.is_none() || r.index() >= rc || inert_summary.has_forbidden_rbox[r.index()]
                    {
                        if *reject_budget > 0 {
                            *reject_budget -= 1;
                            eprintln!(
                                "SAT-PRED-INERT-REJ dep={:?} u={:?} r={:?} neg={} why=rbox",
                                dep, u, r, link.negated
                            );
                        }
                        return false;
                    }
                    let ro = onto.role(r);
                    if !link.negated {
                        if inert_summary.has_forbidden_pos_op[r.index()] {
                            if *reject_budget > 0 {
                                *reject_budget -= 1;
                                eprintln!(
                                    "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=false why=pos_op",
                                    dep,
                                    u,
                                    ro.get_role_tag()
                                );
                            }
                            return false;
                        }
                        if !ro
                            .domain_linker
                            .iter()
                            .all(|dl| node_has_lit(dep, dl.target, dl.negated, ctx))
                            || !ro
                                .range_linker
                                .iter()
                                .all(|rl| node_has_lit(u, rl.target, rl.negated, ctx))
                        {
                            if *reject_budget > 0 {
                                *reject_budget -= 1;
                                eprintln!(
                                    "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=false why=dom_rng",
                                    dep,
                                    u,
                                    ro.get_role_tag()
                                );
                            }
                            return false;
                        }
                        for &cid in &inert_summary.role_concepts[r.index()] {
                            let ops = onto.concept(cid).get_operand_list();
                            if ops.is_empty()
                                || !ops
                                    .iter()
                                    .all(|ol| node_has_lit(u, ol.target, ol.negated, ctx))
                            {
                                if *reject_budget > 0 {
                                    *reject_budget -= 1;
                                    eprintln!(
                                        "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=false cid={:?} op={} why=pos_filler_not_in_u",
                                        dep,
                                        u,
                                        ro.get_role_tag(),
                                        cid,
                                        onto.concept(cid).get_operator_code()
                                    );
                                }
                                return false;
                            }
                        }
                    } else {
                        if inert_summary.has_forbidden_neg_op[r.index()] {
                            if *reject_budget > 0 {
                                *reject_budget -= 1;
                                eprintln!(
                                    "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=true why=neg_op",
                                    dep,
                                    u,
                                    ro.get_role_tag()
                                );
                            }
                            return false;
                        }
                        if !ro
                            .domain_linker
                            .iter()
                            .all(|dl| node_has_lit(u, dl.target, dl.negated, ctx))
                            || !ro
                                .range_linker
                                .iter()
                                .all(|rl| node_has_lit(dep, rl.target, rl.negated, ctx))
                        {
                            if *reject_budget > 0 {
                                *reject_budget -= 1;
                                eprintln!(
                                    "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=true why=dom_rng",
                                    dep,
                                    u,
                                    ro.get_role_tag()
                                );
                            }
                            return false;
                        }
                        for &cid in &inert_summary.role_concepts[r.index()] {
                            let c = onto.concept(cid);
                            let op = c.get_operator_code();
                            let ops = c.get_operand_list();
                            if ops.is_empty() {
                                return false;
                            }
                            if matches!(op, CCALL | CCIMPLALL) {
                                if !ops
                                    .iter()
                                    .all(|ol| node_has_lit(dep, ol.target, ol.negated, ctx))
                                {
                                    if *reject_budget > 0 {
                                        *reject_budget -= 1;
                                        eprintln!(
                                            "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=true cid={:?} op={} why=neg_all_not_in_dep",
                                            dep,
                                            u,
                                            ro.get_role_tag(),
                                            cid,
                                            op
                                        );
                                    }
                                    return false;
                                }
                            } else {
                                // `op == CCSOME`: truth value at `u` is unchanged iff either
                                // `u` already satisfies `∃s.G` positively (`Some(false)`) or
                                // `dep` falsifies some operand of `G` (and `u` does not hold `¬∃s.G`).
                                match Self::sat_label_set_contains_concept_get_negation(
                                    u_ls, cid, ctx,
                                ) {
                                    Some(false) => {}
                                    Some(true) => {
                                        if *reject_budget > 0 {
                                            *reject_budget -= 1;
                                            eprintln!(
                                                "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=true cid={:?} why=u_has_neg_some",
                                                dep,
                                                u,
                                                ro.get_role_tag(),
                                                cid
                                            );
                                        }
                                        return false;
                                    }
                                    None => {
                                        let dep_falsifies = ops.iter().any(|ol| {
                                            node_has_lit(dep, ol.target, !ol.negated, ctx)
                                        });
                                        if !dep_falsifies {
                                            if *reject_budget > 0 {
                                                *reject_budget -= 1;
                                                eprintln!(
                                                    "SAT-PRED-INERT-REJ dep={:?} u={:?} r={} neg=true cid={:?} why=some_not_in_u_not_falsified",
                                                    dep,
                                                    u,
                                                    ro.get_role_tag(),
                                                    cid
                                                );
                                            }
                                            return false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                true
            };

        // Phase 1: build the static pair universe `P` (read-only, order-independent).
        let pair_cap = calc_alg_context
            .process_context()
            .sat_node_count()
            .saturating_mul(8)
            .max(8192);
        let mut pair_idx: crate::fxhash::FxHashMap<(SatNodeId, SatNodeId), usize> =
            crate::fxhash::FxHashMap::default();
        let mut pairs: Vec<(SatNodeId, SatNodeId)> = Vec::new();
        let mut cap_overflow = false;

        let try_insert_pair = |origin: SatNodeId,
                               dep: SatNodeId,
                               pair_idx: &mut crate::fxhash::FxHashMap<
            (SatNodeId, SatNodeId),
            usize,
        >,
                               pairs: &mut Vec<(SatNodeId, SatNodeId)>,
                               cap_overflow: &mut bool| {
            if origin.is_none() || dep.is_none() {
                return;
            }
            if pair_idx.contains_key(&(origin, dep)) {
                return;
            }
            if pairs.len() >= pair_cap {
                *cap_overflow = true;
                return;
            }
            let idx = pairs.len();
            pair_idx.insert((origin, dep), idx);
            pairs.push((origin, dep));
        };

        for &origin in &origins_order {
            let mut reach = compute_reach(origin, calc_alg_context, &extra_dep_edges);
            Self::verify_shuffle_slice(&mut reach, &mut shuffle_rng);
            for dep in reach {
                try_insert_pair(origin, dep, &mut pair_idx, &mut pairs, &mut cap_overflow);
                if cap_overflow {
                    break;
                }
            }
            if cap_overflow {
                break;
            }
        }

        // Close `P` under static coinductive child pairs `(succ_node, cand)` where
        // `succ_node ∈ dom(records_by_origin)` and `cand` is an active `inv_role`-successor
        // of `dep` with `L(succ_node) <= L(cand)`.
        let mut expand_head = 0usize;
        while !cap_overflow && expand_head < pairs.len() {
            let (origin, dep) = pairs[expand_head];
            expand_head += 1;
            let Some(groups) = records_by_origin.get(&origin) else {
                continue;
            };
            let dep_linked = calc_alg_context
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(dep, false);
            if dep_linked.is_none()
                || *stale_cache
                    .entry(dep)
                    .or_insert_with(|| {
                        Self::dep_has_uncollected_successor_links(dep, dep_linked, calc_alg_context)
                    })
            {
                continue;
            }
            // Snapshot group `(succ_node, [(inv_role, inv_creation_role)])` for read-only expansion.
            let succ_roles: Vec<(SatNodeId, Vec<(RoleId, RoleId)>)> = groups
                .iter()
                .filter(|(s, _)| records_by_origin.contains_key(s))
                .map(|(s, reqs)| (*s, reqs.iter().map(|&(ir, icr, _)| (ir, icr)).collect()))
                .collect();
            let mut inv_roles_for_origin: smallvec::SmallVec<[RoleId; 4]> =
                smallvec::SmallVec::new();
            for (_, reqs) in groups {
                for &(ir, _, _) in reqs {
                    if !inv_roles_for_origin.contains(&ir) {
                        inv_roles_for_origin.push(ir);
                    }
                }
            }
            for (succ_node, role_pairs) in succ_roles {
                let mut seen_cands: crate::fxhash::FxHashSet<SatNodeId> =
                    crate::fxhash::FxHashSet::default();
                for (inv_role, inv_creation_role) in role_pairs {
                    let cached_succs = active_succs_cache
                        .entry((dep_linked, inv_role))
                        .or_insert_with(|| {
                            Self::dep_active_role_successors(dep_linked, inv_role, calc_alg_context)
                        });
                    let Some(mut active_succs) = cached_succs.clone() else {
                        continue;
                    };
                    Self::verify_shuffle_slice(&mut active_succs, &mut shuffle_rng);
                    for (cand, _) in active_succs {
                        if cand != succ_node
                            && Self::dep_active_successor_count(
                                dep_linked,
                                inv_creation_role,
                                cand,
                                calc_alg_context,
                            )
                            .is_some()
                            && seen_cands.insert(cand)
                        {
                            let is_sub = if let Some(&v) = subset_cache.get(&(succ_node, cand)) {
                                v
                            } else {
                                let v = self.is_individual_node_label_merging_subset(
                                    succ_node,
                                    cand,
                                    true,
                                    calc_alg_context,
                                );
                                subset_cache.insert((succ_node, cand), v);
                                v
                            };
                            if is_sub {
                                try_insert_pair(
                                    succ_node,
                                    cand,
                                    &mut pair_idx,
                                    &mut pairs,
                                    &mut cap_overflow,
                                );
                                if cap_overflow {
                                    break;
                                }
                            }
                        }
                    }
                    if cap_overflow {
                        break;
                    }
                }
                if cap_overflow {
                    break;
                }
            }
            // Also close `P` under Case (e) competitor-dominance pairs `(u, w)`
            // where `u, w` are distinct active `inv_role`-successors of `dep`,
            // `u ∈ dom(records_by_origin)`, and `L(u) <= L(w)`.
            for inv_role in inv_roles_for_origin {
                if cap_overflow {
                    break;
                }
                let cached_succs = active_succs_cache
                    .entry((dep_linked, inv_role))
                    .or_insert_with(|| {
                        Self::dep_active_role_successors(dep_linked, inv_role, calc_alg_context)
                    });
                let Some(mut active_succs) = cached_succs.clone() else {
                    continue;
                };
                if active_succs.len() < 2 {
                    continue;
                }
                Self::verify_shuffle_slice(&mut active_succs, &mut shuffle_rng);
                for &(u, _) in &active_succs {
                    if u == dep || !records_by_origin.contains_key(&u) {
                        continue;
                    }
                    for &(w, _) in &active_succs {
                        if w == u || w == dep || pair_idx.contains_key(&(u, w)) {
                            continue;
                        }
                        let is_sub = if let Some(&v) = subset_cache.get(&(u, w)) {
                            v
                        } else {
                            let v = self.is_individual_node_label_merging_subset(
                                u,
                                w,
                                true,
                                calc_alg_context,
                            );
                            subset_cache.insert((u, w), v);
                            v
                        };
                        if is_sub {
                            try_insert_pair(u, w, &mut pair_idx, &mut pairs, &mut cap_overflow);
                            if cap_overflow {
                                break;
                            }
                        }
                    }
                    if cap_overflow {
                        break;
                    }
                }
            }
        }

        // Order-independent fail-closed overflow: if `|P*| > pair_cap`, mark every
        // node in `initial_direct_marks ∪ ⋃_o Reach(o)` (closed under `E_dep`).
        if cap_overflow {
            let mut fail_nodes: crate::fxhash::FxHashSet<SatNodeId> =
                crate::fxhash::FxHashSet::default();
            let mut queue: Vec<SatNodeId> = Vec::new();
            for n in initial_direct_marks {
                if n.is_some() && fail_nodes.insert(n) {
                    queue.push(n);
                }
            }
            for &origin in &origins_order {
                for n in compute_reach(origin, calc_alg_context, &extra_dep_edges) {
                    if fail_nodes.insert(n) {
                        queue.push(n);
                    }
                }
            }
            while let Some(u) = queue.pop() {
                for v in dep_neighbors(u, calc_alg_context, &extra_dep_edges) {
                    if fail_nodes.insert(v) {
                        queue.push(v);
                    }
                }
            }
            let mut sorted_fail: Vec<SatNodeId> = fail_nodes.into_iter().collect();
            sorted_fail.sort_unstable_by_key(|n| n.raw);
            Self::verify_shuffle_slice(&mut sorted_fail, &mut shuffle_rng);
            for dep in &sorted_fail {
                self.update_direct_adding_individual_status_flags(
                    *dep,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            }
            if trace_level > 0 {
                eprintln!(
                    "SAT-PRED-VERIFY overflow=true cap={} marked={}",
                    pair_cap,
                    sorted_fail.len()
                );
            }
            return;
        }

        // Phase 2: plain monotone fixpoint over `(failed, m_direct, m_indirect)`.
        // No saturation flags are mutated until the unique least fixpoint is reached.
        let singletons_nonempty = !self.value_singletons.is_empty();
        let node_already_indirect_flagged =
            |node: SatNodeId, ctx: &CalculationAlgorithmContextBase| -> bool {
                let f = ctx.process_context().sat_node(node).indirect_status_flags;
                f.has_insufficient_flag() || f.has_clashed_flag()
            };
        let is_flagged_or_marked = |node: SatNodeId,
                                    m_indirect: &crate::fxhash::FxHashSet<SatNodeId>,
                                    ctx: &CalculationAlgorithmContextBase|
         -> bool {
            m_indirect.contains(&node) || node_already_indirect_flagged(node, ctx)
        };
        let is_clean_node = |node: SatNodeId,
                             m_indirect: &crate::fxhash::FxHashSet<SatNodeId>,
                             ctx: &CalculationAlgorithmContextBase,
                             singleton_carriers: &crate::fxhash::FxHashSet<SatNodeId>|
         -> bool {
            let sn = ctx.process_context().sat_node(node);
            !sn.has_nominal_integrated()
                && !sn.has_data_value_applied()
                && !sn.is_abox_individual_representation_node()
                && !is_flagged_or_marked(node, m_indirect, ctx)
                && (!singletons_nonempty || !singleton_carriers.contains(&node))
        };

        #[derive(Clone, Copy)]
        enum FailReason {
            NoHash,
            Stale,
            Unclean,
            NonUniq,
            NoCand,
            Chain,
        }

        // Evaluate `pair_is_covered(origin, dep; m_indirect, failed)` — strictly
        // antitone in `(m_indirect, failed)`. On `Ok((exact_inc, sup_inc, chain_inc))`,
        // populates `watched_nodes` and `watched_pairs` with every cleanliness/child
        // assumption relied on by the chosen witnesses.
        let mut eval_pair = |algo: &mut Self,
                             origin: SatNodeId,
                             dep: SatNodeId,
                             m_indirect: &crate::fxhash::FxHashSet<SatNodeId>,
                             failed: &[bool],
                             watched_nodes: &mut Vec<SatNodeId>,
                             watched_pairs: &mut Vec<usize>,
                             rng: &mut Option<u64>,
                             stale_cache: &mut crate::fxhash::FxHashMap<SatNodeId, bool>,
                             active_succs_cache: &mut crate::fxhash::FxHashMap<
                                 (LinkedRoleSaturationSuccessorHashId, RoleId),
                                 Option<smallvec::SmallVec<[(SatNodeId, Cint64); 4]>>,
                             >,
                             subset_cache: &mut crate::fxhash::FxHashMap<
                                 (SatNodeId, SatNodeId),
                                 bool,
                             >,
                             delta_cache: &mut crate::fxhash::FxHashMap<
                                 (RoleId, RoleId),
                                 Vec<NegLink<RoleId>>,
                             >,
                             dep_card_cache: &mut crate::fxhash::FxHashMap<SatNodeId, bool>,
                             summary_cache: &mut Option<InertRoleSummary>,
                             reject_budget: &mut usize,
                             ctx: &mut CalculationAlgorithmContextBase|
         -> Result<(usize, usize, usize), FailReason> {
            let Some(groups) = records_by_origin.get(&origin) else {
                return Ok((0, 0, 0));
            };
            let dep_linked = ctx
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(dep, false);
            if dep_linked.is_none() {
                return Err(FailReason::NoHash);
            }
            if *stale_cache
                .entry(dep)
                .or_insert_with(|| Self::dep_has_uncollected_successor_links(dep, dep_linked, ctx))
            {
                return Err(FailReason::Stale);
            }

            let mut local_exact = 0usize;
            let mut local_sup = 0usize;
            let mut local_chain = 0usize;

            // Case (d) / Path-1 inert upgrade helper (Model-Theoretic Truth-Invariance,
            // a48 MINOR-4): verifies that upgrading an existing active `(inv_role, u)` link
            // on `dep` to `inv_creation_role` at count `c_u` is 100% truth-preserving on
            // the canonical saturation model AND that every active `role`-successor `v`
            // of `u` is clean, covered in `L(dep)`, and all its creation roles are covered
            // or truth-preserving on `(dep, u)`.
            let upgrade_is_fixpoint_inert =
                |algo: &mut Self,
                 u: SatNodeId,
                 inv_role: RoleId,
                 inv_creation_role: RoleId,
                 c_u: Cint64,
                 w_nodes: &mut Vec<SatNodeId>,
                 w_pairs: &mut Vec<usize>,
                 stale_cache: &mut crate::fxhash::FxHashMap<SatNodeId, bool>,
                 subset_cache: &mut crate::fxhash::FxHashMap<(SatNodeId, SatNodeId), bool>,
                 delta_cache: &mut crate::fxhash::FxHashMap<
                     (RoleId, RoleId),
                     Vec<NegLink<RoleId>>,
                 >,
                 summary_cache: &mut Option<InertRoleSummary>,
                 reject_budget: &mut usize,
                 ctx: &mut CalculationAlgorithmContextBase|
                 -> bool {
                    if u == dep || inv_role == inv_creation_role {
                        return false;
                    }
                    if !is_clean_node(dep, m_indirect, ctx, &algo.singleton_carriers)
                        || !is_clean_node(u, m_indirect, ctx, &algo.singleton_carriers)
                    {
                        return false;
                    }
                    let role = algo.get_inverse_role(inv_role, ctx);
                    let creation_role = algo.get_inverse_role(inv_creation_role, ctx);
                    if role.is_none() || creation_role.is_none() {
                        return false;
                    }
                    let u_linked = ctx
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(u, false);
                    if *stale_cache.entry(u).or_insert_with(|| {
                        Self::dep_has_uncollected_successor_links(u, u_linked, ctx)
                    }) {
                        return false;
                    }
                    if Self::sat_node_has_self_edge_for_role(u, creation_role, ctx)
                        || Self::sat_node_has_self_edge_for_role(u, role, ctx)
                    {
                        return false;
                    }
                    if !roles_delta_is_inert(
                        dep,
                        u,
                        inv_role,
                        inv_creation_role,
                        delta_cache,
                        summary_cache,
                        reject_budget,
                        ctx,
                    ) {
                        return false;
                    }
                    let mut local_w_nodes: smallvec::SmallVec<[SatNodeId; 4]> =
                        smallvec::smallvec![dep, u];
                    let mut local_w_pairs: smallvec::SmallVec<[usize; 4]> =
                        smallvec::SmallVec::new();
                    if u_linked.is_some() {
                        let Some(u_role_succs) =
                            Self::dep_active_role_successors_with_creation_roles(
                                u_linked, role, ctx,
                            )
                        else {
                            return false;
                        };
                        for (v, crs) in u_role_succs {
                            if Self::dep_active_successor_count(u_linked, role, v, ctx) != Some(1) {
                                return false;
                            }
                            if !is_clean_node(v, m_indirect, ctx, &algo.singleton_carriers) {
                                return false;
                            }
                            let v_le_dep = if let Some(&val) = subset_cache.get(&(v, dep)) {
                                val
                            } else {
                                let val = algo.is_individual_node_label_merging_subset(
                                    v, dep, true, ctx,
                                );
                                subset_cache.insert((v, dep), val);
                                val
                            };
                            if !v_le_dep {
                                return false;
                            }
                            if records_by_origin.contains_key(&v) && v != dep {
                                let Some(&c_idx) = pair_idx.get(&(v, dep)) else {
                                    return false;
                                };
                                if failed[c_idx] {
                                    return false;
                                }
                                local_w_pairs.push(c_idx);
                            }
                            for c_prime in crs {
                                let inv_c_prime = algo.get_inverse_role(c_prime, ctx);
                                if inv_c_prime.is_none() {
                                    return false;
                                }
                                let c_ok = Self::rbox_role_subsumes_all_super_roles(
                                    inv_role,
                                    inv_c_prime,
                                    ctx,
                                ) || Self::dep_active_successor_count(
                                    dep_linked,
                                    inv_c_prime,
                                    u,
                                    ctx,
                                )
                                .is_some_and(|c| c >= c_u)
                                    || roles_delta_is_inert(
                                        dep,
                                        u,
                                        inv_role,
                                        inv_c_prime,
                                        delta_cache,
                                        summary_cache,
                                        reject_budget,
                                        ctx,
                                    );
                                if !c_ok {
                                    return false;
                                }
                            }
                            local_w_nodes.push(v);
                        }
                    }
                    w_nodes.extend(local_w_nodes);
                    w_pairs.extend(local_w_pairs);
                    true
                };

            // Check that every active `inv_role`-successor `u != chosen` of `dep` is
            // provably safe under one of three complete conditions:
            //   (a) Already covered: `(inv_creation_role, u)` is active on `dep` at
            //       `>= c_u` (plus coinductive `(succ_node, u) ∉ F` if `L(succ_node) <= L(u)`).
            //   (b) Provably disjoint: `u` is unflagged/unmarked and shares a
            //       complementary concept pair with `succ_node` (`L(u)^I ∩ L(succ_node)^I = ∅`).
            //   (c) Provably creation-role-free independent neighbor (a48 MINOR-4):
            //       `u != succ_node`, `!L(succ_node) <= L(u)`, `u` is clean/unmarked/non-stale,
            //       has no self-edge on `role = inv(inv_role)` or `creation_role = inv(inv_creation_role)`,
            //       has ZERO active `creation_role`-successors, and every active `role`-successor
            //       `v` of `u` is clean/unmarked, satisfies `L(v) <= L(dep)` (plus coinductive
            //       `(v, dep) ∉ F` when `v != dep` has records), and every positive creation role
            //       `c'` on `(u, role, v)` has `inv(c')` either subsumed by `inv_role` or already
            //       active on `dep` for `u` at `>= c_u` (so `u`'s own functional merges add zero
            //       new concepts or role assertions to `dep`, and `u` never gains `creation_role`).
            let check_competitors =
                |algo: &mut Self,
                 succ_node: SatNodeId,
                 chosen: SatNodeId,
                 role_reqs: &[(RoleId, RoleId, Cint64)],
                 active_by_role: &[smallvec::SmallVec<[(SatNodeId, Cint64); 4]>],
                 w_nodes: &mut Vec<SatNodeId>,
                 w_pairs: &mut Vec<usize>,
                 rng: &mut Option<u64>,
                 stale_cache: &mut crate::fxhash::FxHashMap<SatNodeId, bool>,
                 subset_cache: &mut crate::fxhash::FxHashMap<(SatNodeId, SatNodeId), bool>,
                 delta_cache: &mut crate::fxhash::FxHashMap<
                     (RoleId, RoleId),
                     Vec<NegLink<RoleId>>,
                 >,
                 dep_card_cache: &mut crate::fxhash::FxHashMap<SatNodeId, bool>,
                 summary_cache: &mut Option<InertRoleSummary>,
                 reject_budget: &mut usize,
                 ctx: &mut CalculationAlgorithmContextBase|
                 -> bool {
                    let succ_has_records = records_by_origin.contains_key(&succ_node);
                    for (role_i, &(inv_role, inv_creation_role, _)) in role_reqs.iter().enumerate() {
                        let mut dep_inv_role_crs_cache: Option<
                            Option<
                                smallvec::SmallVec<
                                    [(SatNodeId, smallvec::SmallVec<[RoleId; 2]>); 4],
                                >,
                            >,
                        > = None;
                        for &(u, c_u) in &active_by_role[role_i] {
                            if u == chosen {
                                continue;
                            }
                            let covered = Self::dep_active_successor_count(
                                dep_linked,
                                inv_creation_role,
                                u,
                                ctx,
                            )
                            .is_some_and(|c| c >= c_u);
                            if covered {
                                if succ_has_records && u != succ_node {
                                    let is_sub = if let Some(&v) =
                                        subset_cache.get(&(succ_node, u))
                                    {
                                        v
                                    } else {
                                        let v = algo.is_individual_node_label_merging_subset(
                                            succ_node, u, true, ctx,
                                        );
                                        subset_cache.insert((succ_node, u), v);
                                        v
                                    };
                                    if is_sub {
                                        if !is_clean_node(
                                            u,
                                            m_indirect,
                                            ctx,
                                            &algo.singleton_carriers,
                                        ) {
                                            return false;
                                        }
                                        w_nodes.push(u);
                                        let Some(&c_idx) = pair_idx.get(&(succ_node, u)) else {
                                            return false;
                                        };
                                        if failed[c_idx] {
                                            return false;
                                        }
                                        w_pairs.push(c_idx);
                                    }
                                }
                                continue;
                            }
                            if !is_flagged_or_marked(u, m_indirect, ctx)
                                && Self::labels_have_complementary_concept(u, succ_node, ctx)
                            {
                                w_nodes.push(u);
                                continue;
                            }
                            // Case (c): provably creation-role-free independent neighbor.
                            let mut c_fail_tag: &'static str = "eq_succ";
                            if u != succ_node {
                                if !is_clean_node(u, m_indirect, ctx, &algo.singleton_carriers) {
                                    c_fail_tag = "u_unclean";
                                } else {
                                    let succ_le_u = if let Some(&v) =
                                        subset_cache.get(&(succ_node, u))
                                    {
                                        v
                                    } else {
                                        let v = algo.is_individual_node_label_merging_subset(
                                            succ_node, u, true, ctx,
                                        );
                                        subset_cache.insert((succ_node, u), v);
                                        v
                                    };
                                    if succ_le_u {
                                        c_fail_tag = "succ_le_u";
                                    } else {
                                        let role = algo.get_inverse_role(inv_role, ctx);
                                        let creation_role =
                                            algo.get_inverse_role(inv_creation_role, ctx);
                                        let u_linked = ctx
                                            .process_context_mut()
                                            .sat_node_ext_linked_role_successor_hash(u, false);
                                        if role.is_none() || creation_role.is_none() {
                                            c_fail_tag = "no_inv_role";
                                        } else if *stale_cache.entry(u).or_insert_with(|| {
                                            Self::dep_has_uncollected_successor_links(
                                                u, u_linked, ctx,
                                            )
                                        }) {
                                            c_fail_tag = "u_stale";
                                        } else if Self::sat_node_has_self_edge_for_role(
                                            u,
                                            creation_role,
                                            ctx,
                                        ) || Self::sat_node_has_self_edge_for_role(u, role, ctx)
                                        {
                                            c_fail_tag = "u_self";
                                        } else {
                                            let indep_ok = if u_linked.is_none() {
                                                true
                                            } else {
                                                let no_creation_succ =
                                                    Self::dep_active_role_successors(
                                                        u_linked,
                                                        creation_role,
                                                        ctx,
                                                    )
                                                    .is_some_and(|sv| sv.is_empty());
                                                if !no_creation_succ {
                                                    c_fail_tag = "u_has_c_succ";
                                                    false
                                                } else if let Some(u_role_succs) =
                                                    Self::dep_active_role_successors_with_creation_roles(
                                                        u_linked, role, ctx,
                                                    )
                                                {
                                                    let mut all_v_ok = true;
                                                    for (v, crs) in u_role_succs {
                                                        if !is_clean_node(
                                                            v,
                                                            m_indirect,
                                                            ctx,
                                                            &algo.singleton_carriers,
                                                        ) {
                                                            c_fail_tag = "v_unclean";
                                                            all_v_ok = false;
                                                            break;
                                                        }
                                                        let v_le_dep = if let Some(&val) =
                                                            subset_cache.get(&(v, dep))
                                                        {
                                                            val
                                                        } else {
                                                            let val = algo
                                                                .is_individual_node_label_merging_subset(
                                                                    v, dep, true, ctx,
                                                                );
                                                            subset_cache.insert((v, dep), val);
                                                            val
                                                        };
                                                        if !v_le_dep {
                                                            c_fail_tag = "v_not_le_dep";
                                                            all_v_ok = false;
                                                            break;
                                                        }
                                                        if records_by_origin.contains_key(&v)
                                                            && v != dep
                                                        {
                                                            let Some(&c_idx) =
                                                                pair_idx.get(&(v, dep))
                                                            else {
                                                                c_fail_tag = "v_dep_not_in_P";
                                                                all_v_ok = false;
                                                                break;
                                                            };
                                                            if failed[c_idx] {
                                                                c_fail_tag = "v_dep_failed";
                                                                all_v_ok = false;
                                                                break;
                                                            }
                                                            w_pairs.push(c_idx);
                                                        }
                                                        let crs_ok = crs.iter().all(|&c_prime| {
                                                            let inv_c_prime = algo
                                                                .get_inverse_role(c_prime, ctx);
                                                            inv_c_prime.is_some()
                                                                && (Self::rbox_role_subsumes_all_super_roles(
                                                                    inv_role,
                                                                    inv_c_prime,
                                                                    ctx,
                                                                ) || Self::dep_active_successor_count(
                                                                    dep_linked,
                                                                    inv_c_prime,
                                                                    u,
                                                                    ctx,
                                                                )
                                                                .is_some_and(|c| c >= c_u))
                                                        });
                                                        if !crs_ok {
                                                            c_fail_tag = "v_cr_uncovered";
                                                            all_v_ok = false;
                                                            break;
                                                        }
                                                        w_nodes.push(v);
                                                    }
                                                    all_v_ok
                                                } else {
                                                    c_fail_tag = "u_role_succs_none";
                                                    false
                                                }
                                            };
                                            if indep_ok {
                                                w_nodes.push(u);
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                            // Case (d): Model-theoretic truth-invariant edge upgrade on `(dep, u)`.
                            let mut d_nodes = Vec::new();
                            let mut d_pairs = Vec::new();
                            if upgrade_is_fixpoint_inert(
                                algo,
                                u,
                                inv_role,
                                inv_creation_role,
                                c_u,
                                &mut d_nodes,
                                &mut d_pairs,
                                stale_cache,
                                subset_cache,
                                delta_cache,
                                summary_cache,
                                reject_budget,
                                ctx,
                            ) {
                                let mut chain_ok = true;
                                if succ_has_records {
                                    if u == succ_node {
                                        if let Some(&s_idx) = pair_idx.get(&(succ_node, succ_node))
                                        {
                                            if failed[s_idx] {
                                                chain_ok = false;
                                            } else {
                                                d_pairs.push(s_idx);
                                            }
                                        } else {
                                            chain_ok = false;
                                        }
                                    } else {
                                        let is_sub = if let Some(&v) =
                                            subset_cache.get(&(succ_node, u))
                                        {
                                            v
                                        } else {
                                            let v = algo.is_individual_node_label_merging_subset(
                                                succ_node, u, true, ctx,
                                            );
                                            subset_cache.insert((succ_node, u), v);
                                            v
                                        };
                                        if is_sub {
                                            if let Some(&c_idx) = pair_idx.get(&(succ_node, u)) {
                                                if failed[c_idx] {
                                                    chain_ok = false;
                                                } else {
                                                    d_pairs.push(c_idx);
                                                }
                                            } else {
                                                chain_ok = false;
                                            }
                                        }
                                    }
                                }
                                if chain_ok {
                                    w_nodes.extend(d_nodes);
                                    w_pairs.extend(d_pairs);
                                    continue;
                                }
                            }
                            // Case (e): 1-hop non-dominated isomorphic subtree replacement.
                            // Replace the copies of `(dep, q, u)` for every active creation
                            // role `q` of `(dep, inv_role, u)` with fresh disjoint isomorphic
                            // tree copies of `(dep --r_w--> w)`, where `w != u` is a clean
                            // non-dominated active `inv_role`-successor of `dep` (`L(u) <= L(w)`),
                            // `r_w` subsumes `q` and every `inv(c')` of `w`'s `role`-successors,
                            // duplicating `(dep --r_w--> w)` cannot violate any cardinality or
                            // functionality constraint, and `(dep --r_w--> w)` itself directly
                            // passes as `chosen` / Case (a) / Case (b) / Case (c) (no cycles).
                            let mut e_fail_tag: &'static str = "precond";
                            let dep_has_card = *dep_card_cache
                                .entry(dep)
                                .or_insert_with(|| Self::dep_has_cardinality_restriction(dep, ctx));
                            if u == dep {
                                e_fail_tag = "u_eq_dep";
                            } else if !is_clean_node(dep, m_indirect, ctx, &algo.singleton_carriers) {
                                e_fail_tag = "dep_unclean";
                            } else if !is_clean_node(u, m_indirect, ctx, &algo.singleton_carriers) {
                                e_fail_tag = "u_unclean";
                            } else {
                                let role = algo.get_inverse_role(inv_role, ctx);
                                let creation_role =
                                    algo.get_inverse_role(inv_creation_role, ctx);
                                if role.is_none() || creation_role.is_none() {
                                    e_fail_tag = "no_inv";
                                } else {
                                    let dep_role_succs_with_crs =
                                        dep_inv_role_crs_cache.get_or_insert_with(|| {
                                            Self::dep_active_role_successors_with_creation_roles(
                                                dep_linked, inv_role, ctx,
                                            )
                                        });
                                    if dep_role_succs_with_crs.is_none() {
                                        e_fail_tag = "dep_crs_none";
                                    }
                                    if let Some(dep_crs_list) = dep_role_succs_with_crs.as_ref() {
                                        if let Some((_, q_u)) =
                                            dep_crs_list.iter().find(|(n, _)| *n == u)
                                        {
                                            let inert_summary = summary_cache
                                                .get_or_insert_with(|| build_inert_summary(ctx));
                                            let mut e_nodes: Vec<SatNodeId> = vec![dep, u];
                                            let mut e_pairs: Vec<usize> = Vec::new();
                                            let u_has_records =
                                                records_by_origin.contains_key(&u);
                                            let mut all_q_covered = true;
                                            let mut w_indices: smallvec::SmallVec<[usize; 8]> =
                                                (0..dep_crs_list.len()).collect();
                                            Self::verify_shuffle_slice(&mut w_indices, rng);
                                            for &q in q_u {
                                                let mut q_found = false;
                                                for &wi in &w_indices {
                                                    let (w, q_w) = &dep_crs_list[wi];
                                                    let w = *w;
                                                    if w == u || w == dep {
                                                        continue;
                                                    }
                                                    if !is_clean_node(
                                                        w,
                                                        m_indirect,
                                                        ctx,
                                                        &algo.singleton_carriers,
                                                    ) {
                                                        e_fail_tag = "w_unclean";
                                                        continue;
                                                    }
                                                    let u_le_w = if let Some(&v) =
                                                        subset_cache.get(&(u, w))
                                                    {
                                                        v
                                                    } else {
                                                        let v = algo
                                                            .is_individual_node_label_merging_subset(
                                                                u, w, true, ctx,
                                                            );
                                                        subset_cache.insert((u, w), v);
                                                        v
                                                    };
                                                    if !u_le_w {
                                                        if w == chosen {
                                                            e_fail_tag = "u_not_le_chosen";
                                                        }
                                                        continue;
                                                    }
                                                    let mut w_local_nodes: Vec<SatNodeId> =
                                                        vec![w];
                                                    let mut w_local_pairs: Vec<usize> = Vec::new();
                                                    if u_has_records {
                                                        let Some(&uw_idx) = pair_idx.get(&(u, w))
                                                        else {
                                                            e_fail_tag = "uw_not_in_P";
                                                            continue;
                                                        };
                                                        if failed[uw_idx] {
                                                            e_fail_tag = "uw_failed";
                                                            continue;
                                                        }
                                                        w_local_pairs.push(uw_idx);
                                                    }
                                                    let w_linked = ctx
                                                        .process_context_mut()
                                                        .sat_node_ext_linked_role_successor_hash(
                                                            w, false,
                                                        );
                                                    if *stale_cache.entry(w).or_insert_with(|| {
                                                        Self::dep_has_uncollected_successor_links(
                                                            w, w_linked, ctx,
                                                        )
                                                    }) {
                                                        e_fail_tag = "w_stale";
                                                        continue;
                                                    }
                                                    if Self::sat_node_has_self_edge_for_role(
                                                        w,
                                                        creation_role,
                                                        ctx,
                                                    ) || Self::sat_node_has_self_edge_for_role(
                                                        w, role, ctx,
                                                    ) {
                                                        e_fail_tag = "w_self";
                                                        continue;
                                                    }
                                                    let c_w = active_by_role[role_i]
                                                        .iter()
                                                        .find(|&&(n, _)| n == w)
                                                        .map(|&(_, c)| c)
                                                        .unwrap_or(1);
                                                    let w_role_succs = if w_linked.is_none() {
                                                        Some(smallvec::SmallVec::new())
                                                    } else {
                                                        Self::dep_active_role_successors_with_creation_roles(
                                                            w_linked, role, ctx,
                                                        )
                                                    };
                                                    let Some(w_role_succs) = w_role_succs else {
                                                        e_fail_tag = "w_role_succs_none";
                                                        continue;
                                                    };
                                                    let mut w_v_ok = true;
                                                    let mut w_inv_c_primes: smallvec::SmallVec<
                                                        [RoleId; 4],
                                                    > = smallvec::SmallVec::new();
                                                    for (v, v_crs) in &w_role_succs {
                                                        let v = *v;
                                                        if !is_clean_node(
                                                            v,
                                                            m_indirect,
                                                            ctx,
                                                            &algo.singleton_carriers,
                                                        ) {
                                                            e_fail_tag = "wv_unclean";
                                                            w_v_ok = false;
                                                            break;
                                                        }
                                                        let v_le_dep = if let Some(&val) =
                                                            subset_cache.get(&(v, dep))
                                                        {
                                                            val
                                                        } else {
                                                            let val = algo
                                                                .is_individual_node_label_merging_subset(
                                                                    v, dep, true, ctx,
                                                                );
                                                            subset_cache.insert((v, dep), val);
                                                            val
                                                        };
                                                        if !v_le_dep {
                                                            e_fail_tag = "wv_not_le_dep";
                                                            w_v_ok = false;
                                                            break;
                                                        }
                                                        if records_by_origin.contains_key(&v)
                                                            && v != dep
                                                        {
                                                            let Some(&vd_idx) =
                                                                pair_idx.get(&(v, dep))
                                                            else {
                                                                e_fail_tag = "wvd_not_in_P";
                                                                w_v_ok = false;
                                                                break;
                                                            };
                                                            if failed[vd_idx] {
                                                                e_fail_tag = "wvd_failed";
                                                                w_v_ok = false;
                                                                break;
                                                            }
                                                            w_local_pairs.push(vd_idx);
                                                        }
                                                        for &c_prime in v_crs {
                                                            let inv_cp = algo
                                                                .get_inverse_role(c_prime, ctx);
                                                            if inv_cp.is_none() {
                                                                e_fail_tag = "w_no_inv_cp";
                                                                w_v_ok = false;
                                                                break;
                                                            }
                                                            if !w_inv_c_primes.contains(&inv_cp) {
                                                                w_inv_c_primes.push(inv_cp);
                                                            }
                                                        }
                                                        if !w_v_ok {
                                                            break;
                                                        }
                                                        w_local_nodes.push(v);
                                                    }
                                                    if !w_v_ok {
                                                        continue;
                                                    }
                                                    let mut rw_cands: smallvec::SmallVec<
                                                        [RoleId; 4],
                                                    > = smallvec::SmallVec::new();
                                                    if w == chosen
                                                        && Self::dep_active_successor_count(
                                                            dep_linked,
                                                            inv_creation_role,
                                                            w,
                                                            ctx,
                                                        )
                                                        .is_some()
                                                    {
                                                        rw_cands.push(inv_creation_role);
                                                    }
                                                    for &r_cand in q_w {
                                                        if !rw_cands.contains(&r_cand)
                                                            && Self::dep_active_successor_count(
                                                                dep_linked, r_cand, w, ctx,
                                                            )
                                                            .is_some()
                                                        {
                                                            rw_cands.push(r_cand);
                                                        }
                                                    }
                                                    // Try every single active role `r_w` first, then
                                                    // the full active role bundle `rw_cands` on `(dep, w)`
                                                    // (for multi-sub-role functional merges such as
                                                    // OpenGALEN7 `StatusAttribute` sub-roles).
                                                    let bundle_trials = if rw_cands.len() > 1 {
                                                        rw_cands.len() + 1
                                                    } else {
                                                        rw_cands.len()
                                                    };
                                                    for trial in 0..bundle_trials {
                                                        let bundle: &[RoleId] = if trial < rw_cands.len() {
                                                            std::slice::from_ref(&rw_cands[trial])
                                                        } else {
                                                            &rw_cands[..]
                                                        };
                                                        if !bundle.iter().any(|&r_w| {
                                                            Self::rbox_role_subsumes_all_super_roles(
                                                                r_w, q, ctx,
                                                            )
                                                        }) {
                                                            e_fail_tag = "rw_no_sub_q";
                                                            continue;
                                                        }
                                                        if !w_inv_c_primes.iter().all(|&inv_cp| {
                                                            bundle.iter().any(|&r_w| {
                                                                Self::rbox_role_subsumes_all_super_roles(
                                                                    r_w, inv_cp, ctx,
                                                                )
                                                            })
                                                        }) {
                                                            e_fail_tag = "rw_no_sub_cp";
                                                            continue;
                                                        }
                                                        if let Err(dup_err) =
                                                            bundle_is_safe_to_duplicate(
                                                                bundle,
                                                                role,
                                                                dep_has_card,
                                                                inert_summary,
                                                                ctx,
                                                            )
                                                        {
                                                            e_fail_tag = dup_err;
                                                            continue;
                                                        }
                                                        let mut rw_pairs = w_local_pairs.clone();
                                                        let direct_ok = if bundle.iter().any(|&r_w| {
                                                            Self::rbox_role_subsumes_all_super_roles(
                                                                r_w,
                                                                inv_creation_role,
                                                                ctx,
                                                            )
                                                        }) && (w == chosen
                                                            || Self::dep_active_successor_count(
                                                                dep_linked,
                                                                inv_creation_role,
                                                                w,
                                                                ctx,
                                                            )
                                                            .is_some_and(|c| c >= c_w))
                                                        {
                                                            let mut chain_ok = true;
                                                            if w != chosen
                                                                && succ_has_records
                                                                && w != succ_node
                                                            {
                                                                let s_le_w = if let Some(&v) =
                                                                    subset_cache
                                                                        .get(&(succ_node, w))
                                                                {
                                                                    v
                                                                } else {
                                                                    let v = algo
                                                                        .is_individual_node_label_merging_subset(
                                                                            succ_node, w, true, ctx,
                                                                        );
                                                                    subset_cache
                                                                        .insert((succ_node, w), v);
                                                                    v
                                                                };
                                                                if s_le_w {
                                                                    if let Some(&sw_idx) = pair_idx
                                                                        .get(&(succ_node, w))
                                                                    {
                                                                        if failed[sw_idx] {
                                                                            chain_ok = false;
                                                                        } else {
                                                                            rw_pairs.push(sw_idx);
                                                                        }
                                                                    } else {
                                                                        chain_ok = false;
                                                                    }
                                                                }
                                                            }
                                                            chain_ok
                                                        } else if w != succ_node
                                                            && w_inv_c_primes.iter().all(|&inv_cp| {
                                                                Self::rbox_role_subsumes_all_super_roles(
                                                                    inv_role, inv_cp, ctx,
                                                                ) || Self::dep_active_successor_count(
                                                                    dep_linked, inv_cp, w, ctx,
                                                                )
                                                                .is_some_and(|c| c >= c_w)
                                                            })
                                                        {
                                                            if Self::labels_have_complementary_concept(
                                                                w, succ_node, ctx,
                                                            ) {
                                                                true
                                                            } else {
                                                                let s_le_w = if let Some(&v) =
                                                                    subset_cache
                                                                        .get(&(succ_node, w))
                                                                {
                                                                    v
                                                                } else {
                                                                    let v = algo
                                                                        .is_individual_node_label_merging_subset(
                                                                            succ_node, w, true, ctx,
                                                                        );
                                                                    subset_cache
                                                                        .insert((succ_node, w), v);
                                                                    v
                                                                };
                                                                !s_le_w
                                                                    && (w_linked.is_none()
                                                                        || Self::dep_active_role_successors(
                                                                            w_linked,
                                                                            creation_role,
                                                                            ctx,
                                                                        )
                                                                        .is_some_and(|sv| {
                                                                            sv.is_empty()
                                                                        }))
                                                            }
                                                        } else {
                                                            false
                                                        };
                                                        if !direct_ok {
                                                            e_fail_tag = "w_not_direct";
                                                        }
                                                        if direct_ok {
                                                            e_nodes.extend(w_local_nodes);
                                                            e_pairs.extend(rw_pairs);
                                                            q_found = true;
                                                            break;
                                                        }
                                                    }
                                                    if q_found {
                                                        break;
                                                    }
                                                }
                                                if !q_found {
                                                    all_q_covered = false;
                                                    break;
                                                }
                                            }
                                            if all_q_covered {
                                                w_nodes.extend(e_nodes);
                                                w_pairs.extend(e_pairs);
                                                continue;
                                            }
                                        }
                                    }
                                }
                            }
                            if trace_level >= 3 {
                                let ir_tag = ctx.ontology_arenas().role(inv_role).get_role_tag();
                                let icr_tag = ctx
                                    .ontology_arenas()
                                    .role(inv_creation_role)
                                    .get_role_tag();
                                eprintln!(
                                    "SAT-PRED-COMP-FAIL origin={:?} dep={:?} succ={:?} chosen={:?} u={:?} inv_r={} inv_cr={} why={} e_why={}",
                                    origin, dep, succ_node, chosen, u, ir_tag, icr_tag, c_fail_tag, e_fail_tag
                                );
                            }
                            return false;
                        }
                    }
                    true
                };

            for (succ_node, role_reqs) in groups {
                let succ_node = *succ_node;
                if is_flagged_or_marked(succ_node, m_indirect, ctx) {
                    return Err(FailReason::Unclean);
                }
                watched_nodes.push(succ_node);

                // Collect active non-nominal successors for every trigger role in the group.
                let mut active_by_role: smallvec::SmallVec<
                    [smallvec::SmallVec<[(SatNodeId, Cint64); 4]>; 4],
                > = smallvec::SmallVec::with_capacity(role_reqs.len());
                for &(inv_role, _, _) in role_reqs {
                    let cached_succs = active_succs_cache
                        .entry((dep_linked, inv_role))
                        .or_insert_with(|| {
                            Self::dep_active_role_successors(dep_linked, inv_role, ctx)
                        });
                    let Some(succs) = cached_succs.clone() else {
                        return Err(FailReason::Unclean);
                    };
                    active_by_role.push(succs);
                }

                // Path 1: exact witness `w = succ_node` (physically present `inv_creation_role`
                // OR active `inv_role` whose upgrade to `inv_creation_role` is provably
                // truth-invariant on the canonical saturation model).
                let mut p1_nodes = Vec::new();
                let mut p1_pairs = Vec::new();
                let mut exact_roles_ok = true;
                let mut used_inert_exact = false;
                for &(inv_role, inv_creation_role, req_count) in role_reqs {
                    let trigger_cnt =
                        Self::dep_active_successor_count(dep_linked, inv_role, succ_node, ctx)
                            .unwrap_or(0);
                    let eff_req = req_count.max(trigger_cnt);
                    let phys_ok = Self::dep_active_successor_count(
                        dep_linked,
                        inv_creation_role,
                        succ_node,
                        ctx,
                    )
                    .is_some_and(|c| c >= eff_req);
                    if phys_ok {
                        continue;
                    }
                    if trigger_cnt >= eff_req
                        && upgrade_is_fixpoint_inert(
                            algo,
                            succ_node,
                            inv_role,
                            inv_creation_role,
                            eff_req,
                            &mut p1_nodes,
                            &mut p1_pairs,
                            stale_cache,
                            subset_cache,
                            delta_cache,
                            summary_cache,
                            reject_budget,
                            ctx,
                        )
                    {
                        used_inert_exact = true;
                        continue;
                    }
                    exact_roles_ok = false;
                    break;
                }
                if exact_roles_ok && used_inert_exact && records_by_origin.contains_key(&succ_node)
                {
                    if let Some(&s_idx) = pair_idx.get(&(succ_node, succ_node)) {
                        if failed[s_idx] {
                            exact_roles_ok = false;
                        } else {
                            p1_pairs.push(s_idx);
                        }
                    } else {
                        exact_roles_ok = false;
                    }
                }
                if exact_roles_ok {
                    if check_competitors(
                        algo,
                        succ_node,
                        succ_node,
                        role_reqs,
                        &active_by_role,
                        &mut p1_nodes,
                        &mut p1_pairs,
                        rng,
                        stale_cache,
                        subset_cache,
                        delta_cache,
                        dep_card_cache,
                        summary_cache,
                        reject_budget,
                        ctx,
                    ) {
                        watched_nodes.extend(p1_nodes);
                        watched_pairs.extend(p1_pairs);
                        local_exact += 1;
                        continue;
                    }
                }

                // Path 2: single clean replacement witness `w != succ_node`.
                if !is_clean_node(succ_node, m_indirect, ctx, &algo.singleton_carriers) {
                    return Err(FailReason::Unclean);
                }
                let mut candidates: Vec<SatNodeId> = active_by_role[0]
                    .iter()
                    .map(|&(c, _)| c)
                    .filter(|&c| c != succ_node)
                    .collect();
                Self::verify_shuffle_slice(&mut candidates, rng);
                let mut found_replacement = false;
                let mut saw_unclean = false;
                let mut saw_chain_fail = false;
                let mut saw_competitor_fail = false;
                for cand in candidates {
                    if !is_clean_node(cand, m_indirect, ctx, &algo.singleton_carriers) {
                        saw_unclean = true;
                        continue;
                    }
                    let all_roles_ok =
                        role_reqs
                            .iter()
                            .all(|&(inv_role, inv_creation_role, req_count)| {
                                let Some(trigger_cnt) = Self::dep_active_successor_count(
                                    dep_linked, inv_role, cand, ctx,
                                ) else {
                                    return false;
                                };
                                let eff_req = req_count.max(trigger_cnt);
                                Self::dep_active_successor_count(
                                    dep_linked,
                                    inv_creation_role,
                                    cand,
                                    ctx,
                                )
                                .is_some_and(|c| c >= eff_req)
                            });
                    if !all_roles_ok {
                        continue;
                    }
                    let is_sub = if let Some(&v) = subset_cache.get(&(succ_node, cand)) {
                        v
                    } else {
                        let v = algo.is_individual_node_label_merging_subset(
                            succ_node, cand, true, ctx,
                        );
                        subset_cache.insert((succ_node, cand), v);
                        v
                    };
                    if !is_sub {
                        continue;
                    }
                    let mut p2_nodes = vec![cand];
                    let mut p2_pairs = Vec::new();
                    let is_chained = records_by_origin.contains_key(&succ_node);
                    if is_chained {
                        let Some(&child_idx) = pair_idx.get(&(succ_node, cand)) else {
                            saw_chain_fail = true;
                            continue;
                        };
                        if failed[child_idx] {
                            saw_chain_fail = true;
                            continue;
                        }
                        p2_pairs.push(child_idx);
                    }
                    if !check_competitors(
                        algo,
                        succ_node,
                        cand,
                        role_reqs,
                        &active_by_role,
                        &mut p2_nodes,
                        &mut p2_pairs,
                        rng,
                        stale_cache,
                        subset_cache,
                        delta_cache,
                        dep_card_cache,
                        summary_cache,
                        reject_budget,
                        ctx,
                    ) {
                        saw_competitor_fail = true;
                        continue;
                    }
                    watched_nodes.extend(p2_nodes);
                    watched_pairs.extend(p2_pairs);
                    if is_chained {
                        local_chain += 1;
                    } else {
                        local_sup += 1;
                    }
                    found_replacement = true;
                    break;
                }
                if !found_replacement {
                    if saw_competitor_fail {
                        return Err(FailReason::NonUniq);
                    } else if saw_chain_fail {
                        return Err(FailReason::Chain);
                    } else if saw_unclean && active_by_role[0].len() <= 1 {
                        return Err(FailReason::Unclean);
                    } else if active_by_role[0].len() > 1 {
                        return Err(FailReason::NonUniq);
                    } else {
                        if trace_level >= 3 {
                            let req_tags: Vec<_> = role_reqs
                                .iter()
                                .map(|&(ir, icr, cnt)| {
                                    (
                                        ctx.ontology_arenas().role(ir).get_role_tag(),
                                        ctx.ontology_arenas().role(icr).get_role_tag(),
                                        cnt,
                                    )
                                })
                                .collect();
                            eprintln!(
                                "SAT-PRED-NOCAND origin={:?} dep={:?} succ={:?} reqs={:?} active0={:?}",
                                origin, dep, succ_node, req_tags, active_by_role[0]
                            );
                        }
                        return Err(FailReason::NoCand);
                    }
                }
            }
            Ok((local_exact, local_sup, local_chain))
        };

        let mut failed: Vec<bool> = vec![false; pairs.len()];
        let mut m_direct: crate::fxhash::FxHashSet<SatNodeId> =
            crate::fxhash::FxHashSet::default();
        let mut m_indirect: crate::fxhash::FxHashSet<SatNodeId> =
            crate::fxhash::FxHashSet::default();
        let mut direct_queue: Vec<SatNodeId> = Vec::new();
        let mut indirect_queue: Vec<SatNodeId> = Vec::new();
        let mut pair_waiters_on_node: crate::fxhash::FxHashMap<SatNodeId, Vec<usize>> =
            crate::fxhash::FxHashMap::default();
        let mut pair_waiters_on_pair: Vec<Vec<usize>> = vec![Vec::new(); pairs.len()];

        let mut pair_worklist: Vec<usize> = (0..pairs.len()).collect();
        Self::verify_shuffle_slice(&mut pair_worklist, &mut shuffle_rng);
        let mut in_worklist: Vec<bool> = vec![true; pairs.len()];

        let enqueue_direct = |n: SatNodeId,
                              m_direct: &mut crate::fxhash::FxHashSet<SatNodeId>,
                              direct_queue: &mut Vec<SatNodeId>,
                              m_indirect: &mut crate::fxhash::FxHashSet<SatNodeId>,
                              indirect_queue: &mut Vec<SatNodeId>| {
            if n.is_some() && m_direct.insert(n) {
                direct_queue.push(n);
                if m_indirect.insert(n) {
                    indirect_queue.push(n);
                }
            }
        };

        Self::verify_shuffle_slice(&mut initial_direct_marks, &mut shuffle_rng);
        for n in initial_direct_marks {
            enqueue_direct(
                n,
                &mut m_direct,
                &mut direct_queue,
                &mut m_indirect,
                &mut indirect_queue,
            );
        }

        let (
            mut st_exact,
            mut st_sup,
            mut st_chain,
            mut st_no_hash,
            mut st_stale,
            mut st_nonuniq,
            mut st_no_cand,
            mut st_unclean,
        ) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);

        let mut watched_nodes: Vec<SatNodeId> = Vec::new();
        let mut watched_pairs: Vec<usize> = Vec::new();

        while !direct_queue.is_empty()
            || !indirect_queue.is_empty()
            || !pair_worklist.is_empty()
        {
            // Rule 2: close `m_direct` under `copy_depending ∪ extra_dep_edges`.
            while let Some(u) = direct_queue.pop() {
                let mut nbrs = dep_neighbors(u, calc_alg_context, &extra_dep_edges);
                Self::verify_shuffle_slice(&mut nbrs, &mut shuffle_rng);
                for v in nbrs {
                    enqueue_direct(
                        v,
                        &mut m_direct,
                        &mut direct_queue,
                        &mut m_indirect,
                        &mut indirect_queue,
                    );
                }
            }

            // Rule 3: close `m_indirect` under `copy_depending ∪ extra_dep_edges ∪ backward_sources`,
            // and wake any pairs watching newly marked indirect nodes.
            while let Some(u) = indirect_queue.pop() {
                if let Some(mut waiters) = pair_waiters_on_node.remove(&u) {
                    Self::verify_shuffle_slice(&mut waiters, &mut shuffle_rng);
                    for p_idx in waiters {
                        if !failed[p_idx] && !in_worklist[p_idx] {
                            in_worklist[p_idx] = true;
                            pair_worklist.push(p_idx);
                        }
                    }
                }
                let mut ind_nbrs = dep_neighbors(u, calc_alg_context, &extra_dep_edges);
                if !calc_alg_context
                    .process_context()
                    .sat_node(u)
                    .is_abox_individual_representation_node()
                {
                    ind_nbrs.extend(
                        calc_alg_context
                            .process_context()
                            .sat_node_role_backward_source_individuals(u),
                    );
                }
                ind_nbrs.sort_unstable_by_key(|n| n.raw);
                ind_nbrs.dedup();
                Self::verify_shuffle_slice(&mut ind_nbrs, &mut shuffle_rng);
                for v in ind_nbrs {
                    if v.is_some() && m_indirect.insert(v) {
                        indirect_queue.push(v);
                    }
                }
            }

            // Rule 1: evaluate next pending pair in `pair_worklist`.
            if let Some(idx) = pair_worklist.pop() {
                in_worklist[idx] = false;
                if failed[idx] {
                    continue;
                }
                let (origin, dep) = pairs[idx];
                watched_nodes.clear();
                watched_pairs.clear();
                match eval_pair(
                    self,
                    origin,
                    dep,
                    &m_indirect,
                    &failed,
                    &mut watched_nodes,
                    &mut watched_pairs,
                    &mut shuffle_rng,
                    &mut stale_cache,
                    &mut active_succs_cache,
                    &mut subset_cache,
                    &mut delta_roles_cache,
                    &mut dep_card_cache,
                    &mut inert_summary_cache,
                    &mut inert_reject_trace_budget,
                    calc_alg_context,
                ) {
                    Ok((ex, su, ch)) => {
                        st_exact += ex;
                        st_sup += su;
                        st_chain += ch;
                        watched_nodes.sort_unstable_by_key(|n| n.raw);
                        watched_nodes.dedup();
                        for &wn in &watched_nodes {
                            pair_waiters_on_node.entry(wn).or_default().push(idx);
                        }
                        watched_pairs.sort_unstable();
                        watched_pairs.dedup();
                        for &wp in &watched_pairs {
                            pair_waiters_on_pair[wp].push(idx);
                        }
                    }
                    Err(reason) => {
                        match reason {
                            FailReason::NoHash => st_no_hash += 1,
                            FailReason::Stale => st_stale += 1,
                            FailReason::Unclean => st_unclean += 1,
                            FailReason::NonUniq => st_nonuniq += 1,
                            FailReason::NoCand => st_no_cand += 1,
                            FailReason::Chain => st_chain += 1,
                        }
                        if trace_level >= 2 {
                            let reason_s = match reason {
                                FailReason::NoHash => "no_hash",
                                FailReason::Stale => "stale",
                                FailReason::Unclean => "unclean",
                                FailReason::NonUniq => "nonuniq",
                                FailReason::NoCand => "no_cand",
                                FailReason::Chain => "chain",
                            };
                            eprintln!(
                                "SAT-PRED-FAIL origin={:?} dep={:?} reason={}",
                                origin, dep, reason_s
                            );
                        }
                        failed[idx] = true;
                        enqueue_direct(
                            dep,
                            &mut m_direct,
                            &mut direct_queue,
                            &mut m_indirect,
                            &mut indirect_queue,
                        );
                        let mut parents = std::mem::take(&mut pair_waiters_on_pair[idx]);
                        Self::verify_shuffle_slice(&mut parents, &mut shuffle_rng);
                        for p_idx in parents {
                            if !failed[p_idx] && !in_worklist[p_idx] {
                                in_worklist[p_idx] = true;
                                pair_worklist.push(p_idx);
                            }
                        }
                    }
                }
            }
        }

        // Debug-build exact least-fixpoint verification: proves no missed wakeups
        // and verifies every pure read-only cache entry against fresh uncached queries.
        #[cfg(debug_assertions)]
        {
            for (&node, &cached_stale) in &stale_cache {
                let linked = calc_alg_context
                    .process_context_mut()
                    .sat_node_ext_linked_role_successor_hash(node, false);
                debug_assert_eq!(
                    cached_stale,
                    Self::dep_has_uncollected_successor_links(node, linked, calc_alg_context),
                    "DP-3 stale_cache mismatch on {:?}",
                    node
                );
            }
            for (&(linked, role), cached_succs) in &active_succs_cache {
                debug_assert_eq!(
                    *cached_succs,
                    Self::dep_active_role_successors(linked, role, calc_alg_context),
                    "DP-3 active_succs_cache mismatch on ({:?}, {:?})",
                    linked,
                    role
                );
            }
            for (&(a, b), &cached_sub) in &subset_cache {
                debug_assert_eq!(
                    cached_sub,
                    self.is_individual_node_label_merging_subset(a, b, true, calc_alg_context),
                    "DP-3 subset_cache mismatch on ({:?}, {:?})",
                    a,
                    b
                );
            }
            for (&(ir, icr), cached_delta) in &delta_roles_cache {
                let base_supers = Self::saturation_indirect_super_roles(ir, calc_alg_context);
                let ext_supers = Self::saturation_indirect_super_roles(icr, calc_alg_context);
                let fresh_delta: Vec<NegLink<RoleId>> = ext_supers
                    .into_iter()
                    .filter(|l| !base_supers.iter().any(|b| *b == *l))
                    .collect();
                debug_assert_eq!(
                    *cached_delta, fresh_delta,
                    "DP-3 delta_roles_cache mismatch on ({:?}, {:?})",
                    ir, icr
                );
            }
            for (&node, &cached_card) in &dep_card_cache {
                debug_assert_eq!(
                    cached_card,
                    Self::dep_has_cardinality_restriction(node, calc_alg_context),
                    "DP-3 dep_card_cache mismatch on {:?}",
                    node
                );
            }
            let mut tmp_nodes = Vec::new();
            let mut tmp_pairs = Vec::new();
            let mut no_rng = None;
            let mut fresh_stale = crate::fxhash::FxHashMap::default();
            let mut fresh_succs = crate::fxhash::FxHashMap::default();
            let mut fresh_sub = crate::fxhash::FxHashMap::default();
            let mut fresh_delta = crate::fxhash::FxHashMap::default();
            let mut fresh_dep_card = crate::fxhash::FxHashMap::default();
            let mut fresh_summary: Option<InertRoleSummary> = None;
            let mut no_budget = 0usize;
            for (idx, &(origin, dep)) in pairs.iter().enumerate() {
                if !failed[idx] {
                    tmp_nodes.clear();
                    tmp_pairs.clear();
                    debug_assert!(
                        eval_pair(
                            self,
                            origin,
                            dep,
                            &m_indirect,
                            &failed,
                            &mut tmp_nodes,
                            &mut tmp_pairs,
                            &mut no_rng,
                            &mut fresh_stale,
                            &mut fresh_succs,
                            &mut fresh_sub,
                            &mut fresh_delta,
                            &mut fresh_dep_card,
                            &mut fresh_summary,
                            &mut no_budget,
                            calc_alg_context,
                        )
                        .is_ok(),
                        "DP-3 fixpoint invariant violated: unfailed pair ({:?}, {:?}) is not covered",
                        origin,
                        dep
                    );
                }
            }
            for &u in &m_direct {
                for v in dep_neighbors(u, calc_alg_context, &extra_dep_edges) {
                    debug_assert!(
                        m_direct.contains(&v),
                        "DP-3 Rule 2 invariant violated: {:?} -> {:?} missing from m_direct",
                        u,
                        v
                    );
                }
            }
            for &u in &m_indirect {
                for v in dep_neighbors(u, calc_alg_context, &extra_dep_edges) {
                    debug_assert!(
                        m_indirect.contains(&v),
                        "DP-3 Rule 3 dep invariant violated: {:?} -> {:?} missing from m_indirect",
                        u,
                        v
                    );
                }
                if !calc_alg_context
                    .process_context()
                    .sat_node(u)
                    .is_abox_individual_representation_node()
                {
                    for s in calc_alg_context
                        .process_context()
                        .sat_node_role_backward_source_individuals(u)
                    {
                        if s.is_some() {
                            debug_assert!(
                                m_indirect.contains(&s),
                                "DP-3 Rule 3 backward invariant violated: {:?} <- {:?} missing from m_indirect",
                                u,
                                s
                            );
                        }
                    }
                }
            }
        }

        // Apply `M_direct` (and any `M_indirect` reachable only via `extra_deps`) monotonically.
        let mut direct_list: Vec<SatNodeId> = m_direct.iter().copied().collect();
        direct_list.sort_unstable_by_key(|n| n.raw);
        Self::verify_shuffle_slice(&mut direct_list, &mut shuffle_rng);
        let marked_deps = direct_list.len();
        for dep in &direct_list {
            self.update_direct_adding_individual_status_flags(
                *dep,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                calc_alg_context,
            );
            self.set_insufficient_node_occured(calc_alg_context);
        }
        let mut indirect_list: Vec<SatNodeId> = m_indirect
            .iter()
            .copied()
            .filter(|n| !m_direct.contains(n))
            .collect();
        indirect_list.sort_unstable_by_key(|n| n.raw);
        Self::verify_shuffle_slice(&mut indirect_list, &mut shuffle_rng);
        if !indirect_list.is_empty() {
            let mut insuff_flags = IndividualSaturationProcessNodeStatusFlags::default();
            insuff_flags.init_status_flags();
            insuff_flags
                .add_flags_code(IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT);
            for n in &indirect_list {
                self.update_indirect_adding_individual_status_flags(
                    *n,
                    &insuff_flags,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            }
        }

        #[cfg(debug_assertions)]
        {
            for &d in &direct_list {
                debug_assert!(
                    calc_alg_context
                        .process_context()
                        .sat_node(d)
                        .propagated_direct_status_flags
                        .has_insufficient_flag(),
                    "DP-3 post-apply invariant: m_direct node {:?} must carry propagated direct INSUFFICIENT",
                    d
                );
            }
            for &n in &indirect_list {
                debug_assert!(
                    calc_alg_context
                        .process_context()
                        .sat_node(n)
                        .indirect_status_flags
                        .has_insufficient_flag(),
                    "DP-3 post-apply invariant: m_indirect node {:?} must carry indirect INSUFFICIENT",
                    n
                );
            }
        }

        if trace_level > 0 {
            let ms = t_verify_start
                .map(|t| t.elapsed().as_secs_f64() * 1000.0)
                .unwrap_or(0.0);
            eprintln!(
                "SAT-PRED-VERIFY pairs={} marked={} exact={} sup={} chain={} no_hash={} stale={} nonuniq={} no_cand={} unclean={} ex_eq={} ex_inc={} ex_full={} ms={:.1}",
                pairs.len(),
                marked_deps,
                st_exact,
                st_sup,
                st_chain,
                st_no_hash,
                st_stale,
                st_nonuniq,
                st_no_cand,
                st_unclean,
                st_ex_eq,
                st_ex_inc,
                st_ex_full,
                ms
            );
        }
    }

    // =======================================================================
    // Subset-mergeability predicates (cpp 1335–1473).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isLinkedIndividualSuccessorNodeMergingSubset`
    /// (the `CSaturationSuccessorData*`/`CSaturationSuccessorData*` dispatcher overload). cpp 1335–1339.
    ///
    /// Unwraps both successor data's `mSuccIndiNode` and delegates to `_for_nodes`.
    pub fn is_linked_individual_successor_node_merging_subset(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CSaturationSuccessorData* subsetIndiSuccData`
        subset_indi_succ_data: SaturationSuccessorDataId,
        // `CSaturationSuccessorData* superIndiSuccData`
        super_indi_succ_data: SaturationSuccessorDataId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let subset_indi_succ_node = calc_alg_context
            .process_context()
            .sat_succ_data(subset_indi_succ_data)
            .get_successor_individual_node();
        let super_indi_succ_node = calc_alg_context
            .process_context()
            .sat_succ_data(super_indi_succ_data)
            .get_successor_individual_node();
        self.is_linked_individual_successor_node_merging_subset_for_nodes(
            indi_proc_sat_node,
            subset_indi_succ_node,
            subset_indi_succ_data,
            super_indi_succ_node,
            super_indi_succ_data,
            role,
            calc_alg_context,
        )
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isLinkedIndividualSuccessorNodeMergingSubset`
    /// (the explicit-node worker overload). cpp 1343–1366. [overload] `_for_nodes` suffix.
    ///
    /// True when the subset successor's link can be merged into the super successor's:
    /// neither is a VALUE-nominal connection; the subset node has no integrated
    /// nominal and no applied data value; the super link is active; the subset
    /// successor cardinality does not exceed the super's; the role's creation-role
    /// set is a merging subset of the super's; and the subset node's label is a
    /// merging subset of the super node's (AND-concepts not ignored).
    pub fn is_linked_individual_successor_node_merging_subset_for_nodes(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CIndividualSaturationProcessNode* subsetIndiSuccNode`
        subset_indi_succ_node: SatNodeId,
        subset_indi_succ_data: SaturationSuccessorDataId,
        super_indi_succ_node: SatNodeId,
        super_indi_succ_data: SaturationSuccessorDataId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (
            subset_value_nominal,
            subset_succ_count,
            super_value_nominal,
            super_active_count,
            super_succ_count,
            super_creation_roles,
        ) = {
            let process_context = calc_alg_context.process_context();
            let subset_data = process_context.sat_succ_data(subset_indi_succ_data);
            let super_data = process_context.sat_succ_data(super_indi_succ_data);
            (
                subset_data.value_nominal_connection,
                subset_data.succ_count,
                super_data.value_nominal_connection,
                super_data.active_count,
                super_data.succ_count,
                calc_alg_context.process_context().creation_roles(super_data.creation_role_linker),
            )
        };
        if subset_value_nominal || super_value_nominal {
            return false;
        }
        {
            let subset_node = calc_alg_context
                .process_context()
                .sat_node(subset_indi_succ_node);
            if subset_node.has_nominal_integrated() {
                return false;
            }
            if subset_node.has_data_value_applied() {
                return false;
            }
        }
        if super_active_count <= 0 {
            return false;
        }
        if subset_succ_count > super_succ_count {
            return false;
        }
        if !self.is_successor_creation_role_merging_subset_for_role(
            role,
            &super_creation_roles,
            calc_alg_context,
        ) {
            return false;
        }
        if !self.is_individual_node_label_merging_subset(
            subset_indi_succ_node,
            super_indi_succ_node,
            false,
            calc_alg_context,
        ) {
            return false;
        }
        let _ = indi_proc_sat_node;
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isSuccessorCreationRoleMergingSubset`
    /// (the `CXNegLinker<CRole*>*`/`CXNegLinker<CRole*>*` overload). cpp 1370–1380.
    ///
    /// True when every non-negated creation-role of `subCreationRoleLinker` is
    /// itself contained in `superCreationRoleLinker` (per the `_for_role` worker).
    pub fn is_successor_creation_role_merging_subset(
        &mut self,
        // `CXNegLinker<CRole*>* subCreationRoleLinker`
        sub_creation_role_linker: &[NegLink<RoleId>],
        // `CXNegLinker<CRole*>* superCreationRoleLinker`
        super_creation_role_linker: &[NegLink<RoleId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        for sub_creation_role_linker_it in sub_creation_role_linker.iter() {
            if !sub_creation_role_linker_it.negated
                && !self.is_successor_creation_role_merging_subset_for_role(
                    sub_creation_role_linker_it.target,
                    super_creation_role_linker,
                    calc_alg_context,
                )
            {
                return false;
            }
        }
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isSuccessorCreationRoleMergingSubset`
    /// (the single-role worker overload). cpp 1382–1391. [overload] `_for_role` suffix.
    ///
    /// True when `subCreationRole` occurs non-negated in `superCreationRoleLinker`.
    pub fn is_successor_creation_role_merging_subset_for_role(
        &mut self,
        sub_creation_role: RoleId,
        // `CXNegLinker<CRole*>* superCreationRoleLinker`
        super_creation_role_linker: &[NegLink<RoleId>],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let _ = calc_alg_context;
        for super_creation_role_linker_it in super_creation_role_linker.iter() {
            if !super_creation_role_linker_it.negated
                && super_creation_role_linker_it.target == sub_creation_role
            {
                return true;
            }
        }
        false
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualNodeLabelMergingSubset`.
    /// cpp 1393–1416.
    ///
    /// True when the subset node's saturation label is a subset of the super node's:
    /// vacuously true if the subset has no label; false if the subset has a label but
    /// the super does not, or if the subset has more concepts; otherwise every subset
    /// concept (skipping AND/AQAND-family positives and OR negatives when
    /// `ignoreANDConcepts`) must be contained in the super label with the same
    /// negation.
    pub fn is_individual_node_label_merging_subset(
        &mut self,
        // `CIndividualSaturationProcessNode* subsetIndiSuccNode`
        subset_indi_succ_node: SatNodeId,
        // `CIndividualSaturationProcessNode* superIndiSuccNode`
        super_indi_succ_node: SatNodeId,
        ignore_and_concepts: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let subset_con_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(subset_indi_succ_node, false);
        let super_con_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(super_indi_succ_node, false);

        if super_con_set.is_none() && subset_con_set.is_some() {
            return false;
        }
        if subset_con_set.is_some() && super_con_set.is_some() {
            let (subset_count, super_count) = {
                let process_context = calc_alg_context.process_context();
                let subset_ref = process_context.reapply_con_sat_label_set(subset_con_set);
                let super_ref = process_context.reapply_con_sat_label_set(super_con_set);
                (subset_ref.get_concept_count(), super_ref.get_concept_count())
            };
            if subset_count > super_count {
                return false;
            }
            let mut subset_iterator = calc_alg_context
                .process_context()
                .sat_label_get_iterator(subset_con_set, true, false);
            while subset_iterator.has_next() {
                let con_des = subset_iterator.get_concept_saturation_descriptor();
                if con_des.is_some() {
                    let (concept, negation, con_code) = {
                        let process_context = calc_alg_context.process_context();
                        let con_des_ref = process_context.con_sat_desc(con_des);
                        let concept = con_des_ref.get_concept();
                        let negation = con_des_ref.get_negation();
                        let con_code = calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_operator_code();
                        (concept, negation, con_code)
                    };
                    let check_containment = !ignore_and_concepts
                        || (!negation
                            && con_code != CCAND
                            && con_code != CCAQAND
                            && con_code != CCIMPLAQAND
                            && con_code != CCBRANCHAQAND)
                        || (negation && con_code != CCOR);
                    if check_containment
                        && Self::sat_label_set_contains_concept_get_negation(
                            super_con_set,
                            concept,
                            calc_alg_context,
                        ) != Some(negation)
                    {
                        return false;
                    }
                }
                subset_iterator.move_next();
            }
        }
        true
    }

    // =======================================================================
    // Mark-ancestors-as-insufficient (cpp 2824–2930).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::markNominalATMOSTRestrictedAncestorsAsInsufficient`.
    /// cpp 2824–2848.
    ///
    /// When a nominal-integrated node's ATMOST is restricted, marks every backward-
    /// propagation source ancestor (for the concept's role) as insufficient and
    /// records the critical predecessor-role cardinality. Returns whether any
    /// ancestor was restricted.
    pub fn mark_nominal_atmost_restricted_ancestors_as_insufficient(
        &mut self,
        // `CConceptSaturationDescriptor* conDes`
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut ancestors_restricted = false;
        let (concept, concept_negation) = {
            let con_des_ref = calc_alg_context.process_context().con_sat_desc(con_des);
            (con_des_ref.get_concept(), con_des_ref.get_negation())
        };
        let role = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_role();
        let backward_prop_hash = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .role_back_prop_hash;
        let is_abox = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .is_abox_individual_representation_node();
        if backward_prop_hash.is_some() && !is_abox {
            let link_linker = calc_alg_context
                .process_context()
                .role_backward_sat_prop_hash(backward_prop_hash)
                .get_role_backward_propagation_data_hash()
                .get(&role)
                .map(|data| data.link_linker)
                .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
            let mut back_prop_link_it = link_linker;
            while back_prop_link_it.is_some() {
                let (source_indi, next_link) = {
                    let link = calc_alg_context
                        .process_context()
                        .backward_sat_prop_link(back_prop_link_it);
                    (link.source_individual, link.next)
                };
                self.update_direct_adding_individual_status_flags(
                    source_indi,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
                ancestors_restricted = true;
                back_prop_link_it = next_link;
            }
        }
        let crit_pred_rol_card_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_critical_predecessor_role_cardinality_hash(*indi_proc_sat_node, true);
        calc_alg_context
            .process_context_mut()
            .critical_predecessor_role_cardinality_hash_add_cardinality(
                crit_pred_rol_card_hash,
                role,
                concept,
                !concept_negation,
            );
        ancestors_restricted
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::markATMOSTRestrictedAncestorsAsInsufficient`.
    /// cpp 2852–2930.
    ///
    /// The qualified analogue: for each backward-propagation source ancestor of the
    /// ATMOST concept's role, decides whether that ancestor is genuinely insufficient
    /// — it is NOT when (allowed cardinality 1, unqualified) the ancestor is the
    /// functionally-restricted successor, or its inverse-role successor toward
    /// `indiProcSatNode` is inactive, or the functionally-restricted successor has
    /// already merged all the creation roles as predecessor / their labels and
    /// creation-role sets are merging subsets. Insufficient ancestors get the
    /// INSUFFICIENT flag; the critical predecessor-role cardinality is recorded.
    /// Returns whether any ancestor was restricted.
    pub fn mark_atmost_restricted_ancestors_as_insufficient(
        &mut self,
        // `CConceptSaturationDescriptor* conDes`
        con_des: ConceptSaturationDescriptorId,
        // `CIndividualSaturationProcessNode* functionallyRestrictedSuccessorNode`
        functionally_restricted_successor_node: SatNodeId,
        // `CXNegLinker<CRole*>* functionallyRestrictedSuccessorCreationRoleLinker`
        functionally_restricted_successor_creation_role_linker: &[NegLink<RoleId>],
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut ancestors_restricted = false;
        let (concept, concept_negation) = {
            let con_des_ref = calc_alg_context.process_context().con_sat_desc(con_des);
            (con_des_ref.get_concept(), con_des_ref.get_negation())
        };
        let (role, allowed_cardinality, concept_has_operands) = {
            let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
            (
                concept_ref.get_role(),
                concept_ref.get_parameter() - Cint64::from(concept_negation),
                !concept_ref.get_operand_list().is_empty(),
            )
        };
        let backward_prop_hash = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .role_back_prop_hash;
        let is_abox = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .is_abox_individual_representation_node();
        if backward_prop_hash.is_some() && !is_abox {
            let link_linker = calc_alg_context
                .process_context()
                .role_backward_sat_prop_hash(backward_prop_hash)
                .get_role_backward_propagation_data_hash()
                .get(&role)
                .map(|data| data.link_linker)
                .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
            let mut back_prop_link_it = link_linker;
            while back_prop_link_it.is_some() {
                let (source_indi, next_link) = {
                    let link = calc_alg_context
                        .process_context()
                        .backward_sat_prop_link(back_prop_link_it);
                    (link.source_individual, link.next)
                };
                let mut ancestor_insufficient = true;
                // Only skip the functional-exemption check when `source_indi`
                // already carries dependent (propagated) direct INSUFFICIENT:
                // otherwise `update_direct_adding_individual_status_flags` below
                // is NOT a no-op — it would promote a non-dependent (e.g. open
                // disjunction) or purely indirect INSUFFICIENT on an exempt
                // ancestor into a dependent direct flag across all of its copy
                // dependents.
                let source_insufficient = calc_alg_context
                    .process_context()
                    .sat_node(source_indi)
                    .propagated_direct_status_flags
                    .has_insufficient_flag();
                #[cfg(debug_assertions)]
                if source_insufficient {
                    let mut insuff_flags = IndividualSaturationProcessNodeStatusFlags::default();
                    insuff_flags.init_status_flags();
                    insuff_flags.add_flags_code(
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    );
                    debug_assert!(
                        !self.requires_direct_adding_individual_status_flags_update(
                            source_indi,
                            &insuff_flags,
                            calc_alg_context,
                        ),
                        "DP-4 source_insufficient skip requires dependent direct INSUFFICIENT already propagated"
                    );
                }
                if !source_insufficient
                    && allowed_cardinality == 1
                    && !concept_has_operands
                    && functionally_restricted_successor_node.is_some()
                {
                    let mut source_indi_mut = source_indi;
                    self.collect_linked_successor_nodes(
                        &mut source_indi_mut,
                        calc_alg_context,
                        INVALID,
                    );
                    let linked_succ_hash = calc_alg_context
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(source_indi, false);
                    if linked_succ_hash.is_some() {
                        let inverse_role = self.get_inverse_role(role, calc_alg_context);
                        let succ_data = calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_hash(linked_succ_hash)
                            .role_succ_data_hash
                            .get(&inverse_role)
                            .copied();
                        if let Some(succ_data) = succ_data.filter(|d| d.is_some()) {
                            let indi_id = calc_alg_context
                                .process_context()
                                .sat_node(*indi_proc_sat_node)
                                .get_individual_id();
                            let succ_role_data = calc_alg_context
                                .process_context()
                                .linked_role_sat_succ_data(succ_data)
                                .succ_node_data_map
                                .get(&indi_id)
                                .copied();
                            if let Some(succ_role_data) = succ_role_data.filter(|d| d.is_some()) {
                                let (active_count, anc_succ_count) = {
                                    let d = calc_alg_context
                                        .process_context()
                                        .sat_succ_data(succ_role_data);
                                    (d.active_count, d.succ_count.max(1))
                                };
                                if active_count <= 0 {
                                    ancestor_insufficient = false;
                                } else {
                                    // Uniform cleanliness check on BOTH `source_indi` and
                                    // `functionally_restricted_successor_node` whether equal
                                    // or distinct (a48 MINOR-1): neither may carry an ABox
                                    // individual, nominal, data value, or value-singleton.
                                    let can_exempt_ancestor = {
                                        let pc = calc_alg_context.process_context();
                                        let is_clean_for_exemption = |node: SatNodeId| {
                                            let sn = pc.sat_node(node);
                                            !sn.is_abox_individual_representation_node()
                                                && !sn.has_nominal_integrated()
                                                && !sn.has_data_value_applied()
                                                && (self.value_singletons.is_empty()
                                                    || !self.singleton_carriers.contains(&node))
                                        };
                                        is_clean_for_exemption(source_indi)
                                            && is_clean_for_exemption(
                                                functionally_restricted_successor_node,
                                            )
                                    };
                                    let func_con_ext_data = if can_exempt_ancestor {
                                        calc_alg_context
                                            .process_context_mut()
                                            .sat_node_functional_concepts_extension_data(
                                                functionally_restricted_successor_node,
                                                false,
                                            )
                                    } else {
                                        Id::NONE
                                    };
                                    let mut label_subset_verified_now = false;
                                    let label_covered = can_exempt_ancestor
                                        && (source_indi == functionally_restricted_successor_node
                                            || (func_con_ext_data.is_some()
                                                && calc_alg_context
                                                    .process_context()
                                                    .sat_indi_node_functional_concept_ext_data(
                                                        func_con_ext_data,
                                                    )
                                                    .has_individual_node_forwarding_predecessor_merged_node(
                                                        source_indi,
                                                    ))
                                            || {
                                                let ok = self
                                                    .is_individual_node_label_merging_subset(
                                                        functionally_restricted_successor_node,
                                                        source_indi,
                                                        true,
                                                        calc_alg_context,
                                                    );
                                                label_subset_verified_now = ok;
                                                ok
                                            });
                                    if label_covered {
                                        let mut roles_covered = true;
                                        let mut strict_ext_roles: Vec<RoleId> = Vec::new();
                                        for creation_role_it in
                                            functionally_restricted_successor_creation_role_linker
                                                .iter()
                                                .filter(|l| !l.negated)
                                        {
                                            let inv_creation_role = self.get_inverse_role(
                                                creation_role_it.target,
                                                calc_alg_context,
                                            );
                                            let forwarded_at_count = func_con_ext_data.is_some()
                                                && calc_alg_context
                                                    .process_context()
                                                    .sat_indi_node_functional_concept_ext_data(
                                                        func_con_ext_data,
                                                    )
                                                    .get_individual_node_forwarding_predecessor_merged_count(
                                                        source_indi,
                                                        *indi_proc_sat_node,
                                                        creation_role_it.target,
                                                    )
                                                    >= anc_succ_count;
                                            if inv_creation_role.is_none()
                                                || (!forwarded_at_count
                                                    && !calc_alg_context
                                                        .process_context()
                                                        .linked_role_successor_hash_has_active_linked_successor(
                                                            linked_succ_hash,
                                                            inv_creation_role,
                                                            *indi_proc_sat_node,
                                                            None,
                                                            anc_succ_count,
                                                        ))
                                            {
                                                roles_covered = false;
                                                break;
                                            }
                                            if !Self::rbox_role_subsumes_all_super_roles(
                                                inverse_role,
                                                inv_creation_role,
                                                calc_alg_context,
                                            ) {
                                                strict_ext_roles.push(inv_creation_role);
                                            }
                                        }
                                        if roles_covered {
                                            ancestor_insufficient = false;
                                            for inv_creation_role in strict_ext_roles {
                                                self.record_predecessor_merged_extension_on_node(
                                                    source_indi,
                                                    inverse_role,
                                                    inv_creation_role,
                                                    *indi_proc_sat_node,
                                                    anc_succ_count,
                                                    calc_alg_context,
                                                );
                                            }
                                            if source_indi != functionally_restricted_successor_node
                                            {
                                                let entry = self
                                                    .predecessor_merged_extension_dependents
                                                    .entry(functionally_restricted_successor_node)
                                                    .or_default();
                                                if entry.last() != Some(&source_indi) {
                                                    entry.push(source_indi);
                                                }
                                                if label_subset_verified_now {
                                                    self.record_predecessor_merged_extension_dep_verified(
                                                        functionally_restricted_successor_node,
                                                        source_indi,
                                                        calc_alg_context,
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if ancestor_insufficient {
                    self.update_direct_adding_individual_status_flags(
                        source_indi,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                    ancestors_restricted = true;
                }
                back_prop_link_it = next_link;
            }
        }
        let crit_pred_rol_card_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_critical_predecessor_role_cardinality_hash(*indi_proc_sat_node, true);
        calc_alg_context
            .process_context_mut()
            .critical_predecessor_role_cardinality_hash_add_cardinality(
                crit_pred_rol_card_hash,
                role,
                concept,
                !concept_negation,
            );
        ancestors_restricted
    }

    // =======================================================================
    // ATMOST relevant-successor collection (cpp 3779–3961).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::collectATMOSTConceptRelevantSuccessors`.
    /// cpp 3779–3961.
    ///
    /// Scans the role's successor-node data map for successors relevant to the ATMOST
    /// concept: a successor is relevant unless its label provably satisfies the
    /// qualification negatively (then it cannot count) — accounting for trivial vs
    /// choose-triggered qualification, VALUE-nominal connections (resolved through the
    /// det-cached completion graph), and qualification-representative successor
    /// individuals. Builds the `mergingSuccDataLinker` chain of countable successors,
    /// returns the summed found cardinality, sets `minCardinality` to the max single
    /// successor cardinality, records the last successor node / creation-role linker,
    /// and clashes the node when a single successor already exceeds the allowance.
    pub fn collect_atmost_concept_relevant_successors(
        &mut self,
        // `CConceptSaturationDescriptor* conDes`
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        // `CLinkedRoleSaturationSuccessorData* succData`
        succ_data: LinkedRoleSaturationSuccessorDataId,
        // `CIndividualSaturationSuccessorLinkDataLinker*& mergingSuccDataLinker`
        merging_succ_data_linker: &mut IndividualSaturationSuccessorLinkDataLinkerId,
        last_successor_node: &mut SatNodeId,
        // `CXNegLinker<CRole*>*& lastSuccessorCreationRoleLinker`
        last_successor_creation_role_linker: &mut Vec<NegLink<RoleId>>,
        min_cardinality: &mut Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let (concept, concept_negation) = {
            let con_des_ref = calc_alg_context.process_context().con_sat_desc(con_des);
            (con_des_ref.get_concept(), con_des_ref.get_negation())
        };
        let (role, allowed_cardinality, operands) = {
            let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
            (
                concept_ref.get_role(),
                concept_ref.get_parameter() - Cint64::from(concept_negation),
                concept_ref.get_operand_list().to_vec(),
            )
        };

        let mut found_cardinality: Cint64 = 0;
        *min_cardinality = 0;

        let mut trivial_qualification = true;
        for op_linker in operands.iter() {
            let op_code = calc_alg_context
                .ontology_arenas()
                .concept(op_linker.target)
                .get_operator_code();
            if op_linker.negated || (op_code != CCATOM && op_code != CCSUB) {
                trivial_qualification = false;
                break;
            }
        }

        // Deferred[api]: CConceptProcessData::getConceptRoleBranchTrigger.
        // The current substrate has no CConceptRoleBranchingTrigger chain yet. The
        // C++ fallback when there is no choose-trigger linker is preserved below:
        // a missing non-trivial operand makes `operantsContained = false`.
        let choose_trigger_linker_available = false;

        let mut succ_role_data_ids: Vec<_> = calc_alg_context
            .process_context()
            .linked_role_sat_succ_data(succ_data)
            .get_successor_node_data_map()
            .iter()
            .map(|(indi_id, data)| (*indi_id, *data))
            .collect();
        if !super::algorithm::preserve_native_successor_iteration() {
            succ_role_data_ids.sort_by_key(|(indi_id, _)| {
                super::algorithm::successor_iteration_key(0x0802, *indi_id as u64)
            });
        }

        for (_, succ_role_data_id) in succ_role_data_ids {
            let (
                active_count,
                succ_cardinality,
                value_nominal_connection,
                succ_node,
                creation_role_linker,
            ) = {
                let succ_role_data = calc_alg_context
                    .process_context()
                    .sat_succ_data(succ_role_data_id);
                (
                    succ_role_data.get_active_count(),
                    succ_role_data.get_successor_count(),
                    succ_role_data.value_nominal_connection,
                    succ_role_data.get_successor_individual_node(),
                    calc_alg_context.process_context().creation_roles(succ_role_data.creation_role_linker),
                )
            };
            if active_count < 1 {
                continue;
            }

            let mut operants_contained_negative = true;
            let mut operants_contained_positive = true;
            let mut operants_contained = true;
            let mut qualification_representitive_successor_indi = false;

            if value_nominal_connection {
                // Deferred[api]: VALUE-nominal branch needs getCorrectedNode over
                // mDetCachedCGIndiVector and the completion-layer
                // CReapplyConceptLabelSet::containsConcept. Until that sibling
                // substrate exists, preserve the same no-label-set flag transition
                // used by the C++ body below the failed/absent reapply-label path.
                if trivial_qualification {
                    operants_contained_positive = false;
                } else if !choose_trigger_linker_available {
                    operants_contained = false;
                }
            } else {
                // A qualification-representative successor can only be silently
                // absorbed into other `role`-successors (or realized by fresh
                // copies up to `allowed_cardinality`) when the qualification has
                // at most one operand, the successor carries no active creation
                // role distinct from `role`, and it carries no nominal, data
                // value, ABox identity, value singleton, or structural
                // predecessor-merge extension link.
                let rep_eligible = operands.len() <= 1
                    && !creation_role_linker
                        .iter()
                        .any(|link| !link.negated && link.target != role)
                    && {
                        let sn = calc_alg_context.process_context().sat_node(succ_node);
                        !sn.has_nominal_integrated()
                            && !sn.has_data_value_applied()
                            && !sn.is_abox_individual_representation_node()
                    }
                    && !self.has_predecessor_merged_extension_link(succ_node, calc_alg_context)
                    && !self
                        .has_predecessor_merged_extension_link(*indi_proc_sat_node, calc_alg_context)
                    && (self.value_singletons.is_empty()
                        || !self.singleton_carriers.contains(&succ_node));
                let succ_con_set = calc_alg_context
                    .process_context_mut()
                    .sat_node_reapply_concept_saturation_label_set(succ_node, false);
                let concept_sat_item = {
                    let item = calc_alg_context
                        .process_context()
                        .sat_node(succ_node)
                        .get_saturation_concept_reference_linking();
                    if item.is_some()
                        && item.index()
                            < calc_alg_context
                                .process_context()
                                .extended_con_ref_linking_data_count()
                    {
                        item
                    } else {
                        Id::NONE
                    }
                };
                if succ_con_set.is_some() {
                    if !operands.is_empty() {
                        for op_linker in operands.iter() {
                            if rep_eligible && concept_sat_item.is_some() {
                                let concept_sat_item_ref = calc_alg_context
                                    .process_context()
                                    .extended_con_ref_linking_data(concept_sat_item);
                                let indi_concept = concept_sat_item_ref.get_saturation_concept();
                                let indi_con_negation =
                                    concept_sat_item_ref.get_saturation_negation();
                                let indi_role = concept_sat_item_ref.get_saturation_role_ranges();
                                if op_linker.target == indi_concept
                                    && op_linker.negated == indi_con_negation
                                    && (indi_role.is_none() || indi_role == role)
                                {
                                    qualification_representitive_successor_indi = true;
                                    operants_contained_negative = false;
                                }
                            }
                            if !qualification_representitive_successor_indi {
                                if let Some(contained_negation) =
                                    Self::sat_label_set_contains_concept_get_negation(
                                        succ_con_set,
                                        op_linker.target,
                                        calc_alg_context,
                                    )
                                {
                                    if contained_negation == op_linker.negated {
                                        operants_contained_negative = false;
                                    } else {
                                        operants_contained_positive = false;
                                    }
                                } else if trivial_qualification {
                                    operants_contained_positive = false;
                                } else if !choose_trigger_linker_available {
                                    operants_contained = false;
                                }
                            }
                        }
                    } else {
                        if rep_eligible && concept_sat_item.is_some() {
                            let concept_sat_item_ref = calc_alg_context
                                .process_context()
                                .extended_con_ref_linking_data(concept_sat_item);
                            let indi_concept = concept_sat_item_ref.get_saturation_concept();
                            let indi_con_negation = concept_sat_item_ref.get_saturation_negation();
                            let indi_role = concept_sat_item_ref.get_saturation_role_ranges();
                            let top_concept = calc_alg_context
                                .processing_data_box()
                                .ontology_top_concept();
                            if top_concept == indi_concept
                                && !indi_con_negation
                                && (indi_role.is_none() || indi_role == role)
                            {
                                qualification_representitive_successor_indi = true;
                            }
                        }
                        operants_contained_negative = false;
                    }
                } else if trivial_qualification {
                    operants_contained_positive = false;
                } else if !choose_trigger_linker_available {
                    operants_contained = false;
                }
            }
            let _ = operants_contained_negative;

            if operants_contained_positive || !operants_contained {
                *min_cardinality = (*min_cardinality).max(succ_cardinality);
                let nominal_individual = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node)
                    .get_nominal_individual();
                // A single bucket entry under `role` has `succ_cardinality` equal
                // to the max per-creation-role count across active creation roles
                // `r ⊑* role`. Each such count comes from a single `≥k r.C` (or
                // `¬≤(k-1) r.C`) axiom and therefore witnesses `k` pairwise-distinct
                // `role`-successors satisfying `succ_node`'s label. When every
                // qualification operand holds positively on `succ_node` (and neither
                // node is a nominal), `succ_cardinality > allowed_cardinality` is a
                // sound contradiction; sibling sub-roles and super-roles do not
                // bleed counts into this bucket.
                if !value_nominal_connection
                    && operants_contained
                    && operants_contained_positive
                    && nominal_individual.is_none()
                    && succ_cardinality > allowed_cardinality
                {
                    if super::sat_clash_trace_enabled() {
                        let indi = calc_alg_context
                            .process_context()
                            .sat_node(*indi_proc_sat_node)
                            .get_individual_id();
                        eprintln!(
                            "SAT-CLASH s08-atmost node={:?} indi={} succ_card={} allowed={}",
                            indi_proc_sat_node, indi, succ_cardinality, allowed_cardinality
                        );
                    }
                    self.update_direct_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCLASHED,
                        calc_alg_context,
                    );
                }

                if !qualification_representitive_successor_indi {
                    if value_nominal_connection {
                        *last_successor_node = SatNodeId::NONE;
                        last_successor_creation_role_linker.clear();
                    } else {
                        *last_successor_node = succ_node;
                        *last_successor_creation_role_linker = creation_role_linker.to_vec();
                    }
                    found_cardinality += succ_cardinality;
                    let new_linker = self
                        .create_individual_saturation_successor_link_data_linker(calc_alg_context);
                    calc_alg_context
                        .process_context_mut()
                        .indi_sat_succ_link_data_linker_mut(new_linker)
                        .init_successor_link_data_linker(succ_role_data_id)
                        .set_next(*merging_succ_data_linker);
                    *merging_succ_data_linker = new_linker;
                } else if !value_nominal_connection && last_successor_node.is_none() {
                    *last_successor_node = succ_node;
                    *last_successor_creation_role_linker = creation_role_linker.to_vec();
                }
            }
        }
        // W4-DEFER[api]: faithful C++ body —
        //   concept = conDes->getConcept(); conceptNegation = conDes->isNegated();
        //   role = concept->getRole(); allowedCardinality = concept->getParameter() - 1*conceptNegation;
        //   foundCardinality = 0; minCardinality = 0;
        //   // detect trivial (atomic/sub, non-negated) qualification; else pull the choose-trigger linker:
        //   trivialQualification = true;
        //   for (opLinkerIt in concept->getOperandList()) if (opNeg || (opCode != CCATOM && opCode != CCSUB)) trivialQualification = false;
        //   if (!trivialQualification) { conProData = (CConceptProcessData*)concept->getConceptData(); if (conProData) chooseTriggerLinker = conProData->getConceptRoleBranchTrigger(); }
        //   for ((id, succRoleData) in succData->mSuccNodeDataMap) if (succRoleData->mActiveCount >= 1) {
        //       succCardinality = succRoleData->mSuccCount;
        //       operantsContainedNegative = operantsContainedPositive = operantsContained = true;
        //       qualificationRepresentitiveSuccessorIndi = false;
        //       if (succRoleData->mVALUENominalConnection) {
        //           lastSuccessorNode = nullptr; lastSuccessorCreationRoleLinker = nullptr;
        //           indiProcNode = getCorrectedNode(succRoleData->mVALUENominalID, mDetCachedCGIndiVector, mCalcAlgContext);   // sibling
        //           if (indiProcNode) {
        //               reapplyConSet = indiProcNode->getReapplyConceptLabelSet(false);
        //               if (reapplyConSet) {
        //                   if (concept->getOperandList())
        //                       for (opLinkerIt in concept->getOperandList()) {
        //                           opConcept = opLinkerIt->getData(); opConceptNegation = opLinkerIt->isNegated(); containedNegation = false;
        //                           if (reapplyConSet->containsConcept(opConcept, &containedNegation)) { if (containedNegation == opConceptNegation) operantsContainedNegative = false; else operantsContainedPositive = false; }
        //                           else if (trivialQualification) operantsContainedPositive = false;
        //                           else { isChooseTriggered = false; for (chooseTriggerIt in chooseTriggerLinker) { if (conceptTrigger && contains+sameNeg) isChooseTriggered = true; else if (!conceptTrigger) isChooseTriggered = true; } if (!chooseTriggerLinker || isChooseTriggered) operantsContained = false; }
        //                       }
        //                   else operantsContainedNegative = false;
        //               } else if (trivialQualification) operantsContainedPositive = false; else operantsContained = false;
        //           }
        //       } else {
        //           succNode = succRoleData->mSuccIndiNode; lastSuccessorNode = succNode; lastSuccessorCreationRoleLinker = succRoleData->mCreationRoleLinker;
        //           succConSet = succNode->getReapplyConceptSaturationLabelSet(false);
        //           conceptSatItem = (CSaturationConceptDataItem*)succNode->getSaturationConceptReferenceLinking();
        //           if (succConSet) {
        //               if (concept->getOperandList())
        //                   for (opLinkerIt in concept->getOperandList()) {
        //                       opConcept = opLinkerIt->getData(); opConceptNegation = opLinkerIt->isNegated(); containedNegation = false;
        //                       if (conceptSatItem) { indiConcept = conceptSatItem->getSaturationConcept(); indiConNegation = conceptSatItem->getSaturationNegation(); indiRole = conceptSatItem->getSaturationRoleRanges();
        //                           if (opConcept == indiConcept && opConceptNegation == indiConNegation && (indiRole == null || indiRole == role)) { qualificationRepresentitiveSuccessorIndi = true; operantsContainedNegative = false; } }
        //                       if (!qualificationRepresentitiveSuccessorIndi) {
        //                           if (succConSet->containsConcept(opConcept, &containedNegation)) { if (containedNegation == opConceptNegation) operantsContainedNegative = false; else operantsContainedPositive = false; }
        //                           else if (trivialQualification) operantsContainedPositive = false;
        //                           else { isChooseTriggered = false; for (chooseTriggerIt in chooseTriggerLinker) {...as above over succConSet...} if (!chooseTriggerLinker || isChooseTriggered) operantsContained = false; }
        //                       }
        //                   }
        //               else {
        //                   if (conceptSatItem) { indiConcept = ...; topConcept = calcAlgContext->getUsedProcessingDataBox()->getOntologyTopConcept();
        //                       if (topConcept == indiConcept && !indiConNegation && (indiRole == null || indiRole == role)) qualificationRepresentitiveSuccessorIndi = true; }
        //                   operantsContainedNegative = false;
        //               }
        //           } else if (trivialQualification) operantsContainedPositive = false; else operantsContained = false;
        //       }
        //       if (operantsContainedPositive || !operantsContained) {
        //           minCardinality = qMax(minCardinality, succCardinality);
        //           if (operantsContained && operantsContainedPositive && !indiProcSatNode->getNominalIndividual() && succCardinality > allowedCardinality)
        //               updateDirectAddingIndividualStatusFlags(indiProcSatNode, INDSATFLAGCLASHED, ctx);
        //           if (!qualificationRepresentitiveSuccessorIndi) {
        //               foundCardinality += succCardinality;
        //               newMergingSuccDataLinker = createIndividualSaturationSuccessorLinkDataLinker(ctx);   // pool sibling
        //               newMergingSuccDataLinker->initSuccessorLinkDataLinker(succRoleData);
        //               mergingSuccDataLinker = newMergingSuccDataLinker->append(mergingSuccDataLinker);
        //           }
        //       }
        //   }
        //   return foundCardinality;
        // CLinkedRoleSaturationSuccessorData / CSaturationSuccessorData / label sets /
        // CSaturationConceptDataItem / CConceptRoleBranchingTrigger satellites + the
        // getCorrectedNode / status-flag / pool-linker siblings not yet ported.
        found_cardinality
    }

    pub(in crate::konclude_ht) fn sat_label_set_contains_concept_get_negation(
        label_set: ReapplyConceptSaturationLabelSetId,
        concept: ConceptId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<bool> {
        let con_tag = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_concept_tag();
        let mut con_sat_des = ConceptSaturationDescriptorId::NONE;
        let mut imp_reapply_con_sat_des = ImplicationReapplyConceptSaturationDescriptorId::NONE;
        let contained = calc_alg_context
            .process_context()
            .sat_label_get_concept_saturation_descriptor_by_tag(label_set, con_tag,
                &mut con_sat_des,
                &mut imp_reapply_con_sat_des,
            );
        if contained && con_sat_des.is_some() {
            Some(
                calc_alg_context
                    .process_context()
                    .con_sat_desc(con_sat_des)
                    .get_negation(),
            )
        } else {
            None
        }
    }

    // =======================================================================
    // ATMOST merging driver loop (cpp 3969–4027).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::tryATMOSTConceptSuccessorMerging`.
    /// cpp 3969–4027.
    ///
    /// Drains the databox's ATMOST-merging process-linker worklist. For each queued
    /// node not already insufficient/clashed, walks its ATMOST merging-concept linker
    /// and runs `tryIndividiualATMOSTConceptSuccessorMerging`; on a result that does
    /// not require node expansion, applies the insufficiency outcome (INSUFFICIENT
    /// flag + occurrence flag, or critical-concept propagation), marks nominal /
    /// general ATMOST-restricted ancestors, and flags cardinality-problematic when an
    /// ancestor may be critical. Returns whether a node-expansion saturation step is
    /// required (which suspends draining).
    pub fn try_atmost_concept_successor_merging(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut node_saturation = false;
        while !node_saturation
            && calc_alg_context
                .processing_data_box()
                .has_saturation_atmost_merging_process_linker()
        {
            let merging_process_linker = calc_alg_context
                .processing_data_box()
                .saturation_atmost_merging_process_linker();
            let mut indi_proc_sat_node = calc_alg_context
                .process_context()
                .indi_sat_process_node_linker(merging_process_linker)
                .get_processing_individual();

            let indirect_flags = calc_alg_context
                .process_context()
                .sat_node(indi_proc_sat_node)
                .indirect_status_flags;
            if !indirect_flags.has_insufficient_flag() && !indirect_flags.has_clashed_flag() {
                let atmost_succ_merging_data = calc_alg_context
                    .process_context_mut()
                    .sat_node_ext_atmost_successor_merging_data(indi_proc_sat_node, false);
                if atmost_succ_merging_data.is_some() {
                    let mut con_proc_linker = calc_alg_context
                        .process_context()
                        .sat_atmost_successor_merging_data(atmost_succ_merging_data)
                        .get_merging_concept_linker();
                    while !node_saturation && con_proc_linker.is_some() {
                        let con_des = calc_alg_context
                            .process_context()
                            .con_sat_proc_linker(con_proc_linker)
                            .get_concept_saturation_descriptor();

                        calc_alg_context
                            .process_context_mut()
                            .sat_atmost_successor_merging_data_atmost_concept_merging_data(
                                atmost_succ_merging_data,
                                con_des,
                            );

                        let mut node_insufficient = false;
                        let mut ancestor_possibly_insufficient = false;
                        let mut functionally_restricted_successor_node = SatNodeId::NONE;
                        let mut functionally_restricted_successor_creation_role_linker: Vec<
                            NegLink<RoleId>,
                        > = Vec::new();

                        node_saturation = self.try_individiual_atmost_concept_successor_merging(
                            con_des,
                            INVALID,
                            &mut node_insufficient,
                            &mut ancestor_possibly_insufficient,
                            &mut functionally_restricted_successor_node,
                            &mut functionally_restricted_successor_creation_role_linker,
                            &mut indi_proc_sat_node,
                            calc_alg_context,
                        );

                        if !node_saturation {
                            if node_insufficient {
                                self.insufficient_atmost_count += 1;
                                self.update_direct_adding_individual_status_flags(
                                    indi_proc_sat_node,
                                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                                    calc_alg_context,
                                );
                                self.set_insufficient_node_occured(calc_alg_context);
                            } else {
                                self.add_critical_concept_for_dependent_nodes(
                                    con_des,
                                    CCT_ATMOST,
                                    &mut indi_proc_sat_node,
                                    false,
                                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                                    calc_alg_context,
                                );
                            }
                            if calc_alg_context
                                .process_context()
                                .sat_node(indi_proc_sat_node)
                                .has_nominal_integrated()
                            {
                                self.mark_nominal_atmost_restricted_ancestors_as_insufficient(
                                    con_des,
                                    &mut indi_proc_sat_node,
                                    calc_alg_context,
                                );
                            }
                            if ancestor_possibly_insufficient {
                                self.mark_atmost_restricted_ancestors_as_insufficient(
                                    con_des,
                                    functionally_restricted_successor_node,
                                    &functionally_restricted_successor_creation_role_linker,
                                    &mut indi_proc_sat_node,
                                    calc_alg_context,
                                );
                                self.update_direct_adding_individual_status_flags(
                                    indi_proc_sat_node,
                                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYPROPLEMATIC,
                                    calc_alg_context,
                                );
                            }
                        }

                        if !node_saturation {
                            con_proc_linker = calc_alg_context
                                .process_context_mut()
                                .sat_atmost_successor_merging_data_take_next_merging_concept_linker(
                                    atmost_succ_merging_data,
                                );
                        }
                    }
                }
            }

            if !node_saturation {
                let ctx_base = &mut calc_alg_context.base;
                let merging_process_linker = ctx_base
                    .used_processing_data_box
                    .take_saturation_atmost_merging_process_linker(
                        &mut ctx_base.used_process_context,
                    );
                ctx_base
                    .used_process_context
                    .indi_sat_process_node_linker_mut(merging_process_linker)
                    .set_processing_queued(false);
            }
        }
        node_saturation
    }

    // =======================================================================
    // Merged-successor reconnection (cpp 4034–4131).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::reconnectMergedLinkedSuccessors`.
    /// cpp 4034–4131.
    ///
    /// After two successor links merge into `resolvedIndiProcSatNode`, rewires the
    /// linked-successor hash: for each non-coincident source link, deactivates its
    /// creation-super-role successors and adds the resolved successor (cardinality
    /// `newSuccCard`), then propagates the merge-distinctness relation onto the
    /// resolved data. When the resolved node already equals one source, increases that
    /// link's count by `incrSuccCard` and folds distinctness; otherwise returns a new
    /// merging link-data linker for the resolved successor (with its remaining
    /// mergeable cardinality recorded).
    pub fn reconnect_merged_linked_successors(
        &mut self,
        // `CSaturationSuccessorData* succLinkData`
        succ_link_data: Cint64,
        // `CSaturationSuccessorData* mergedSuccLinkData`
        merged_succ_link_data: Cint64,
        new_succ_card: Cint64,
        incr_succ_card: Cint64,
        // `CLinkedRoleSaturationSuccessorHash* linkedSuccHash`
        linked_succ_hash: Cint64,
        // `CLinkedRoleSaturationSuccessorData* succData`
        succ_data: Cint64,
        // `CPROCESSHASH<CSaturationSuccessorData*,CSaturationSuccessorData*>* mergeDistintHash`
        merge_distint_hash: Cint64,
        // `CPROCESSSET< QPair<CSaturationSuccessorData*,CSaturationSuccessorData*> >* mergeDistintSet`
        merge_distint_set: Cint64,
        // `CPROCESSHASH<CSaturationSuccessorData*,cint64>* remainMergeableCardHash`
        remain_mergeable_card_hash: Cint64,
        indi_proc_sat_node: &mut SatNodeId,
        // `CIndividualSaturationProcessNode* resolvedIndiProcSatNode`
        resolved_indi_proc_sat_node: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let merging_succ_data_linker: Cint64 = INVALID;
        // W4-DEFER[api]: faithful C++ body —
        //   resolvedSuccLinkData = nullptr;
        //   if (resolvedIndiProcSatNode != succLinkData->mSuccIndiNode) {
        //       for (creationRoleIt in succLinkData->mCreationRoleLinker) if (!negated) {
        //           creationRole = creationRoleIt->getData();
        //           for (superRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated)
        //               linkedSuccHash->deactivateLinkedSuccessor(superRoleIt->getData(), succLinkData->mSuccIndiNode, creationRole);
        //           if (!linkedSuccHash->hasActiveLinkedSuccessor(creationRole, resolvedIndiProcSatNode, creationRole, newSuccCard))
        //               for (superRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated)
        //                   linkedSuccHash->addExtensionSuccessor(superRoleIt->getData(), resolvedIndiProcSatNode, creationRole, newSuccCard);
        //       }
        //       resolvedSuccLinkData = succData->getSuccessorNodeDataMap()->value(resolvedIndiProcSatNode->getIndividualID());
        //       for (mDIt = mergeDistintHash->constFind(succLinkData); mDIt.key() == succLinkData; ++mDIt) {
        //           distSuccData = mDIt.value();
        //           mergeDistintHash->insertMulti(distSuccData, resolvedSuccLinkData); mergeDistintHash->insertMulti(resolvedSuccLinkData, distSuccData);
        //           mergeDistintSet->insert(QPair(qMin(resolvedSuccLinkData,distSuccData), qMax(resolvedSuccLinkData,distSuccData)));
        //       }
        //   }
        //   if (resolvedIndiProcSatNode != mergedSuccLinkData->mSuccIndiNode) { ...identical block for mergedSuccLinkData... }
        //   if (resolvedIndiProcSatNode == succLinkData->mSuccIndiNode || resolvedIndiProcSatNode == mergedSuccLinkData->mSuccIndiNode) {
        //       sameSuccLinkData = succLinkData; otherSuccLinkData = mergedSuccLinkData;
        //       if (resolvedIndiProcSatNode != mergedSuccLinkData->mSuccIndiNode) { sameSuccLinkData = mergedSuccLinkData; otherSuccLinkData = succLinkData; }
        //       if (incrSuccCard > 0)
        //           for (creationRoleIt in sameSuccLinkData->mCreationRoleLinker) if (!negated)
        //               for (superRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated)
        //                   linkedSuccHash->increaseLinkedSuccessorCount(superRoleIt->getData(), sameSuccLinkData->mSuccIndiNode, creationRole, incrSuccCard);
        //       for (mDIt = mergeDistintHash->constFind(otherSuccLinkData); mDIt.key() == otherSuccLinkData; ++mDIt) {
        //           distSuccData = mDIt.value();
        //           mergeDistintHash->insertMulti(distSuccData, sameSuccLinkData); mergeDistintHash->insertMulti(sameSuccLinkData, distSuccData);
        //           mergeDistintSet->insert(QPair(qMin(sameSuccLinkData,distSuccData), qMax(sameSuccLinkData,distSuccData)));
        //       }
        //       remainMergeableCardHash->insert(sameSuccLinkData, newSuccCard);
        //   } else {
        //       newMergingSuccDataLinker = createIndividualSaturationSuccessorLinkDataLinker(ctx);   // pool sibling
        //       newMergingSuccDataLinker->initSuccessorLinkDataLinker(resolvedSuccLinkData);
        //       mergingSuccDataLinker = newMergingSuccDataLinker->append(mergingSuccDataLinker);
        //       remainMergeableCardHash->insert(resolvedSuccLinkData, newSuccCard);
        //   }
        //   return mergingSuccDataLinker;
        // CLinkedRoleSaturationSuccessorHash / CSaturationSuccessorData / the merge
        // distinct hash+set / remaining-mergeable hash satellites + the pool sibling
        // not yet ported.
        let _ = (
            succ_link_data,
            merged_succ_link_data,
            new_succ_card,
            incr_succ_card,
            linked_succ_hash,
            succ_data,
            merge_distint_hash,
            merge_distint_set,
            remain_mergeable_card_hash,
            indi_proc_sat_node,
            resolved_indi_proc_sat_node,
        );
        merging_succ_data_linker
    }

    // =======================================================================
    // Merged-successor problematic test (cpp 4136–4247).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::testMergedSuccessorLinkingProblematic`.
    /// cpp 4136–4247.
    ///
    /// Decides whether merging two successor links into `resolvedIndiProcSatNode`
    /// would be unsound: true if any backward-propagation reapply operand of a
    /// creation-super-role is absent from `indiProcSatNode`'s label, or if a concept
    /// newly contributed by the resolved (merged) node's label re-triggers a
    /// predecessor ATMOST/¬ATLEAST whose qualified successor count would then exceed
    /// its allowance. Returns whether merging is problematic.
    pub fn test_merged_successor_linking_problematic(
        &mut self,
        // `CConceptSaturationDescriptor* conDes`
        con_des: Cint64,
        // `CSaturationSuccessorData* succLinkData`
        succ_link_data: Cint64,
        // `CSaturationSuccessorData* mergedSuccLinkData`
        merged_succ_link_data: Cint64,
        // `CIndividualSaturationProcessNode* resolvedIndiProcSatNode`
        resolved_indi_proc_sat_node: SatNodeId,
        // `CLinkedRoleSaturationSuccessorData* succData`
        succ_data: Cint64,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W4-DEFER[api]: faithful C++ body —
        //   resolvedSuccLinkData = succData->getSuccessorNodeDataMap()->value(resolvedIndiProcSatNode->getIndividualID());
        //   propTestBackwardPropHash = resolvedIndiProcSatNode->getRoleBackwardPropagationHash(false);
        //   if (propTestBackwardPropHash) {
        //       indiConSet = indiProcSatNode->getReapplyConceptSaturationLabelSet(false);
        //       backwardPropDataHash = propTestBackwardPropHash->getRoleBackwardPropagationDataHash();
        //       // for both succLinkData and mergedSuccLinkData creation-role linkers:
        //       for (creationRoleIt in <link>->mCreationRoleLinker) if (!negated)
        //           for (superRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated) {
        //               backwardPropData = backwardPropDataHash->valuePointer(superRole);
        //               if (backwardPropData && backwardPropData->mReapplyLinker)
        //                   for (backPropIt in backwardPropData->mReapplyLinker) {
        //                       backConDes = backPropIt->getReapplyConceptSaturationDescriptor(); concept = backConDes->getConcept(); negation = backConDes->isNegated();
        //                       for (opLinkerIt in concept->getOperandList()) { opConcept = opLinkerIt->getData(); opNegation = opLinkerIt->isNegated() ^ negation;
        //                           if (!indiConSet->containsConcept(opConcept, opNegation)) return true; }
        //                   }
        //           }
        //   }
        //   // newly-contributed concepts of the resolved label (up to either source's label head):
        //   lastConDesIt1 = succLinkData->mSuccIndiNode->getReapplyConceptSaturationLabelSet(false)->getConceptSaturationDescriptionLinker();
        //   lastConDesIt2 = mergedSuccLinkData->mSuccIndiNode->getReapplyConceptSaturationLabelSet(false)->getConceptSaturationDescriptionLinker();
        //   for (conDesIt = resolvedIndiProcSatNode->...->getConceptSaturationDescriptionLinker(); conDesIt && conDesIt != lastConDesIt1 && conDesIt != lastConDesIt2; conDesIt = conDesIt->getNextConceptDesciptor()) {
        //       concept = conDesIt->getConcept();
        //       for (predConDesIt in indiProcSatNode->...->getConceptSaturationDescriptionLinker()) {
        //           predConcept = predConDesIt->getConcept(); predConNegation = predConDesIt->isNegated(); predConOpCode = predConcept->getOperatorCode();
        //           if (predConNegation && predConOpCode == CCATLEAST || !predConNegation && predConOpCode == CCATMOST) {
        //               predOpCon = nullptr; if (predConcept->getOperandList()) predOpCon = predConcept = predConcept->getOperandList()->getData();
        //               if (!predOpCon || predOpCon == concept)
        //                   for (creationRoleLinkerIt in <both succLinkData & mergedSuccLinkData>->mCreationRoleLinker) if (!negated)
        //                       for (creationSuperRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated)
        //                           if (creationSuperRole == predConcept->getRole()) {
        //                               allowedCardinality = predConcept->getParameter() - 1*predConNegation;
        //                               if (getIndividualNodeQualifiedSuccessorCount(indiProcSatNode, creationSuperRole, predConcept->getOperandList(), ctx) > allowedCardinality) return true;
        //                           }
        //           }
        //       }
        //   }
        //   return false;
        // CRoleBackwardSaturationPropagationHash / CSaturationSuccessorData / label
        // sets satellites + the getIndividualNodeQualifiedSuccessorCount sibling
        // (LIVE-deferred below) not yet ported.
        let _ = (
            con_des,
            succ_link_data,
            merged_succ_link_data,
            resolved_indi_proc_sat_node,
            succ_data,
            indi_proc_sat_node,
        );
        false
    }

    // =======================================================================
    // Per-individual ATMOST successor merging (cpp 4250–4453).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::tryIndividiualATMOSTConceptSuccessorMerging`.
    /// cpp 4250–4453. (C++ method-name typo `Individiual` preserved per PORT.md.)
    ///
    /// The cardinality core for one ATMOST descriptor on `indiProcSatNode`. With
    /// allowed cardinality < 0 the node is immediately insufficient. Otherwise it
    /// collects the role's relevant successors (once, cached on `mergingSuccData`),
    /// then tries to fold them: a simple subset-merge pass (when configured) and a
    /// detailed extended-merge pass that resolves merged successor nodes via
    /// node-extension and reconnects them, each reducing `mergeableCardinality`. A
    /// final greedy pairwise loop merges remaining mergeable successors that are not
    /// problematic, possibly signalling a node-expansion-required saturation step. If
    /// the residual count equals the allowance (or min cardinality already meets it),
    /// flags the ancestor possibly-critical (and, for allowance 1, records the
    /// functionally-restricted successor); if it exceeds the allowance, marks the node
    /// insufficient. Returns whether node expansion is required.
    #[allow(clippy::too_many_arguments)]
    pub fn try_individiual_atmost_concept_successor_merging(
        &mut self,
        // `CConceptSaturationDescriptor* conDes`
        con_des: ConceptSaturationDescriptorId,
        // `CSaturationATMOSTSuccessorMergingHashData* mergingSuccData`
        merging_succ_data: Cint64,
        node_insufficient: &mut bool,
        ancestor_possibly_critical_flag: &mut bool,
        functionally_restricted_successor_node: &mut SatNodeId,
        // `CXNegLinker<CRole*>*& functionallyRestrictedSuccessorCreationRoleLinker`
        functionally_restricted_successor_creation_role_linker: &mut Vec<NegLink<RoleId>>,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W4-DEFER[api]: faithful C++ body —
        //   concept = conDes->getConcept(); conceptNegation = conDes->isNegated(); role = concept->getRole();
        //   allowedCardinality = concept->getParameter() - 1*conceptNegation;
        //   if (allowedCardinality < 0) { nodeInsufficient = true; return false; }
        //   if (!indiProcSatNode->hasSubstituteIndividualNode()) {
        //       atmostSuccMergingData = indiProcSatNode->getATMOSTSuccessorMergingData();
        //       linkedSuccHash = atmostSuccMergingData->getMergedLinkedRoleSaturationSuccessorHash();
        //       collectLinkedSuccessorNodes(indiProcSatNode, ctx, linkedSuccHash);   // sibling
        //       if (linkedSuccHash) {
        //           foundCardinality = mergingSuccData->mFoundCardinality; mergeableCardinality = mergingSuccData->mMergeableCardinality; minCardinality = mergingSuccData->mMinCardinality;  // refs
        //           succHash = linkedSuccHash->getLinkedRoleSuccessorHash(); succData = succHash->value(role);
        //           if (succData && succData->mSuccCount >= allowedCardinality) {
        //               mergingSuccDataLinker = mergingSuccData->mSuccessorLinkMergingLinker;   // ref
        //               lastSuccessorNode = mergingSuccData->mLastSuccessorNode; lastSuccessorCreationRoleLinker = mergingSuccData->mLastSuccessorCreationRoleLinker;  // refs
        //               remainMergeableCardHash = atmostSuccMergingData->getRemainingMergeableCardinalityHash();
        //               mergeDistintHash = atmostSuccMergingData->getMergingDistintHash(); mergeDistintSet = atmostSuccMergingData->getMergingDistintSet();
        //               if (!mergingSuccData->mInitialized) {
        //                   mergingSuccData->mInitialized = true;
        //                   foundCardinality = collectATMOSTConceptRelevantSuccessors(conDes, indiProcSatNode, succData, mergingSuccDataLinker, lastSuccessorNode, lastSuccessorCreationRoleLinker, minCardinality, ctx);
        //                   if (foundCardinality >= allowedCardinality && foundCardinality > 1 && mergingSuccDataLinker) {
        //                       if (mConfSimpleMergingTestForATMOSTCriticalTesting)
        //                           for (it = mergingSuccDataLinker; it && foundCardinality-mergeableCardinality >= allowedCardinality; it = it->getNext()) {
        //                               succLinkData = it->getData();
        //                               if (succLinkData->mSuccCount >= 1) {
        //                                   maxRequiredMergingCardinality = foundCardinality-mergeableCardinality-(allowedCardinality-1);
        //                                   mergingCardinality = getSuccessorLinkSimplyMergeableCardinalityCount(indiProcSatNode, succLinkData, mergingSuccDataLinker, remainMergeableCardHash, role, maxRequiredMergingCardinality, mergeDistintHash, mergeDistintSet, ctx);
        //                                   remainingCardinality = succLinkData->mSuccCount-mergingCardinality;
        //                                   remainMergeableCardHash->insert(succLinkData, remainingCardinality);
        //                                   if (remainingCardinality <= 0)
        //                                       for (creationRoleIt in succLinkData->mCreationRoleLinker) if (!negated)
        //                                           for (superRoleIt in creationRole->getIndirectSuperRoleList()) if (!negated)
        //                                               linkedSuccHash->deactivateLinkedSuccessor(superRole, succLinkData->mSuccIndiNode, creationRole);
        //                                   mergeableCardinality += mergingCardinality;
        //                               }
        //                           }
        //                       if (mConfDetailedMergingTestForATMOSTCriticalTesting && foundCardinality-mergeableCardinality >= allowedCardinality && foundCardinality-mergeableCardinality <= allowedCardinality*2)
        //                           for (it = mergingSuccDataLinker; it && foundCardinality-mergeableCardinality >= allowedCardinality; it = it->getNext()) {
        //                               succLinkData = it->getData(); mergedSuccLinkData = nullptr;
        //                               if (succLinkData->mSuccCount >= 1) {
        //                                   succRemainingCardinality = remainMergeableCardHash->value(succLinkData, succLinkData->mSuccCount);
        //                                   if (succRemainingCardinality > 0) {
        //                                       maxRequiredMergingCardinality = foundCardinality-mergeableCardinality-(allowedCardinality-1);
        //                                       mergingCardinality = getSuccessorLinkExtendedMergeableCardinalityCount(indiProcSatNode, succLinkData, &mergedSuccLinkData, it->getNext(), remainMergeableCardHash, role, maxRequiredMergingCardinality, mergeDistintHash, mergeDistintSet, ctx);
        //                                       if (mergingCardinality > 0) {
        //                                           newSuccCard = qMax(succRemainingCardinality, mergingCardinality);
        //                                           copyIndiProcSatNode = succLinkData->mSuccIndiNode;
        //                                           resolveData = copyIndiProcSatNode->getSuccessorExtensionData(true)->getBaseExtensionResolveData(true);
        //                                           resolveData = getResolvedIndividualNodeExtension(resolveData, mergedSuccLinkData->mSuccIndiNode, copyIndiProcSatNode, ctx);  // sibling
        //                                           resolvedIndiProcSatNode = resolveData->getProcessingIndividualNode();
        //                                           incrSuccCard = qMax(mergingCardinality,succRemainingCardinality)-qMin(mergingCardinality,succRemainingCardinality);
        //                                           newMergingSuccDataLinker = reconnectMergedLinkedSuccessors(succLinkData, mergedSuccLinkData, newSuccCard, incrSuccCard, linkedSuccHash, succData, mergeDistintHash, mergeDistintSet, remainMergeableCardHash, indiProcSatNode, resolvedIndiProcSatNode, ctx);
        //                                           if (newMergingSuccDataLinker) mergingSuccDataLinker = newMergingSuccDataLinker->append(mergingSuccDataLinker);
        //                                           removedSuccCard = qMin(succRemainingCardinality, mergingCardinality); mergeableCardinality += removedSuccCard;
        //                                       }
        //                                   }
        //                               }
        //                           }
        //                   }
        //               }
        //               nodeExpansionRequired = false;
        //               while (mergingSuccDataLinker && foundCardinality-mergeableCardinality >= allowedCardinality && !nodeExpansionRequired) {
        //                   succLinkData = mergingSuccDataLinker->getData();
        //                   if (succLinkData->mSuccCount >= 1) {
        //                       succRemainingCardinality = remainMergeableCardHash->value(succLinkData, succLinkData->mSuccCount);
        //                       if (succRemainingCardinality > 0)
        //                           for (it = mergingSuccDataLinker->getNext(); it && foundCardinality-mergeableCardinality >= allowedCardinality && foundCardinality-mergeableCardinality > minCardinality; it = it->getNext()) {
        //                               mergeSuccLinkData = it->getData();
        //                               if (mergeSuccLinkData->mSuccCount >= 1 && !mergeDistintSet->contains(QPair(qMin(mergeSuccLinkData,succLinkData), qMax(mergeSuccLinkData,succLinkData)))) {
        //                                   mergingCardinality = remainMergeableCardHash->value(mergeSuccLinkData, mergeSuccLinkData->mSuccCount);
        //                                   if (mergingCardinality > 0) {
        //                                       newNodeExpansionCreated = false; copyIndiProcSatNode = succLinkData->mSuccIndiNode;
        //                                       resolveData = copyIndiProcSatNode->getSuccessorExtensionData(true)->getBaseExtensionResolveData(true);
        //                                       resolveData = getResolvedIndividualNodeExtension(resolveData, mergeSuccLinkData->mSuccIndiNode, copyIndiProcSatNode, &newNodeExpansionCreated, ctx);
        //                                       if (newNodeExpansionCreated) nodeExpansionRequired = true;
        //                                       else {
        //                                           resolvedIndiProcSatNode = resolveData->getProcessingIndividualNode();
        //                                           resolvedNodesFlags = resolvedIndiProcSatNode->getIndirectStatusFlags();
        //                                           if (!resolvedNodesFlags->hasClashedFlag() && !resolvedNodesFlags->hasInsufficientFlag()) {
        //                                               resolvedIndiProcSatNode = resolveData->getProcessingIndividualNode();
        //                                               if (!testMergedSuccessorLinkingProblematic(conDes, succLinkData, mergeSuccLinkData, resolvedIndiProcSatNode, succData, indiProcSatNode, ctx)) {
        //                                                   newSuccCard = qMax(mergingCardinality, succRemainingCardinality);
        //                                                   incrSuccCard = qMax(mergingCardinality,succRemainingCardinality)-qMin(mergingCardinality,succRemainingCardinality);
        //                                                   newMergingSuccDataLinker = reconnectMergedLinkedSuccessors(succLinkData, mergeSuccLinkData, newSuccCard, incrSuccCard, linkedSuccHash, succData, mergeDistintHash, mergeDistintSet, remainMergeableCardHash, indiProcSatNode, resolvedIndiProcSatNode, ctx);
        //                                                   if (newMergingSuccDataLinker) mergingSuccDataLinker = newMergingSuccDataLinker->append(mergingSuccDataLinker);
        //                                                   removedSuccCard = qMin(succRemainingCardinality, mergingCardinality); mergeableCardinality += removedSuccCard;
        //                                               }
        //                                           }
        //                                       }
        //                                   }
        //                               }
        //                           }
        //                   }
        //               }
        //               if (foundCardinality-mergeableCardinality == allowedCardinality || minCardinality >= allowedCardinality) {
        //                   ancestorPossiblyCriticalFlag = true;
        //                   if (allowedCardinality == 1) { functionallyRestrictedSuccessorNode = lastSuccessorNode; functionallyRestrictedSuccessorCreationRoleLinker = lastSuccessorCreationRoleLinker; }
        //               }
        //               if (foundCardinality-mergeableCardinality > allowedCardinality) nodeInsufficient = true;
        //               return nodeExpansionRequired;
        //           }
        //       }
        //   }
        //   return false;
        // CSaturationATMOSTSuccessorMergingData / ...HashData / CLinkedRoleSaturationSuccessorHash
        // / CSaturationSuccessorData / CSaturationIndividualNodeExtensionResolveData
        // satellites + the collect/getSimply/getExtended/reconnect/testProblematic
        // siblings (this unit) and getResolvedIndividualNodeExtension /
        // collectLinkedSuccessorNodes (other units) not yet ported.
        let _ = (
            con_des,
            merging_succ_data,
            node_insufficient,
            ancestor_possibly_critical_flag,
            functionally_restricted_successor_node,
            functionally_restricted_successor_creation_role_linker,
            indi_proc_sat_node,
        );
        false
    }

    // =======================================================================
    // Cardinality-mergeability predicates (cpp 4467–4493, 4599–4635).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualSuccessorLinkCardinalityMergeable`
    /// (the `CSaturationSuccessorData*`/`CSaturationSuccessorData*` dispatcher overload). cpp 4467–4471.
    ///
    /// Unwraps both successor data's `mSuccIndiNode` and delegates to `_for_nodes`.
    pub fn is_individual_successor_link_cardinality_mergeable(
        &mut self,
        // `CSaturationSuccessorData* subsetIndiSuccData`
        subset_indi_succ_data: SaturationSuccessorDataId,
        // `CSaturationSuccessorData* superIndiSuccData`
        super_indi_succ_data: SaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let subset_indi_succ_node = calc_alg_context
            .process_context()
            .sat_succ_data(subset_indi_succ_data)
            .get_successor_individual_node();
        let super_indi_succ_node = calc_alg_context
            .process_context()
            .sat_succ_data(super_indi_succ_data)
            .get_successor_individual_node();
        self.is_individual_successor_link_cardinality_mergeable_for_nodes(
            subset_indi_succ_node,
            subset_indi_succ_data,
            super_indi_succ_node,
            super_indi_succ_data,
            calc_alg_context,
        )
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualSuccessorLinkCardinalityMergeable`
    /// (the explicit-node worker overload). cpp 4473–4493. [overload] `_for_nodes` suffix.
    ///
    /// True when two role successors can be cardinality-merged: neither is a
    /// VALUE-nominal connection, neither node is nominal-integrated,
    /// ABox-representation, nor data-value-applied; the subset creation-role set is
    /// a merging subset of the super set; and the subset label is a merging subset
    /// (AND-concepts ignored).
    pub fn is_individual_successor_link_cardinality_mergeable_for_nodes(
        &mut self,
        // `CIndividualSaturationProcessNode* subsetIndiSuccNode`
        subset_indi_succ_node: SatNodeId,
        subset_indi_succ_data: SaturationSuccessorDataId,
        super_indi_succ_node: SatNodeId,
        super_indi_succ_data: SaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (
            subset_value_nominal,
            subset_creation_roles,
            super_value_nominal,
            super_creation_roles,
        ) = {
            let process_context = calc_alg_context.process_context();
            let subset_data = process_context.sat_succ_data(subset_indi_succ_data);
            let super_data = process_context.sat_succ_data(super_indi_succ_data);
            (
                subset_data.value_nominal_connection,
                calc_alg_context.process_context().creation_roles(subset_data.creation_role_linker),
                super_data.value_nominal_connection,
                calc_alg_context.process_context().creation_roles(super_data.creation_role_linker),
            )
        };
        if subset_value_nominal || super_value_nominal {
            return false;
        }
        {
            let process_context = calc_alg_context.process_context();
            let subset_node = process_context.sat_node(subset_indi_succ_node);
            let super_node = process_context.sat_node(super_indi_succ_node);
            if subset_node.has_nominal_integrated() || super_node.has_nominal_integrated() {
                return false;
            }
            if subset_node.is_abox_individual_representation_node()
                || super_node.is_abox_individual_representation_node()
            {
                return false;
            }
            if subset_node.has_data_value_applied() || super_node.has_data_value_applied() {
                return false;
            }
        }
        if self.has_predecessor_merged_extension_link(subset_indi_succ_node, calc_alg_context)
            || self.has_predecessor_merged_extension_link(super_indi_succ_node, calc_alg_context)
        {
            return false;
        }
        if !self.value_singletons.is_empty()
            && (self.singleton_carriers.contains(&subset_indi_succ_node)
                || self.singleton_carriers.contains(&super_indi_succ_node))
        {
            return false;
        }
        if !self.is_successor_creation_role_merging_subset(
            &subset_creation_roles,
            &super_creation_roles,
            calc_alg_context,
        ) {
            return false;
        }
        if !self.is_individual_node_label_merging_subset(
            subset_indi_succ_node,
            super_indi_succ_node,
            true,
            calc_alg_context,
        ) {
            return false;
        }
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualSuccessorLinkCardinalityExtendedMergeable`
    /// (the `CSaturationSuccessorData*`/`CSaturationSuccessorData*` dispatcher overload). cpp 4599–4603.
    ///
    /// Unwraps both successor data's `mSuccIndiNode` and delegates to `_for_nodes`.
    pub fn is_individual_successor_link_cardinality_extended_mergeable(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CSaturationSuccessorData* indiSuccData1`
        indi_succ_data1: SaturationSuccessorDataId,
        // `CSaturationSuccessorData* indiSuccData2`
        indi_succ_data2: SaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let indi_succ_node1 = calc_alg_context
            .process_context()
            .sat_succ_data(indi_succ_data1)
            .get_successor_individual_node();
        let indi_succ_node2 = calc_alg_context
            .process_context()
            .sat_succ_data(indi_succ_data2)
            .get_successor_individual_node();
        self.is_individual_successor_link_cardinality_extended_mergeable_for_nodes(
            indi_proc_sat_node,
            indi_succ_node1,
            indi_succ_data1,
            indi_succ_node2,
            indi_succ_data2,
            calc_alg_context,
        )
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualSuccessorLinkCardinalityExtendedMergeable`
    /// (the explicit-node worker overload). cpp 4605–4635. [overload] `_for_nodes` suffix.
    ///
    /// The symmetric extended variant: neither VALUE-nominal, nominal-integrated,
    /// data-value-applied, nor ABox-representation; creation-role sets are merging
    /// subsets BOTH ways; and neither node's label merge is problematic for the other
    /// (via `isIndividualNodeLabelMergingProblematic` in both directions).
    pub fn is_individual_successor_link_cardinality_extended_mergeable_for_nodes(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        indi_succ_node1: SatNodeId,
        indi_succ_data1: SaturationSuccessorDataId,
        indi_succ_node2: SatNodeId,
        indi_succ_data2: SaturationSuccessorDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (value_nominal1, creation_roles1, value_nominal2, creation_roles2) = {
            let process_context = calc_alg_context.process_context();
            let data1 = process_context.sat_succ_data(indi_succ_data1);
            let data2 = process_context.sat_succ_data(indi_succ_data2);
            (
                data1.value_nominal_connection,
                calc_alg_context.process_context().creation_roles(data1.creation_role_linker),
                data2.value_nominal_connection,
                calc_alg_context.process_context().creation_roles(data2.creation_role_linker),
            )
        };
        if value_nominal1 || value_nominal2 {
            return false;
        }
        {
            let process_context = calc_alg_context.process_context();
            let node1 = process_context.sat_node(indi_succ_node1);
            let node2 = process_context.sat_node(indi_succ_node2);
            if node1.has_nominal_integrated() || node2.has_nominal_integrated() {
                return false;
            }
            if node1.has_data_value_applied() || node2.has_data_value_applied() {
                return false;
            }
            if node1.is_abox_individual_representation_node()
                || node2.is_abox_individual_representation_node()
            {
                return false;
            }
        }
        if self.has_predecessor_merged_extension_link(indi_succ_node1, calc_alg_context)
            || self.has_predecessor_merged_extension_link(indi_succ_node2, calc_alg_context)
        {
            return false;
        }
        if !self.value_singletons.is_empty()
            && (self.singleton_carriers.contains(&indi_succ_node1)
                || self.singleton_carriers.contains(&indi_succ_node2))
        {
            return false;
        }
        if !self.is_successor_creation_role_merging_subset(
            &creation_roles1,
            &creation_roles2,
            calc_alg_context,
        ) {
            return false;
        }
        if !self.is_successor_creation_role_merging_subset(
            &creation_roles2,
            &creation_roles1,
            calc_alg_context,
        ) {
            return false;
        }
        if self.is_individual_node_label_merging_problematic(
            indi_proc_sat_node,
            indi_succ_node1,
            indi_succ_node2,
            creation_roles1.to_vec(),
            calc_alg_context,
        ) {
            return false;
        }
        if self.is_individual_node_label_merging_problematic(
            indi_proc_sat_node,
            indi_succ_node2,
            indi_succ_node1,
            creation_roles2.to_vec(),
            calc_alg_context,
        ) {
            return false;
        }
        true
    }

    // =======================================================================
    // Simply-mergeable cardinality count (cpp 4498–4580).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getSuccessorLinkSimplyMergeableCardinalityCount`.
    /// cpp 4498–4580.
    ///
    /// Computes how much of `succLinkData`'s cardinality can be folded into the other
    /// merging successors. If some other successor with cardinality ≥ `succLinkData`'s
    /// is (cardinality-)mergeable and distinct-compatible, the whole remaining
    /// cardinality merges. Otherwise greedily merges into smaller mergeable successors
    /// up to `maxRequiredMergingCardinality`, marking pairwise-distinct successors as
    /// mutually distinct when an "into-all-mergeable" test fails. Returns the merged
    /// cardinality.
    pub fn get_successor_link_simply_mergeable_cardinality_count(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CSaturationSuccessorData* succLinkData`
        succ_link_data: SaturationSuccessorDataId,
        // `CIndividualSaturationSuccessorLinkDataLinker* mergingSuccDataLinker`
        merging_succ_data_linker: IndividualSaturationSuccessorLinkDataLinkerId,
        // `CPROCESSHASH<CSaturationSuccessorData*,cint64>* remainMergeableCardHash`
        remain_mergeable_card_hash: &mut crate::fxhash::FxHashMap<
            SaturationSuccessorDataId,
            Cint64,
        >,
        role: RoleId,
        max_required_merging_cardinality: Cint64,
        // `CPROCESSHASH<CSaturationSuccessorData*,CSaturationSuccessorData*>* mergeDistintHash`
        merge_distint_hash: &mut crate::fxhash::FxHashMap<
            SaturationSuccessorDataId,
            Vec<SaturationSuccessorDataId>,
        >,
        // `CPROCESSSET< QPair<...> >* mergeDistintSet`
        merge_distint_set: &mut crate::fxhash::FxHashSet<(
            SaturationSuccessorDataId,
            SaturationSuccessorDataId,
        )>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let succ_count = calc_alg_context
            .process_context()
            .sat_succ_data(succ_link_data)
            .get_successor_count();
        // When the owner node carries a predecessor-merged extension link, an
        // extension successor `(inv_c, X)` may also be linked through a sibling
        // role `r ⊑ inv_f` not listed in `inv_c`'s `creation_role_linker`. Simple
        // subset-merging `X` into another `inv_c`-successor `X+P` without `r` would
        // drop `∀inv(r).Win` consequences (a48 laser2/laser3 `v2_01_687_max1`).
        if self.has_predecessor_merged_extension_link(*indi_proc_sat_node, calc_alg_context) {
            return 0;
        }
        let mut remaining_cardinality = succ_count;

        let mut merging_succ_data_linker_it = merging_succ_data_linker;
        while merging_succ_data_linker_it.is_some() {
            let (merge_succ_link_data, next_linker) = {
                let linker = calc_alg_context
                    .process_context()
                    .indi_sat_succ_link_data_linker(merging_succ_data_linker_it);
                (linker.get_data(), linker.get_next())
            };
            if merge_succ_link_data != succ_link_data {
                let default_mergeable_cardinality = calc_alg_context
                    .process_context()
                    .sat_succ_data(merge_succ_link_data)
                    .get_successor_count();
                let mergeable_cardinality = remain_mergeable_card_hash
                    .get(&merge_succ_link_data)
                    .copied()
                    .unwrap_or(default_mergeable_cardinality);
                if mergeable_cardinality >= succ_count
                    && !merge_distint_set.contains(&Self::successor_data_pair(
                        merge_succ_link_data,
                        succ_link_data,
                    ))
                    && self.is_individual_successor_link_cardinality_mergeable(
                        succ_link_data,
                        merge_succ_link_data,
                        calc_alg_context,
                    )
                {
                    // Propagate every existing distinctness constraint on
                    // `succ_link_data` onto `merge_succ_link_data`: any
                    // witness slot previously attributed to `succ_link_data`
                    // now lives in `merge_succ_link_data`, so no distinct
                    // sibling `d` may later fold into `merge_succ_link_data`
                    // as well (e.g. a card-2 successor split across `s1` and
                    // `s3` cannot subsequently fold both `s1` and `s3` into
                    // one card-1 superset `s2`).
                    let distinct_successors = merge_distint_hash
                        .get(&succ_link_data)
                        .cloned()
                        .unwrap_or_default();
                    for dist_succ_data in distinct_successors {
                        if dist_succ_data != merge_succ_link_data {
                            let pair = Self::successor_data_pair(
                                merge_succ_link_data,
                                dist_succ_data,
                            );
                            if merge_distint_set.insert(pair) {
                                merge_distint_hash
                                    .entry(dist_succ_data)
                                    .or_default()
                                    .push(merge_succ_link_data);
                                merge_distint_hash
                                    .entry(merge_succ_link_data)
                                    .or_default()
                                    .push(dist_succ_data);
                            }
                        }
                    }
                    return remaining_cardinality;
                }
            }
            merging_succ_data_linker_it = next_linker;
        }

        let mut merged_cardinality: Cint64 = 0;
        merging_succ_data_linker_it = merging_succ_data_linker;
        while merging_succ_data_linker_it.is_some()
            && remaining_cardinality > 0
            && merged_cardinality < max_required_merging_cardinality
        {
            let (merge_succ_link_data, next_linker) = {
                let linker = calc_alg_context
                    .process_context()
                    .indi_sat_succ_link_data_linker(merging_succ_data_linker_it);
                (linker.get_data(), linker.get_next())
            };
            if merge_succ_link_data != succ_link_data {
                let default_mergeable_cardinality = calc_alg_context
                    .process_context()
                    .sat_succ_data(merge_succ_link_data)
                    .get_successor_count();
                let mergeable_cardinality = remain_mergeable_card_hash
                    .get(&merge_succ_link_data)
                    .copied()
                    .unwrap_or(default_mergeable_cardinality);
                if mergeable_cardinality > 0 && mergeable_cardinality < succ_count {
                    let merge_pair =
                        Self::successor_data_pair(merge_succ_link_data, succ_link_data);
                    if !merge_distint_set.contains(&merge_pair)
                        && self.is_individual_successor_link_cardinality_mergeable(
                            succ_link_data,
                            merge_succ_link_data,
                            calc_alg_context,
                        )
                    {
                        // Always record pairwise distinctness across the buckets
                        // receiving distinct witnesses of `succ_link_data` (and
                        // propagate existing constraints from `succ_link_data`
                        // onto `merge_succ_link_data`). Deleting the speculative
                        // `into_all_mergeable` lookahead preserves a provable
                        // bucket-disjointness invariant across subsequent merges.
                        if succ_count > 1 {
                            let distinct_successors = merge_distint_hash
                                .get(&succ_link_data)
                                .cloned()
                                .unwrap_or_default();
                            for dist_succ_data in distinct_successors {
                                if dist_succ_data != merge_succ_link_data {
                                    let pair = Self::successor_data_pair(
                                        merge_succ_link_data,
                                        dist_succ_data,
                                    );
                                    if merge_distint_set.insert(pair) {
                                        merge_distint_hash
                                            .entry(dist_succ_data)
                                            .or_default()
                                            .push(merge_succ_link_data);
                                        merge_distint_hash
                                            .entry(merge_succ_link_data)
                                            .or_default()
                                            .push(dist_succ_data);
                                    }
                                }
                            }
                            if merge_distint_set.insert(merge_pair) {
                                merge_distint_hash
                                    .entry(succ_link_data)
                                    .or_default()
                                    .push(merge_succ_link_data);
                                merge_distint_hash
                                    .entry(merge_succ_link_data)
                                    .or_default()
                                    .push(succ_link_data);
                            }
                        }

                        let merging_cardinality =
                            remaining_cardinality.min(mergeable_cardinality);
                        remaining_cardinality -= merging_cardinality;
                        merged_cardinality += merging_cardinality;
                    }
                }
            }
            merging_succ_data_linker_it = next_linker;
        }
        merged_cardinality
    }

    // =======================================================================
    // Qualified-successor count (cpp 4637–4713).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getIndividualNodeQualifiedSuccessorCount`.
    /// cpp 4637–4713.
    ///
    /// Counts (by cardinality) `indiProcSatNode`'s role successors that are NOT
    /// provably outside the qualification `conQualificationLinker` — VALUE-nominal
    /// connections count; otherwise a successor counts unless its label contains every
    /// qualification operand with the opposite negation (or, with a non-trivial
    /// qualification, fails to contain a needed operand). Returns the summed matching
    /// successor cardinality.
    pub fn get_individual_node_qualified_successor_count(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        role: RoleId,
        // `CSortedNegLinker<CConcept*>* conQualificationLinker`
        con_qualification_linker: Option<&[NegLink<ConceptId>]>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        let mut matching_succ_count: Cint64 = 0;
        let linked_succ_hash = calc_alg_context
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(*indi_proc_sat_node, false);
        if linked_succ_hash.is_none() {
            return matching_succ_count;
        }

        let pred_succ_data = calc_alg_context
            .process_context_mut()
            .linked_role_successor_data(linked_succ_hash, role, false);
        if pred_succ_data.is_none() {
            return matching_succ_count;
        }

        let mut trivial_qualification = true;
        if let Some(con_qualification_linker) = con_qualification_linker {
            for op_linker_it in con_qualification_linker.iter() {
                let op_code = calc_alg_context
                    .ontology_arenas()
                    .concept(op_linker_it.target)
                    .get_operator_code();
                if op_linker_it.negated || (op_code != CCATOM && op_code != CCSUB) {
                    trivial_qualification = false;
                    break;
                }
            }
        }

        let mut succ_role_data_ids: Vec<_> = calc_alg_context
            .process_context()
            .linked_role_sat_succ_data(pred_succ_data)
            .get_successor_node_data_map()
            .iter()
            .map(|(indi_id, data)| (*indi_id, *data))
            .collect();
        if !super::algorithm::preserve_native_successor_iteration() {
            succ_role_data_ids.sort_by_key(|(indi_id, _)| {
                super::algorithm::successor_iteration_key(0x0803, *indi_id as u64)
            });
        }

        for (_, succ_role_data_id) in succ_role_data_ids {
            let (active_count, succ_cardinality, value_nominal_connection, succ_node) = {
                let succ_role_data = calc_alg_context
                    .process_context()
                    .sat_succ_data(succ_role_data_id);
                (
                    succ_role_data.get_active_count(),
                    succ_role_data.get_successor_count(),
                    succ_role_data.value_nominal_connection,
                    succ_role_data.get_successor_individual_node(),
                )
            };
            if active_count < 1 {
                continue;
            }

            let mut operants_contained_negative = true;
            let mut operants_contained_positive = true;
            let mut operants_contained = true;
            if value_nominal_connection {
                operants_contained_positive = true;
            } else {
                let succ_con_set = calc_alg_context
                    .process_context_mut()
                    .sat_node_reapply_concept_saturation_label_set(succ_node, false);
                if succ_con_set.is_some() {
                    if let Some(con_qualification_linker) = con_qualification_linker {
                        for op_linker_it in con_qualification_linker.iter() {
                            if let Some(contained_negation) =
                                Self::sat_label_set_contains_concept_get_negation(
                                    succ_con_set,
                                    op_linker_it.target,
                                    calc_alg_context,
                                )
                            {
                                if contained_negation == op_linker_it.negated {
                                    operants_contained_negative = false;
                                } else {
                                    operants_contained_positive = false;
                                }
                            } else if trivial_qualification {
                                operants_contained_positive = false;
                            } else {
                                operants_contained = false;
                            }
                        }
                    } else {
                        operants_contained_negative = false;
                    }
                } else if trivial_qualification {
                    operants_contained_positive = false;
                } else {
                    operants_contained = false;
                }
            }
            let _ = operants_contained_negative;
            if operants_contained_positive || !operants_contained {
                matching_succ_count += succ_cardinality;
            }
        }
        matching_succ_count
    }

    // =======================================================================
    // Node-label merging problematic test (cpp 4716–4803).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isIndividualNodeLabelMergingProblematic`.
    /// cpp 4716–4803.
    ///
    /// For merging `mergingSuccNode` into `probTestingSuccNode`, true if any concept
    /// of the merging label conflicts in the prob-testing label (opposite negation, or
    /// an implication whose body operand is absent from both), or — for concepts not
    /// present in the prob-testing label — if the concept is "critical": it would
    /// re-trigger a predecessor ATMOST/¬ATLEAST over the allowance, or it is a
    /// propagation ∀/¬∃-family concept whose role already has a prob-testing linked
    /// successor, or a ∃/self/≥ (resp. ∀/≤) concept whose super-role has a pending
    /// backward-propagation reapply linker. Returns whether merging is problematic.
    pub fn is_individual_node_label_merging_problematic(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CIndividualSaturationProcessNode* mergingSuccNode`
        merging_succ_node: SatNodeId,
        // `CIndividualSaturationProcessNode* probTestingSuccNode`
        prob_testing_succ_node: SatNodeId,
        // `CXNegLinker<CRole*>* creationRoleLinker`
        creation_role_linker: Vec<NegLink<RoleId>>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let merging_con_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(merging_succ_node, false);
        let prop_test_con_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(prob_testing_succ_node, false);
        if merging_con_set.is_none() || prop_test_con_set.is_none() {
            return false;
        }

        let mut merging_iterator = calc_alg_context
            .process_context()
            .sat_label_get_iterator(merging_con_set, true, false);
        while merging_iterator.has_next() {
            let con_des = merging_iterator.get_concept_saturation_descriptor();
            if con_des.is_some() {
                let (concept, negation, con_tag) = {
                    let process_context = calc_alg_context.process_context();
                    let con_des_ref = process_context.con_sat_desc(con_des);
                    let concept = con_des_ref.get_concept();
                    let negation = con_des_ref.get_negation();
                    let con_tag = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_concept_tag();
                    (concept, negation, con_tag)
                };

                let mut prop_test_con_des = ConceptSaturationDescriptorId::NONE;
                let mut prop_test_imp_reap_des =
                    ImplicationReapplyConceptSaturationDescriptorId::NONE;
                let contained = calc_alg_context
                    .process_context()
                    .sat_label_get_concept_descriptor_and_reapply_queue_by_tag(prop_test_con_set, con_tag,
                        &mut prop_test_con_des,
                        &mut prop_test_imp_reap_des,
                    );
                if contained {
                    if prop_test_con_des.is_some() {
                        if calc_alg_context
                            .process_context()
                            .con_sat_desc(prop_test_con_des)
                            .get_negation()
                            != negation
                        {
                            return true;
                        }
                        // Defense-in-depth (a45 BLOCKER-1 / OLDER-1): even when
                        // both merge candidates carry the same `≤n r.C` / `¬≥n r.C`,
                        // merging combines their distinct `r`-successors and can
                        // exceed `n`, so never skip Check (2) when the tested
                        // successor already has `r`-successors.
                        let (op_code, con_role) = {
                            let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
                            (concept_ref.get_operator_code(), concept_ref.get_role())
                        };
                        if ((!negation && op_code == CCATMOST)
                            || (negation && op_code == CCATLEAST))
                            && con_role.is_some()
                        {
                            let mut prob_node = prob_testing_succ_node;
                            self.collect_linked_successor_nodes(
                                &mut prob_node,
                                calc_alg_context,
                                INVALID,
                            );
                            let prop_test_linked_succ_hash = calc_alg_context
                                .process_context_mut()
                                .sat_node_ext_linked_role_successor_hash(
                                    prob_testing_succ_node,
                                    false,
                                );
                            if prop_test_linked_succ_hash.is_some() {
                                let role_succ_data = calc_alg_context
                                    .process_context()
                                    .linked_role_sat_succ_hash(prop_test_linked_succ_hash)
                                    .role_succ_data_hash
                                    .get(&con_role)
                                    .copied();
                                if let Some(role_succ_data) =
                                    role_succ_data.filter(|d| d.is_some())
                                {
                                    if calc_alg_context
                                        .process_context()
                                        .linked_role_sat_succ_data(role_succ_data)
                                        .succ_count
                                        > 0
                                    {
                                        return true;
                                    }
                                }
                            }
                        }
                    } else if prop_test_imp_reap_des.is_some() {
                        // Walk the entire pending implication-reapply chain on
                        // `con_tag`, checking both polarities (`wanted_negation
                        // = !trigger_link.negated`) and signed head presence so
                        // negated triggers, chained implications, and opposite-
                        // polarity heads cannot be missed when merging two
                        // successor labels.
                        let mut imp_reap_it = prop_test_imp_reap_des;
                        while imp_reap_it.is_some() {
                            let (prop_test_imp_con, trigger_idx, next_imp_reap) = {
                                let imp_ref = calc_alg_context
                                    .process_context()
                                    .imp_reapply_con_sat_desc(imp_reap_it);
                                (
                                    imp_ref.get_implication_concept(),
                                    imp_ref.get_next_trigger_index(),
                                    imp_ref.get_next(),
                                )
                            };
                            let (trigger_matches, first_operand) = {
                                let ops = calc_alg_context
                                    .ontology_arenas()
                                    .concept(prop_test_imp_con)
                                    .get_operand_list();
                                let trigger_matches = match trigger_idx
                                    .and_then(|idx| ops.get(idx))
                                {
                                    Some(trigger_link) => !trigger_link.negated == negation,
                                    None => !negation,
                                };
                                (trigger_matches, ops.first().copied())
                            };
                            if trigger_matches {
                                if let Some(first_op) = first_operand {
                                    let prop_test_has_head =
                                        Self::sat_label_set_contains_concept_get_negation(
                                            prop_test_con_set,
                                            first_op.target,
                                            calc_alg_context,
                                        ) == Some(first_op.negated);
                                    let merging_has_head =
                                        Self::sat_label_set_contains_concept_get_negation(
                                            merging_con_set,
                                            first_op.target,
                                            calc_alg_context,
                                        ) == Some(first_op.negated);
                                    if !prop_test_has_head && !merging_has_head {
                                        return true;
                                    }
                                }
                            }
                            imp_reap_it = next_imp_reap;
                        }
                    }
                } else {
                    // Concept absent in `propTestConSet` — "test whether concept is
                    // critical" (cpp 4736-4805). Any hit means merging COULD trip a
                    // cardinality/propagation interaction ⇒ problematic (true).

                    // (1) Predecessor-label ≤n / ¬≥n re-count: an ATMOST (or negated
                    // ATLEAST) on the merged-INTO predecessor whose role is reached by
                    // a creation super-role, re-counted against its bound.
                    let pred_con_set = calc_alg_context
                        .process_context_mut()
                        .sat_node_reapply_concept_saturation_label_set(*indi_proc_sat_node, false);
                    if pred_con_set.is_some() {
                        let mut pred_iterator = calc_alg_context
                            .process_context()
                            .sat_label_get_iterator(pred_con_set, true, false);
                        while pred_iterator.has_next() {
                            let pred_con_des = pred_iterator.get_concept_saturation_descriptor();
                            if pred_con_des.is_some() {
                                let (pred_concept_orig, pred_con_negation) = {
                                    let con_des_ref = calc_alg_context
                                        .process_context()
                                        .con_sat_desc(pred_con_des);
                                    (con_des_ref.get_concept(), con_des_ref.get_negation())
                                };
                                let pred_con_op_code = calc_alg_context
                                    .ontology_arenas()
                                    .concept(pred_concept_orig)
                                    .get_operator_code();
                                if (pred_con_negation && pred_con_op_code == CCATLEAST)
                                    || (!pred_con_negation && pred_con_op_code == CCATMOST)
                                {
                                    let pred_concept = pred_concept_orig;
                                    let mut pred_op_con = ConceptId::NONE;
                                    if let Some(first_op) = calc_alg_context
                                        .ontology_arenas()
                                        .concept(pred_concept_orig)
                                        .get_operand_list()
                                        .first()
                                    {
                                        pred_op_con = first_op.target;
                                    }
                                    if pred_op_con.is_none() || pred_op_con == concept {
                                        let (pred_role, pred_parameter, pred_operands) = {
                                            let pred_concept_ref = calc_alg_context
                                                .ontology_arenas()
                                                .concept(pred_concept);
                                            (
                                                pred_concept_ref.get_role(),
                                                pred_concept_ref.get_parameter(),
                                                pred_concept_ref.get_operand_list().to_vec(),
                                            )
                                        };
                                        for creation_role_it in
                                            creation_role_linker.iter().filter(|l| !l.negated)
                                        {
                                            // KONCLUDE-PORT-NOTE[identity]: saturation-side
                                            // super-role walk — self-inclusive helper.
                                            let creation_super_roles =
                                                Self::saturation_indirect_super_roles(
                                                    creation_role_it.target,
                                                    calc_alg_context,
                                                );
                                            for creation_super_role_it in
                                                creation_super_roles.iter().filter(|l| !l.negated)
                                            {
                                                let creation_super_role =
                                                    creation_super_role_it.target;
                                                if creation_super_role == pred_role {
                                                    let allowed_cardinality = pred_parameter
                                                        - Cint64::from(pred_con_negation);
                                                    let qualification = if pred_operands.is_empty()
                                                    {
                                                        None
                                                    } else {
                                                        Some(pred_operands.as_slice())
                                                    };
                                                    if self.get_individual_node_qualified_successor_count(
                                                        indi_proc_sat_node,
                                                        creation_super_role,
                                                        qualification,
                                                        calc_alg_context,
                                                    ) > allowed_cardinality
                                                    {
                                                        return true;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            pred_iterator.move_next();
                        }
                    }

                    let (op_code, con_op, con_role) = {
                        let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
                        (
                            concept_ref.get_operator_code(),
                            concept_ref.get_concept_operator(),
                            concept_ref.get_role(),
                        )
                    };

                    // (2) ∀/¬∃/≤/¬≥ over a role the prob-testing successor already has
                    // linked successors for — merging would demand new propagation.
                    if (!negation && con_op.has_partial_operator_code_flag(CCFS_AQALL_TYPE))
                        || (negation && con_op.has_partial_operator_code_flag(CCFS_SOME_TYPE))
                        || (!negation && op_code == CCATMOST)
                        || (negation && op_code == CCATLEAST)
                    {
                        let mut prob_node = prob_testing_succ_node;
                        self.collect_linked_successor_nodes(
                            &mut prob_node,
                            calc_alg_context,
                            INVALID,
                        );
                        let prop_test_linked_succ_hash = calc_alg_context
                            .process_context_mut()
                            .sat_node_ext_linked_role_successor_hash(prob_testing_succ_node, false);
                        if prop_test_linked_succ_hash.is_some() && con_role.is_some() {
                            // hasLinkedRoleSuccessorData(role): value(role) && mSuccCount > 0.
                            let role_succ_data = calc_alg_context
                                .process_context()
                                .linked_role_sat_succ_hash(prop_test_linked_succ_hash)
                                .role_succ_data_hash
                                .get(&con_role)
                                .copied();
                            if let Some(role_succ_data) = role_succ_data.filter(|d| d.is_some()) {
                                if calc_alg_context
                                    .process_context()
                                    .linked_role_sat_succ_data(role_succ_data)
                                    .succ_count
                                    > 0
                                {
                                    return true;
                                }
                            }
                        }
                    }

                    // (3) ∃/Self/≥ (or ¬∀/¬≤) whose role has backward-propagation
                    // reapply descriptors on the prob-testing successor.
                    if (!negation
                        && con_op.has_partial_operator_code_flag(
                            CCFS_SOME_TYPE | CCF_SELF | CCF_ATLEAST,
                        ))
                        || (negation
                            && con_op.has_partial_operator_code_flag(CCFS_AQALL_TYPE | CCF_ATMOST))
                    {
                        let prop_test_backward_prop_hash = calc_alg_context
                            .process_context()
                            .sat_node(prob_testing_succ_node)
                            .role_back_prop_hash;
                        if prop_test_backward_prop_hash.is_some() && con_role.is_some() {
                            // KONCLUDE-PORT-NOTE[identity]: saturation-side super-role walk.
                            let super_roles =
                                Self::saturation_indirect_super_roles(con_role, calc_alg_context);
                            for super_role_it in super_roles.iter().filter(|l| !l.negated) {
                                let has_reapply = calc_alg_context
                                    .process_context()
                                    .role_backward_sat_prop_hash(prop_test_backward_prop_hash)
                                    .get_role_backward_propagation_data_hash()
                                    .get(&super_role_it.target)
                                    .map(|data| data.reapply_linker.is_some())
                                    .unwrap_or(false);
                                if has_reapply {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            merging_iterator.move_next();
        }
        false
    }

    // =======================================================================
    // Extended-mergeable cardinality count (cpp 4808–4831).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getSuccessorLinkExtendedMergeableCardinalityCount`.
    /// cpp 4808–4831.
    ///
    /// Finds the first other merging successor that is extended-cardinality-mergeable
    /// with `succLinkData` and distinct-compatible; folds its remaining cardinality to
    /// zero, propagates the merge-distinctness relation, reports it through
    /// `mergedSuccLinkData`, and returns its mergeable cardinality (0 when none).
    pub fn get_successor_link_extended_mergeable_cardinality_count(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        // `CSaturationSuccessorData* succLinkData`
        succ_link_data: SaturationSuccessorDataId,
        // `CSaturationSuccessorData** mergedSuccLinkData` (out)
        merged_succ_link_data: Option<&mut SaturationSuccessorDataId>,
        // `CIndividualSaturationSuccessorLinkDataLinker* mergingSuccDataLinker`
        merging_succ_data_linker: IndividualSaturationSuccessorLinkDataLinkerId,
        // `CPROCESSHASH<CSaturationSuccessorData*,cint64>* remainMergeableCardHash`
        remain_mergeable_card_hash: &mut crate::fxhash::FxHashMap<
            SaturationSuccessorDataId,
            Cint64,
        >,
        role: RoleId,
        max_required_merging_cardinality: Cint64,
        // `CPROCESSHASH<CSaturationSuccessorData*,CSaturationSuccessorData*>* mergeDistintHash`
        merge_distint_hash: &mut crate::fxhash::FxHashMap<
            SaturationSuccessorDataId,
            Vec<SaturationSuccessorDataId>,
        >,
        // `CPROCESSSET< QPair<...> >* mergeDistintSet`
        merge_distint_set: &mut crate::fxhash::FxHashSet<(
            SaturationSuccessorDataId,
            SaturationSuccessorDataId,
        )>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Cint64 {
        if self.has_predecessor_merged_extension_link(*indi_proc_sat_node, calc_alg_context) {
            return 0;
        }
        let mut merged_succ_link_data = merged_succ_link_data;
        let mut merging_succ_data_linker_it = merging_succ_data_linker;
        while merging_succ_data_linker_it.is_some() {
            let (merge_succ_link_data, next_linker) = {
                let linker = calc_alg_context
                    .process_context()
                    .indi_sat_succ_link_data_linker(merging_succ_data_linker_it);
                (linker.get_data(), linker.get_next())
            };
            let default_mergeable_cardinality = calc_alg_context
                .process_context()
                .sat_succ_data(merge_succ_link_data)
                .get_successor_count();
            let mergeable_cardinality = remain_mergeable_card_hash
                .get(&merge_succ_link_data)
                .copied()
                .unwrap_or(default_mergeable_cardinality);
            if mergeable_cardinality > 0
                && !merge_distint_set.contains(&Self::successor_data_pair(
                    merge_succ_link_data,
                    succ_link_data,
                ))
                && self.is_individual_successor_link_cardinality_extended_mergeable(
                    indi_proc_sat_node,
                    succ_link_data,
                    merge_succ_link_data,
                    calc_alg_context,
                )
            {
                remain_mergeable_card_hash.insert(merge_succ_link_data, 0);
                // `merge_succ_link_data` is retired (remaining = 0) and its
                // witnesses move onto the surviving `succ_link_data`, so
                // distinctness constraints on `merge_succ_link_data` must be
                // propagated onto `succ_link_data` (a45 MINOR-1).
                let distinct_successors = merge_distint_hash
                    .get(&merge_succ_link_data)
                    .cloned()
                    .unwrap_or_default();
                for dist_succ_data in distinct_successors {
                    if dist_succ_data != succ_link_data {
                        let pair = Self::successor_data_pair(succ_link_data, dist_succ_data);
                        if merge_distint_set.insert(pair) {
                            merge_distint_hash
                                .entry(dist_succ_data)
                                .or_default()
                                .push(succ_link_data);
                            merge_distint_hash
                                .entry(succ_link_data)
                                .or_default()
                                .push(dist_succ_data);
                        }
                    }
                }
                if let Some(out_merged_succ_link_data) = merged_succ_link_data.as_deref_mut() {
                    *out_merged_succ_link_data = merge_succ_link_data;
                }
                return mergeable_cardinality;
            }
            merging_succ_data_linker_it = next_linker;
        }
        0
    }

    fn successor_data_pair(
        first: SaturationSuccessorDataId,
        second: SaturationSuccessorDataId,
    ) -> (SaturationSuccessorDataId, SaturationSuccessorDataId) {
        if first.raw <= second.raw {
            (first, second)
        } else {
            (second, first)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::completion::context::CalculationAlgorithmContextBase;
    use super::super::super::model::concept::Concept;
    use super::super::super::model::op::{CCATMOST, CCATOM, CCTOP};
    use super::super::super::model::role::Role;
    use super::super::super::process::sat_linker::IndividualSaturationProcessNodeLinker;
    use super::super::super::process::sat_node::IndividualSaturationProcessNode;
    use super::super::super::process::sat_ref::ExtendedConceptReferenceLinkingData;
    use super::super::super::saturation::satellites::{
        ConceptSaturationDescriptor, ConceptSaturationDescriptorReapplyData,
        ImplicationReapplyConceptSaturationDescriptor,
        ImplicationReapplyConceptSaturationDescriptorId,
        IndividualSaturationSuccessorLinkDataLinkerId, LinkedRoleSaturationSuccessorData,
        SaturationSuccessorData,
    };
    use super::super::algorithm::SaturationTaskHandleAlgorithm;
    use super::*;

    fn make_role(ctx: &mut CalculationAlgorithmContextBase, tag: Cint64) -> RoleId {
        let mut role = Role::new();
        role.set_role_tag(tag);
        ctx.ontology_arenas_mut().alloc_role(role)
    }

    fn atom(ctx: &mut CalculationAlgorithmContextBase, tag: Cint64) -> ConceptId {
        let mut concept = Concept::new();
        concept.set_operator_code(CCATOM).set_concept_tag(tag);
        ctx.ontology_arenas_mut().alloc_concept(concept)
    }

    fn insert_label(
        ctx: &mut CalculationAlgorithmContextBase,
        node: SatNodeId,
        concept: ConceptId,
        negated: bool,
    ) {
        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, true);
        let mut descriptor = ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(concept, negated);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);
        let con_tag = ctx.ontology_arenas().concept(concept).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_insert_concept_return_clashed(
                label_set, descriptor, con_tag, None, None,
            );
    }

    #[test]
    fn s08_create_ancestor_successor_merging_extension_forwards_label_and_inverse_link() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = make_role(&mut ctx, 7101);
        let inv_role = make_role(&mut ctx, 7103);
        let creation_role = make_role(&mut ctx, 7105);
        let inv_creation_role = make_role(&mut ctx, 7107);
        let creation_super_role = make_role(&mut ctx, 7109);
        ctx.ontology_arenas_mut()
            .role_mut(role)
            .set_inverse_role(inv_role);
        ctx.ontology_arenas_mut()
            .role_mut(creation_role)
            .set_inverse_role(inv_creation_role);
        ctx.ontology_arenas_mut()
            .role_mut(inv_creation_role)
            .add_indirect_super_role_linker(NegLink {
                target: creation_super_role,
                negated: false,
            });

        let mut indi = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7201));
        let succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7203));
        let anc = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7205));
        ctx.process_context_mut()
            .sat_node_mut(indi)
            .init_individual_saturation_process_node(7201, Id::NONE, Id::NONE);
        ctx.process_context_mut()
            .sat_node_mut(succ)
            .init_individual_saturation_process_node(7203, Id::NONE, Id::NONE);
        ctx.process_context_mut()
            .sat_node_mut(anc)
            .init_individual_saturation_process_node(7205, Id::NONE, Id::NONE);
        let forwarded = atom(&mut ctx, 7211);
        insert_label(&mut ctx, succ, forwarded, false);
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(anc, true);

        let anc_linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(anc, true);
        let anc_succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(anc_linked_hash, inv_role, true);
        let anc_succ_link = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(indi)
                .set_successor_count(1)
                .set_active_count(1);
            let id = ctx.process_context_mut().alloc_sat_succ_data(data);
            ctx.process_context_mut().sat_succ_push_creation_role(
                id,
                NegLink {
                    target: inv_role,
                    negated: false,
                },
            );
            id
        };
        {
            let anc_succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(anc_succ_data);
            anc_succ_data_ref.set_last_successor_link_data(anc_succ_link);
            anc_succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(7201, anc_succ_link);
        }

        assert!(algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role,
            succ,
            anc,
            &[NegLink {
                target: creation_role,
                negated: false
            }],
            &mut ctx,
        ));

        let anc_label = ctx
            .process_context()
            .sat_node(anc)
            .reapply_con_sat_label_set;
        let mut con_des = ConceptSaturationDescriptorId::NONE;
        let mut imp_des = ImplicationReapplyConceptSaturationDescriptorId::NONE;
        let forwarded_tag = ctx.ontology_arenas().concept(forwarded).get_concept_tag();
        assert!(ctx
            .process_context()
            .sat_label_get_concept_saturation_descriptor_by_tag(anc_label, forwarded_tag, &mut con_des, &mut imp_des,));
        assert!(ctx
            .process_context()
            .sat_node(succ)
            .get_copy_depending_individual_node_linker()
            .iter()
            .any(|link| link.target == anc && !link.negated));
        let func_ext = ctx
            .process_context_mut()
            .sat_node_functional_concepts_extension_data(succ, false);
        assert!(ctx
            .process_context()
            .sat_indi_node_functional_concept_ext_data(func_ext)
            .has_individual_node_forwarding_predecessor_merged(anc, creation_role));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                anc_linked_hash,
                creation_super_role,
                indi,
                Some(inv_creation_role),
                1,
            ));
        assert!(!algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role,
            succ,
            anc,
            &[NegLink {
                target: creation_role,
                negated: false
            }],
            &mut ctx,
        ));
    }

    #[test]
    fn s08_create_ancestor_successor_merging_extension_preserves_and_bumps_cardinality() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = make_role(&mut ctx, 7301);
        let inv_role = make_role(&mut ctx, 7303);
        let creation_role = make_role(&mut ctx, 7305);
        let inv_creation_role = make_role(&mut ctx, 7307);
        let creation_super_role = make_role(&mut ctx, 7309);
        ctx.ontology_arenas_mut()
            .role_mut(role)
            .set_inverse_role(inv_role);
        ctx.ontology_arenas_mut()
            .role_mut(creation_role)
            .set_inverse_role(inv_creation_role);
        ctx.ontology_arenas_mut()
            .role_mut(inv_creation_role)
            .add_indirect_super_role_linker(NegLink {
                target: creation_super_role,
                negated: false,
            });

        let mut indi = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7401));
        let succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7403));
        let anc = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7405));
        for (node, id) in [(indi, 7401), (succ, 7403), (anc, 7405)] {
            ctx.process_context_mut()
                .sat_node_mut(node)
                .init_individual_saturation_process_node(id, Id::NONE, Id::NONE);
        }

        let anc_linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(anc, true);
        let anc_succ_data =
            ctx.process_context_mut()
                .linked_role_successor_data(anc_linked_hash, inv_role, true);
        let anc_succ_link = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(indi)
                .set_successor_count(2)
                .set_active_count(1);
            let id = ctx.process_context_mut().alloc_sat_succ_data(data);
            ctx.process_context_mut().sat_succ_push_creation_role(
                id,
                NegLink {
                    target: inv_role,
                    negated: false,
                },
            );
            id
        };
        {
            let anc_succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(anc_succ_data);
            anc_succ_data_ref.set_last_successor_link_data(anc_succ_link);
            anc_succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(7401, anc_succ_link);
        }

        // First call must forward count = 2 (not hardcoded 1).
        assert!(algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role,
            succ,
            anc,
            &[NegLink {
                target: creation_role,
                negated: false,
            }],
            &mut ctx,
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                anc_linked_hash,
                creation_super_role,
                indi,
                Some(inv_creation_role),
                2,
            ));

        // Late cardinality bump 2 -> 3 must re-run and raise the forwarded count.
        ctx.process_context_mut()
            .sat_succ_data_mut(anc_succ_link)
            .set_successor_count(3);
        assert!(algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role,
            succ,
            anc,
            &[NegLink {
                target: creation_role,
                negated: false,
            }],
            &mut ctx,
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                anc_linked_hash,
                creation_super_role,
                indi,
                Some(inv_creation_role),
                3,
            ));
        // Repeated call at count 3 is a no-op.
        assert!(!algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role,
            succ,
            anc,
            &[NegLink {
                target: creation_role,
                negated: false,
            }],
            &mut ctx,
        ));
    }

    #[test]
    fn s08_create_ancestor_successor_merging_extension_handles_same_node_without_self_copy() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role = make_role(&mut ctx, 7501);
        let inv_role = make_role(&mut ctx, 7503);
        let creation_role = make_role(&mut ctx, 7505);
        let inv_creation_role = make_role(&mut ctx, 7507);
        let creation_super_role = make_role(&mut ctx, 7509);
        ctx.ontology_arenas_mut()
            .role_mut(role)
            .set_inverse_role(inv_role);
        ctx.ontology_arenas_mut()
            .role_mut(creation_role)
            .set_inverse_role(inv_creation_role);
        ctx.ontology_arenas_mut()
            .role_mut(inv_creation_role)
            .add_indirect_super_role_linker(NegLink {
                target: creation_super_role,
                negated: false,
            });

        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(7601));
        ctx.process_context_mut()
            .sat_node_mut(node)
            .init_individual_saturation_process_node(7601, Id::NONE, Id::NONE);

        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node, true);
        let succ_data = ctx
            .process_context_mut()
            .linked_role_successor_data(linked_hash, inv_role, true);
        let succ_link = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(node)
                .set_successor_count(2)
                .set_active_count(1);
            let id = ctx.process_context_mut().alloc_sat_succ_data(data);
            ctx.process_context_mut().sat_succ_push_creation_role(
                id,
                NegLink {
                    target: inv_role,
                    negated: false,
                },
            );
            id
        };
        {
            let succ_data_ref = ctx
                .process_context_mut()
                .linked_role_sat_succ_data_mut(succ_data);
            succ_data_ref.set_last_successor_link_data(succ_link);
            succ_data_ref
                .get_successor_node_data_map_mut()
                .insert(7601, succ_link);
        }

        // Same node for `succ` and `anc` must still forward `inv_creation_role`
        // at count 2 while NOT creating a self-loop in copy dependents.
        let mut node_ref = node;
        assert!(algo.create_ancestor_successor_merging_extension(
            &mut node_ref,
            role,
            node,
            node,
            &[NegLink {
                target: creation_role,
                negated: false,
            }],
            &mut ctx,
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                linked_hash,
                creation_super_role,
                node,
                Some(inv_creation_role),
                2,
            ));
        // Simulating `update_role_all_concepts_extensions` resolving `node` to
        // a richer successor and deactivating the original entry must NOT
        // re-trigger forwarding at the same cardinality (no ping-pong loop).
        ctx.process_context_mut()
            .linked_role_successor_hash_deactivate_linked_successor(
                linked_hash,
                creation_super_role,
                node,
                inv_creation_role,
            );
        assert!(
            !algo.create_ancestor_successor_merging_extension(
                &mut node_ref,
                role,
                node,
                node,
                &[NegLink {
                    target: creation_role,
                    negated: false,
                }],
                &mut ctx,
            ),
            "deactivating resolved entry must not ping-pong at the same cardinality"
        );
        // Raising `anc_succ_count` from 2 -> 3 MUST still forward once.
        ctx.process_context_mut()
            .sat_succ_data_mut(succ_link)
            .set_successor_count(3);
        assert!(algo.create_ancestor_successor_merging_extension(
            &mut node_ref,
            role,
            node,
            node,
            &[NegLink {
                target: creation_role,
                negated: false,
            }],
            &mut ctx,
        ));
        assert!(ctx
            .process_context()
            .linked_role_successor_hash_has_active_linked_successor(
                linked_hash,
                creation_super_role,
                node,
                Some(inv_creation_role),
                3,
            ));
        assert!(
            ctx.process_context()
                .sat_node(node)
                .get_copy_depending_individual_node_linker()
                .is_empty(),
            "same-node merge must not add a copy-dependent self-loop"
        );
    }

    #[test]
    fn s08_atmost_merging_driver_drains_empty_queued_node() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let mut linker = IndividualSaturationProcessNodeLinker::new();
        linker.init_process_node_linker(node, true);
        let linker = ctx
            .process_context_mut()
            .alloc_indi_sat_process_node_linker(linker);
        ctx.processing_data_box_mut()
            .set_saturation_atmost_merging_process_linker(linker);

        assert!(!algo.try_atmost_concept_successor_merging(&mut ctx));
        assert!(!ctx
            .processing_data_box()
            .has_saturation_atmost_merging_process_linker());
        assert!(!ctx
            .process_context()
            .indi_sat_process_node_linker(linker)
            .is_processing_queued());
    }

    #[test]
    fn s08_atmost_merging_driver_materializes_concept_data_and_takes_concepts() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let data = ctx
            .process_context_mut()
            .sat_node_ext_atmost_successor_merging_data(node, true);
        let con = ctx
            .process_context_mut()
            .alloc_con_sat_desc(ConceptSaturationDescriptor::new());
        ctx.process_context_mut()
            .sat_atmost_successor_merging_data_add_merging_processing_concept(data, con);

        let mut linker = IndividualSaturationProcessNodeLinker::new();
        linker.init_process_node_linker(node, true);
        let linker = ctx
            .process_context_mut()
            .alloc_indi_sat_process_node_linker(linker);
        ctx.processing_data_box_mut()
            .set_saturation_atmost_merging_process_linker(linker);

        assert!(!algo.try_atmost_concept_successor_merging(&mut ctx));
        assert_eq!(
            ctx.process_context()
                .sat_atmost_successor_merging_data(data)
                .get_merging_concept_linker(),
            Id::NONE
        );
        assert!(ctx
            .process_context_mut()
            .sat_atmost_successor_merging_data_concept_merging_hash(data, false)
            .is_some());
    }

    #[test]
    fn s08_collect_atmost_trivial_missing_operand_skips_successor_without_label_set() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(11);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_parameter(1)
                .set_concept_tag(13)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(succ_node)
                .set_successor_count(2)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(succ_node.index() as Cint64, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut root_ref = root;
        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = -1;

        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root_ref,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );

        assert_eq!(found, 0);
        assert_eq!(min_cardinality, 0);
        assert_eq!(merging, IndividualSaturationSuccessorLinkDataLinkerId::NONE);
        // MINOR-2: skipped irrelevant successors must not populate `last_successor_node`.
        assert_eq!(last_successor, SatNodeId::NONE);
    }

    #[test]
    fn s08_collect_atmost_positive_operand_prepends_countable_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(21);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_parameter(1)
                .set_concept_tag(23)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(succ_node, true);
        let operand_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(operand, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let operand_tag = ctx.ontology_arenas().concept(operand).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(label_set)
            .concept_des_dep_hash
            .insert(
                operand_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: operand_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );

        let succ_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(succ_node)
                .set_successor_count(2)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(succ_node.index() as Cint64, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut root_ref = root;
        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = 0;

        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root_ref,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );

        assert_eq!(found, 2);
        assert_eq!(min_cardinality, 2);
        assert_eq!(last_successor, succ_node);
        let linker = ctx
            .process_context()
            .indi_sat_succ_link_data_linker(merging);
        assert_eq!(linker.get_data(), succ_data);
        assert_eq!(
            linker.get_next(),
            IndividualSaturationSuccessorLinkDataLinkerId::NONE
        );
        assert!(ctx
            .process_context()
            .sat_node(root)
            .direct_status_flags
            .has_clashed_flag());
    }

    #[test]
    fn s08_collect_atmost_operand_representative_updates_min_without_linking() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(41);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_parameter(3)
                .set_concept_tag(43)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(succ_node, true);
        let mut concept_sat_item = ExtendedConceptReferenceLinkingData::new();
        concept_sat_item.init_concept_saturation_testing_item(operand, false, RoleId::NONE);
        let concept_sat_item = ctx
            .process_context_mut()
            .alloc_extended_con_ref_linking_data(concept_sat_item);
        ctx.process_context_mut()
            .sat_node_mut(succ_node)
            .concept_saturation_link_ref_data = concept_sat_item;

        let succ_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(succ_node)
                .set_successor_count(2)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(succ_node.index() as Cint64, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut root_ref = root;
        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = 0;

        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root_ref,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );

        assert_eq!(found, 0);
        assert_eq!(min_cardinality, 2);
        assert_eq!(merging, IndividualSaturationSuccessorLinkDataLinkerId::NONE);
        assert_eq!(last_successor, succ_node);
    }

    #[test]
    fn s08_collect_atmost_no_operand_existing_label_set_counts_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_parameter(3)
                .set_concept_tag(31);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(succ_node, true);
        let succ_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(succ_node)
                .set_successor_count(1)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(succ_node.index() as Cint64, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut root_ref = root;
        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = 0;

        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root_ref,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );

        assert_eq!(found, 1);
        assert_eq!(min_cardinality, 1);
        assert_eq!(
            ctx.process_context()
                .indi_sat_succ_link_data_linker(merging)
                .get_data(),
            succ_data
        );
    }

    #[test]
    fn s08_collect_atmost_top_representative_updates_min_without_linking() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let top = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCTOP).set_concept_tag(51);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        ctx.processing_data_box_mut().ontology_top_concept = top;
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_parameter(3)
                .set_concept_tag(53);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let succ_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(succ_node, true);
        let mut concept_sat_item = ExtendedConceptReferenceLinkingData::new();
        concept_sat_item.init_concept_saturation_testing_item(top, false, RoleId::NONE);
        let concept_sat_item = ctx
            .process_context_mut()
            .alloc_extended_con_ref_linking_data(concept_sat_item);
        ctx.process_context_mut()
            .sat_node_mut(succ_node)
            .concept_saturation_link_ref_data = concept_sat_item;

        let succ_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(succ_node)
                .set_successor_count(1)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(succ_node.index() as Cint64, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut root_ref = root;
        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = 0;

        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root_ref,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );

        assert_eq!(found, 0);
        assert_eq!(min_cardinality, 1);
        assert_eq!(merging, IndividualSaturationSuccessorLinkDataLinkerId::NONE);
        assert_eq!(last_successor, succ_node);
    }

    #[test]
    fn s08_successor_creation_role_subset_uses_non_negated_roles() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let role_a = RoleId::new(7);
        let role_b = RoleId::new(11);
        let subset = vec![NegLink {
            target: role_a,
            negated: false,
        }];
        let super_set = vec![
            NegLink {
                target: role_a,
                negated: false,
            },
            NegLink {
                target: role_b,
                negated: true,
            },
        ];

        assert!(algo.is_successor_creation_role_merging_subset(&subset, &super_set, &mut ctx));
        assert!(
            !algo.is_successor_creation_role_merging_subset_for_role(role_b, &super_set, &mut ctx)
        );
    }

    #[test]
    fn s08_label_merging_subset_checks_polarity_and_ignores_and_when_requested() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let atom = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(61);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let and_concept = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCAND).set_concept_tag(63);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let atom_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(atom, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let and_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(and_concept, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let subset = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let super_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let subset_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(subset, true);
        let super_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(super_node, true);
        let atom_tag = ctx.ontology_arenas().concept(atom).get_concept_tag();
        let and_tag = ctx.ontology_arenas().concept(and_concept).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(subset_set)
            .concept_des_dep_hash
            .insert(
                atom_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: atom_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(subset_set)
            .concept_des_dep_hash
            .insert(
                and_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: and_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(subset_set)
            .concept_count = 2;
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(super_set)
            .concept_des_dep_hash
            .insert(
                atom_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: atom_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(super_set)
            .concept_count = 2;

        assert!(algo.is_individual_node_label_merging_subset(subset, super_node, true, &mut ctx));
        assert!(!algo.is_individual_node_label_merging_subset(subset, super_node, false, &mut ctx));
    }

    #[test]
    fn s08_cardinality_mergeable_uses_successor_data_and_node_guards() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let subset_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let super_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let subset_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(subset_node)
                .set_successor_count(1)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };
        let super_data = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(super_node)
                .set_successor_count(1)
                .set_active_count(1);
            ctx.process_context_mut().alloc_sat_succ_data(data)
        };

        assert!(algo.is_individual_successor_link_cardinality_mergeable(
            subset_data,
            super_data,
            &mut ctx
        ));

        ctx.process_context_mut()
            .sat_node_mut(super_node)
            .set_data_value_applied(true);
        assert!(!algo.is_individual_successor_link_cardinality_mergeable(
            subset_data,
            super_data,
            &mut ctx
        ));
        ctx.process_context_mut()
            .sat_node_mut(super_node)
            .set_data_value_applied(false);
        ctx.process_context_mut()
            .sat_succ_data_mut(subset_data)
            .value_nominal_connection = true;
        assert!(!algo.is_individual_successor_link_cardinality_mergeable(
            subset_data,
            super_data,
            &mut ctx
        ));
    }

    #[test]
    fn s08_extended_cardinality_mergeable_requires_symmetric_role_sets() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role_a = RoleId::new(17);
        let role_b = RoleId::new(19);
        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let node1 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let node2 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let data1 = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(node1)
                .set_successor_count(1)
                .set_active_count(1);
            let id = ctx.process_context_mut().alloc_sat_succ_data(data);
            ctx.process_context_mut().sat_succ_push_creation_role(
                id,
                NegLink {
                    target: role_a,
                    negated: false,
                },
            );
            id
        };
        let data2 = {
            let mut data = SaturationSuccessorData::new();
            data.set_successor_individual_node(node2)
                .set_successor_count(1)
                .set_active_count(1);
            let id = ctx.process_context_mut().alloc_sat_succ_data(data);
            for target in [role_a, role_b] {
                ctx.process_context_mut().sat_succ_push_creation_role(
                    id,
                    NegLink {
                        target,
                        negated: false,
                    },
                );
            }
            id
        };

        let mut root_ref = root;
        assert!(
            !algo.is_individual_successor_link_cardinality_extended_mergeable(
                &mut root_ref,
                data1,
                data2,
                &mut ctx
            )
        );

        ctx.process_context_mut().sat_succ_push_creation_role(
            data1,
            NegLink {
                target: role_b,
                negated: false,
            });
        assert!(
            algo.is_individual_successor_link_cardinality_extended_mergeable(
                &mut root_ref,
                data1,
                data2,
                &mut ctx
            )
        );
    }

    #[test]
    fn s08_qualified_successor_count_checks_label_polarity_and_value_nominals() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = RoleId::new(23);
        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(101);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let operand_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(operand, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let neg_operand_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(operand, true);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let matching_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let opposite_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let missing_label_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let value_nominal_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());

        let operand_tag = ctx.ontology_arenas().concept(operand).get_concept_tag();
        let matching_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(matching_node, true);
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(matching_set)
            .concept_des_dep_hash
            .insert(
                operand_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: operand_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(matching_set)
            .concept_count = 1;

        let opposite_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(opposite_node, true);
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(opposite_set)
            .concept_des_dep_hash
            .insert(
                operand_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: neg_operand_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(opposite_set)
            .concept_count = 1;

        let hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(root, true);
        let role_data = ctx
            .process_context_mut()
            .linked_role_successor_data(hash, role, true);
        for (node, count, value_nominal) in [
            (matching_node, 2, false),
            (opposite_node, 3, false),
            (missing_label_node, 5, false),
            (value_nominal_node, 7, true),
        ] {
            let succ_data = {
                let mut data = SaturationSuccessorData::new();
                data.set_successor_individual_node(node)
                    .set_successor_count(count)
                    .set_active_count(1);
                data.value_nominal_connection = value_nominal;
                ctx.process_context_mut().alloc_sat_succ_data(data)
            };
            ctx.process_context_mut()
                .linked_role_sat_succ_data_mut(role_data)
                .get_successor_node_data_map_mut()
                .insert(node.index() as Cint64, succ_data);
        }

        let mut root_ref = root;
        let qualification = [NegLink {
            target: operand,
            negated: false,
        }];
        assert_eq!(
            algo.get_individual_node_qualified_successor_count(
                &mut root_ref,
                role,
                Some(&qualification),
                &mut ctx,
            ),
            9
        );
    }

    #[test]
    fn s08_qualified_successor_count_preserves_null_and_nontrivial_branches() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = RoleId::new(29);
        let and_operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCAND).set_concept_tag(111);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let labelled_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let unlabelled_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(labelled_node, true);

        let hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(root, true);
        let role_data = ctx
            .process_context_mut()
            .linked_role_successor_data(hash, role, true);
        for (node, count) in [(labelled_node, 4), (unlabelled_node, 6)] {
            let succ_data = {
                let mut data = SaturationSuccessorData::new();
                data.set_successor_individual_node(node)
                    .set_successor_count(count)
                    .set_active_count(1);
                ctx.process_context_mut().alloc_sat_succ_data(data)
            };
            ctx.process_context_mut()
                .linked_role_sat_succ_data_mut(role_data)
                .get_successor_node_data_map_mut()
                .insert(node.index() as Cint64, succ_data);
        }

        let mut root_ref = root;
        assert_eq!(
            algo.get_individual_node_qualified_successor_count(
                &mut root_ref,
                role,
                None,
                &mut ctx,
            ),
            4
        );

        let nontrivial_qualification = [NegLink {
            target: and_operand,
            negated: false,
        }];
        assert_eq!(
            algo.get_individual_node_qualified_successor_count(
                &mut root_ref,
                role,
                Some(&nontrivial_qualification),
                &mut ctx,
            ),
            10
        );
    }

    #[test]
    fn s08_label_merging_problematic_detects_opposite_polarity() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let concept = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(121);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let merging_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(concept, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let prop_test_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(concept, true);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let prop_test_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(merging_node, true);
        let prop_test_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(prop_test_node, true);
        let tag = ctx.ontology_arenas().concept(concept).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(merging_set)
            .concept_des_dep_hash
            .insert(
                tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: merging_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(prop_test_set)
            .concept_des_dep_hash
            .insert(
                tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: prop_test_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );

        let mut root_ref = root;
        assert!(algo.is_individual_node_label_merging_problematic(
            &mut root_ref,
            merging_node,
            prop_test_node,
            Vec::new(),
            &mut ctx,
        ));
    }

    #[test]
    fn s08_label_merging_problematic_accepts_same_polarity_prefix() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let concept = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(131);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let merging_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(concept, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let prop_test_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(concept, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let prop_test_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(merging_node, true);
        let prop_test_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(prop_test_node, true);
        let tag = ctx.ontology_arenas().concept(concept).get_concept_tag();
        for (set, descriptor) in [(merging_set, merging_des), (prop_test_set, prop_test_des)] {
            ctx.process_context_mut()
                .reapply_con_sat_label_set_mut(set)
                .concept_des_dep_hash
                .insert(
                    tag,
                    ConceptSaturationDescriptorReapplyData {
                        con_sat_des: descriptor,
                        imp_reapply_con_sat_des:
                            ImplicationReapplyConceptSaturationDescriptorId::NONE,
                    },
                );
        }

        let mut root_ref = root;
        assert!(!algo.is_individual_node_label_merging_problematic(
            &mut root_ref,
            merging_node,
            prop_test_node,
            Vec::new(),
            &mut ctx,
        ));
    }

    #[test]
    fn s08_label_merging_problematic_detects_missing_implication_operand() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let trigger = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(141);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let implication_operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(143);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let implication = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATOM)
                .set_concept_tag(145)
                .add_operand_linker(implication_operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let merging_des = {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(trigger, false);
            ctx.process_context_mut().alloc_con_sat_desc(descriptor)
        };
        let imp_reapply_des = {
            let mut descriptor = ImplicationReapplyConceptSaturationDescriptor::new();
            descriptor.init_implication_reaplly_concept_saturation_descriptor(implication, None);
            ctx.process_context_mut()
                .alloc_imp_reapply_con_sat_desc(descriptor)
        };

        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let prop_test_node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let merging_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(merging_node, true);
        let prop_test_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(prop_test_node, true);
        let trigger_tag = ctx.ontology_arenas().concept(trigger).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(merging_set)
            .concept_des_dep_hash
            .insert(
                trigger_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: merging_des,
                    imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId::NONE,
                },
            );
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(prop_test_set)
            .concept_des_dep_hash
            .insert(
                trigger_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: ConceptSaturationDescriptorId::NONE,
                    imp_reapply_con_sat_des: imp_reapply_des,
                },
            );

        let mut root_ref = root;
        assert!(algo.is_individual_node_label_merging_problematic(
            &mut root_ref,
            merging_node,
            prop_test_node,
            Vec::new(),
            &mut ctx,
        ));
    }

    #[test]
    fn s08_predecessor_merged_extension_marks_copy_dependents_insufficient() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_role = make_role(&mut ctx, 391);
        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let missing_dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let covered_dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));
        ctx.process_context_mut()
            .sat_node_mut(origin)
            .set_individual_id(1)
            .add_copy_depending_individual_node_linker(NegLink {
                target: missing_dep,
                negated: true,
            })
            .add_copy_depending_individual_node_linker(NegLink {
                target: covered_dep,
                negated: true,
            });
        ctx.process_context_mut()
            .sat_node_mut(missing_dep)
            .set_individual_id(2);
        ctx.process_context_mut()
            .sat_node_mut(covered_dep)
            .set_individual_id(3);
        ctx.process_context_mut()
            .sat_node_mut(succ)
            .set_individual_id(4);

        // `origin` itself holds its own active `(inv_role, succ, 1)` link.
        let origin_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(origin, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(
                origin_hash,
                inv_role,
                succ,
                inv_role,
                1,
            );

        // `covered_dep` independently obtained the active `(inv_role, succ, 1)` link.
        let covered_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(covered_dep, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(
                covered_hash,
                inv_role,
                succ,
                inv_role,
                1,
            );

        algo.record_predecessor_merged_extension_on_node(
            origin, inv_role, inv_role, succ, 1, &mut ctx,
        );
        assert!(algo.has_predecessor_merged_extension_link(origin, &ctx));
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);
        assert!(
            ctx.process_context()
                .sat_node(missing_dep)
                .direct_status_flags
                .has_insufficient_flag(),
            "copy-dependent missing the predecessor-merged link must be marked INSUFFICIENT"
        );
        assert!(
            !ctx.process_context()
                .sat_node(covered_dep)
                .direct_status_flags
                .has_insufficient_flag(),
            "copy-dependent already holding active (inv_role, succ, 1) stays sufficient"
        );
        assert!(
            !ctx.process_context()
                .sat_node(origin)
                .direct_status_flags
                .has_insufficient_flag(),
            "origin itself keeps its own extension link and stays sufficient"
        );
    }

    #[test]
    fn s08_try_bump_already_all_resolved_does_not_revive_raw_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = make_role(&mut ctx, 401);
        let filler = atom(&mut ctx, 402);

        let target = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let raw_succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let resolved_succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));
        ctx.process_context_mut()
            .sat_node_mut(target)
            .set_individual_id(1);
        ctx.process_context_mut()
            .sat_node_mut(raw_succ)
            .set_individual_id(3);
        ctx.process_context_mut()
            .sat_node_mut(resolved_succ)
            .set_individual_id(4);
        insert_label(&mut ctx, resolved_succ, filler, false);

        let succ_ext = ctx
            .process_context_mut()
            .sat_node_ext_successor_extension_data(target, true);
        let all_ext = ctx
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, true);
        let lsi = ctx
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(all_ext, raw_succ, true);
        let all_data = ctx
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(lsi, role, true);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(all_data)
            .set_last_resolved_individual_node(resolved_succ)
            .set_last_connected_successor_cardinality(1)
            .add_required_successor_cardinality(1);

        assert_eq!(
            algo.try_bump_already_all_resolved_extension_successor(
                target, role, raw_succ, 1, &mut ctx
            ),
            Some(false)
        );
        assert!(
            !ctx.process_context()
                .sat_successor_all_concept_ext_data(all_data)
                .is_extension_processing_queued(),
            "same cardinality should not spuriously re-queue ALL-extension"
        );
        assert_eq!(
            algo.try_bump_already_all_resolved_extension_successor(
                target, role, raw_succ, 2, &mut ctx
            ),
            Some(true)
        );
        let ext_ref = ctx
            .process_context()
            .sat_successor_all_concept_ext_data(all_data);
        assert_eq!(ext_ref.get_required_successor_cardinality(), 2);
        assert!(ext_ref.is_extension_processing_queued());
        assert!(
            ctx.process_context()
                .sat_node(resolved_succ)
                .get_multiple_cardinality_ancestor_nodes_linker()
                .contains(&target),
            "raising cardinality to 2 must register target on resolved_succ's multi-cardinality ancestors"
        );
    }

    fn make_succ_data(
        ctx: &mut CalculationAlgorithmContextBase,
        node: SatNodeId,
        count: Cint64,
        creation_role: RoleId,
    ) -> SaturationSuccessorDataId {
        let creation_role_linker = ctx.process_context_mut().creation_role_list_from(&[NegLink {
            target: creation_role,
            negated: false,
        }]);
        let mut data = SaturationSuccessorData::new();
        data.set_successor_individual_node(node)
            .set_successor_count(count)
            .set_active_count(1);
        data.creation_role_linker = creation_role_linker;
        ctx.process_context_mut().alloc_sat_succ_data(data)
    }

    fn make_merging_list(
        algo: &mut SaturationTaskHandleAlgorithm,
        ctx: &mut CalculationAlgorithmContextBase,
        items: &[SaturationSuccessorDataId],
    ) -> IndividualSaturationSuccessorLinkDataLinkerId {
        let mut head = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        for &item in items.iter().rev() {
            let linker = algo.create_individual_saturation_successor_link_data_linker(ctx);
            ctx.process_context_mut()
                .indi_sat_succ_link_data_linker_mut(linker)
                .init_successor_link_data_linker(item)
                .set_next(head);
            head = linker;
        }
        head
    }

    #[test]
    fn s08_simply_mergeable_lookahead_checks_rem_test_not_merge_target() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let w = make_role(&mut ctx, 8101);
        let w1 = make_role(&mut ctx, 8103);
        let w2 = make_role(&mut ctx, 8105);
        let e = atom(&mut ctx, 8107);
        let base = atom(&mut ctx, 8109);

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let n_e = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let n_be = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let n_base = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));

        insert_label(&mut ctx, n_e, e, false);
        insert_label(&mut ctx, n_be, base, false);
        insert_label(&mut ctx, n_be, e, false);
        insert_label(&mut ctx, n_base, base, false);

        // Exact BLOCKER-1 / OLDER-1 shape:
        // s_e = (E, w1, card=3), s_be = (Base&E, w1, card=1), s_base = (Base, w2, card=1).
        // `s_e` merges into `s_be` (1) but NOT into `s_base`, so only 1 copy can merge.
        let s_e = make_succ_data(&mut ctx, n_e, 3, w1);
        let s_be = make_succ_data(&mut ctx, n_be, 1, w1);
        let s_base = make_succ_data(&mut ctx, n_base, 1, w2);
        let list = make_merging_list(&mut algo, &mut ctx, &[s_e, s_be, s_base]);

        let mut remain = crate::fxhash::FxHashMap::default();
        let mut distint_hash = crate::fxhash::FxHashMap::default();
        let mut distint_set = crate::fxhash::FxHashSet::default();
        let merged = algo.get_successor_link_simply_mergeable_cardinality_count(
            &mut root,
            s_e,
            list,
            &mut remain,
            w,
            3,
            &mut distint_hash,
            &mut distint_set,
            &mut ctx,
        );
        assert_eq!(merged, 1, "s_e (E, w1) must not merge into incompatible s_base (Base, w2)");
    }

    #[test]
    fn s08_simply_mergeable_phase1_propagates_distinctness_constraints() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let w = make_role(&mut ctx, 8201);
        let w1 = make_role(&mut ctx, 8203);
        let w2 = make_role(&mut ctx, 8205);
        let e = atom(&mut ctx, 8207);
        let a = atom(&mut ctx, 8209);
        let b = atom(&mut ctx, 8211);
        let c = atom(&mut ctx, 8213);

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let n_e = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let n_ea = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let n_eb = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));
        let n_eab = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(5));
        let n_c = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(6));

        insert_label(&mut ctx, n_e, e, false);
        insert_label(&mut ctx, n_ea, e, false);
        insert_label(&mut ctx, n_ea, a, false);
        insert_label(&mut ctx, n_eb, e, false);
        insert_label(&mut ctx, n_eb, b, false);
        insert_label(&mut ctx, n_eab, e, false);
        insert_label(&mut ctx, n_eab, a, false);
        insert_label(&mut ctx, n_eab, b, false);
        insert_label(&mut ctx, n_c, c, false);

        // s0=(E,w1,2), s1=(E&A,w1,1), s3=(E&B,w1,1), s2=(E&A&B,w1,1), s4=(C,w2,1).
        // Total found=6, allowed=2. True minimum distinct elements = 3 (2 for s0 + 1 for s4).
        let s0 = make_succ_data(&mut ctx, n_e, 2, w1);
        let s1 = make_succ_data(&mut ctx, n_ea, 1, w1);
        let s3 = make_succ_data(&mut ctx, n_eb, 1, w1);
        let s2 = make_succ_data(&mut ctx, n_eab, 1, w1);
        let s4 = make_succ_data(&mut ctx, n_c, 1, w2);
        let items = [s0, s1, s3, s2, s4];
        let list = make_merging_list(&mut algo, &mut ctx, &items);

        let mut remain = crate::fxhash::FxHashMap::default();
        let mut distint_hash = crate::fxhash::FxHashMap::default();
        let mut distint_set = crate::fxhash::FxHashSet::default();
        let found: Cint64 = 6;
        let allowed: Cint64 = 2;
        let mut total_merged: Cint64 = 0;
        for &item in &items {
            if found - total_merged < allowed {
                break;
            }
            let cnt = ctx.process_context().sat_succ_data(item).get_successor_count();
            let max_req = found - total_merged - (allowed - 1);
            let m = algo.get_successor_link_simply_mergeable_cardinality_count(
                &mut root,
                item,
                list,
                &mut remain,
                w,
                max_req,
                &mut distint_hash,
                &mut distint_set,
                &mut ctx,
            );
            remain.insert(item, cnt - m);
            total_merged += m;
        }
        assert!(
            found - total_merged > allowed,
            "Phase-1 folding s1->s2 must propagate (s2, s3) distinctness so s3 cannot also fold into s2 (found={}, merged={})",
            found,
            total_merged
        );
    }

    #[test]
    fn s08_label_merging_problematic_checks_negated_and_chained_implications() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let a = atom(&mut ctx, 8301);
        let h1 = atom(&mut ctx, 8303);
        let h2 = atom(&mut ctx, 8305);

        // Negated-trigger implication: ¬A -> H2 (head=H2, trigger=(A, negated=false) wants ¬A)
        let impl_neg = {
            let mut c = Concept::new();
            c.set_operator_code(super::super::super::model::op::CCIMPL)
                .set_concept_tag(8307)
                .add_operand_linker(h2, false)
                .add_operand_linker(a, false)
                .set_operand_count(2);
            ctx.ontology_arenas_mut().alloc_concept(c)
        };
        // Opposite-polarity head implication: A -> ¬H1 (head=¬H1, trigger=(A, negated=true) wants +A)
        let impl_opp = {
            let mut c = Concept::new();
            c.set_operator_code(super::super::super::model::op::CCIMPL)
                .set_concept_tag(8309)
                .add_operand_linker(h1, true)
                .add_operand_linker(a, true)
                .set_operand_count(2);
            ctx.ontology_arenas_mut().alloc_concept(c)
        };
        // Already-satisfied first implication in chain: A -> +H1
        let impl_sat = {
            let mut c = Concept::new();
            c.set_operator_code(super::super::super::model::op::CCIMPL)
                .set_concept_tag(8311)
                .add_operand_linker(h1, false)
                .add_operand_linker(a, true)
                .set_operand_count(2);
            ctx.ontology_arenas_mut().alloc_concept(c)
        };

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let merging_neg = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let merging_pos = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let prob = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));

        insert_label(&mut ctx, merging_neg, a, true);
        insert_label(&mut ctx, merging_pos, a, false);
        insert_label(&mut ctx, prob, h1, false);

        // Chain `impl_sat` -> `impl_opp` -> `impl_neg` on tag `a` in `prob`.
        let mut d_neg = ImplicationReapplyConceptSaturationDescriptor::new();
        d_neg.init_implication_reaplly_concept_saturation_descriptor(impl_neg, Some(1));
        let d_neg = ctx.process_context_mut().alloc_imp_reapply_con_sat_desc(d_neg);
        let mut d_opp = ImplicationReapplyConceptSaturationDescriptor::new();
        d_opp
            .init_implication_reaplly_concept_saturation_descriptor(impl_opp, Some(1))
            .set_next(d_neg);
        let d_opp = ctx.process_context_mut().alloc_imp_reapply_con_sat_desc(d_opp);
        let mut d_sat = ImplicationReapplyConceptSaturationDescriptor::new();
        d_sat
            .init_implication_reaplly_concept_saturation_descriptor(impl_sat, Some(1))
            .set_next(d_opp);
        let d_sat = ctx.process_context_mut().alloc_imp_reapply_con_sat_desc(d_sat);

        let prob_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(prob, true);
        let a_tag = ctx.ontology_arenas().concept(a).get_concept_tag();
        ctx.process_context_mut()
            .reapply_con_sat_label_set_mut(prob_set)
            .concept_des_dep_hash
            .insert(
                a_tag,
                ConceptSaturationDescriptorReapplyData {
                    con_sat_des: ConceptSaturationDescriptorId::NONE,
                    imp_reapply_con_sat_des: d_sat,
                },
            );

        assert!(
            algo.is_individual_node_label_merging_problematic(
                &mut root,
                merging_neg,
                prob,
                Vec::new(),
                &mut ctx,
            ),
            "negated trigger ¬A waiting in reapply queue must be flagged problematic"
        );
        assert!(
            algo.is_individual_node_label_merging_problematic(
                &mut root,
                merging_pos,
                prob,
                Vec::new(),
                &mut ctx,
            ),
            "chained opposite-polarity head ¬H1 (when prob carries +H1) must be flagged problematic"
        );
    }

    #[test]
    fn s08_collect_atmost_irrelevant_successor_does_not_set_last_successor() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = make_role(&mut ctx, 8401);
        let qual = atom(&mut ctx, 8403);
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_role(role)
                .set_parameter(1)
                .set_concept_tag(8405)
                .add_operand_linker(qual, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let con_des = {
            let mut d = ConceptSaturationDescriptor::new();
            d.init_concept_saturation_descriptor(atmost, false);
            ctx.process_context_mut().alloc_con_sat_desc(d)
        };

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let irrel = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        insert_label(&mut ctx, irrel, qual, true); // ¬qual => irrelevant

        let succ_data = make_succ_data(&mut ctx, irrel, 1, role);
        let linked_data = {
            let mut data = LinkedRoleSaturationSuccessorData::new();
            data.get_successor_node_data_map_mut()
                .insert(2, succ_data);
            ctx.process_context_mut()
                .alloc_linked_role_sat_succ_data(data)
        };

        let mut merging = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        let mut last_successor = SatNodeId::NONE;
        let mut last_roles = Vec::new();
        let mut min_cardinality = 0;
        let found = algo.collect_atmost_concept_relevant_successors(
            con_des,
            &mut root,
            linked_data,
            &mut merging,
            &mut last_successor,
            &mut last_roles,
            &mut min_cardinality,
            &mut ctx,
        );
        assert_eq!(found, 0);
        assert_eq!(last_successor, SatNodeId::NONE);
    }

    #[test]
    fn s08_label_merging_problematic_flags_shared_atmost_when_role_has_successors() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role_f = make_role(&mut ctx, 8501);
        let atmost = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATMOST)
                .set_role(role_f)
                .set_parameter(1)
                .set_concept_tag(8503);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let node_a = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let node_b = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let succ_e = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));

        // Both candidates carry `<=1 f`; `node_b` already has an active `f`-successor.
        insert_label(&mut ctx, node_a, atmost, false);
        insert_label(&mut ctx, node_b, atmost, false);
        let linked_hash = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(node_b, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(
                linked_hash,
                role_f,
                succ_e,
                role_f,
                1,
            );

        assert!(
            algo.is_individual_node_label_merging_problematic(
                &mut root,
                node_a,
                node_b,
                Vec::new(),
                &mut ctx,
            ),
            "shared <=1 f on both candidates must not bypass Check (2) when prob_testing_succ_node has f-successors"
        );
    }

    #[test]
    fn s08_extended_mergeable_propagates_distinctness_from_retired_to_surviving() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = make_role(&mut ctx, 8601);
        let a = atom(&mut ctx, 8603);
        let b = atom(&mut ctx, 8605);
        let c = atom(&mut ctx, 8607);

        let mut root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let n1 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let n2 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        let n3 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(4));
        insert_label(&mut ctx, n1, a, false);
        insert_label(&mut ctx, n2, b, false);
        insert_label(&mut ctx, n3, c, false);

        let s1 = make_succ_data(&mut ctx, n1, 1, role);
        let s2 = make_succ_data(&mut ctx, n2, 1, role);
        let s3 = make_succ_data(&mut ctx, n3, 1, role);
        let tail = make_merging_list(&mut algo, &mut ctx, &[s2, s3]);

        let mut remain = crate::fxhash::FxHashMap::default();
        let mut distint_hash: crate::fxhash::FxHashMap<
            SaturationSuccessorDataId,
            Vec<SaturationSuccessorDataId>,
        > = crate::fxhash::FxHashMap::default();
        let mut distint_set = crate::fxhash::FxHashSet::default();
        // Record `(s2, s3)` as distinct before merging retired `s2` into surviving `s1`.
        distint_set.insert(SaturationTaskHandleAlgorithm::successor_data_pair(s2, s3));
        distint_hash.entry(s2).or_default().push(s3);
        distint_hash.entry(s3).or_default().push(s2);

        let mut merged_id = SaturationSuccessorDataId::NONE;
        let card = algo.get_successor_link_extended_mergeable_cardinality_count(
            &mut root,
            s1,
            Some(&mut merged_id),
            tail,
            &mut remain,
            role,
            1,
            &mut distint_hash,
            &mut distint_set,
            &mut ctx,
        );
        assert_eq!(card, 1);
        assert_eq!(merged_id, s2);
        assert_eq!(remain.get(&s2), Some(&0));
        assert!(
            distint_set.contains(&SaturationTaskHandleAlgorithm::successor_data_pair(s1, s3)),
            "distinctness (s2, s3) on retired merge_succ_link_data must propagate onto surviving s1"
        );
    }

    #[test]
    fn s08_cardinality_mergeable_rejects_predecessor_merged_extension_node() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = make_role(&mut ctx, 8701);
        let a = atom(&mut ctx, 8703);
        let n_sub = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        let n_sup = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(3));
        insert_label(&mut ctx, n_sub, a, false);
        insert_label(&mut ctx, n_sup, a, false);

        let s_sub = make_succ_data(&mut ctx, n_sub, 1, role);
        let s_sup = make_succ_data(&mut ctx, n_sup, 1, role);
        assert!(algo.is_individual_successor_link_cardinality_mergeable(s_sub, s_sup, &mut ctx));

        algo.record_predecessor_merged_extension_on_node(
            n_sub, role, role, n_sup, 1, &mut ctx,
        );
        assert!(
            !algo.is_individual_successor_link_cardinality_mergeable(s_sub, s_sup, &mut ctx),
            "node carrying structural predecessor-merged extension link must not be cardinality-merged"
        );
    }

    #[test]
    fn s08_verify_pred_merged_rejects_split_witness_and_flagged_cand() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f0 = make_role(&mut ctx, 8801);
        let inv_f1 = make_role(&mut ctx, 8803);
        let inv_q0 = make_role(&mut ctx, 8805);
        let inv_q1 = make_role(&mut ctx, 8807);
        let a = atom(&mut ctx, 8809);
        let p = atom(&mut ctx, 8811);

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(10));
        let split_dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11));
        let flagged_dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(12));
        let ok_dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(13));
        let y = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(14));
        let yp = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(15));
        let ynotp = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(16));
        let yflag = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(17));

        for (n, id) in [
            (origin, 10),
            (split_dep, 11),
            (flagged_dep, 12),
            (ok_dep, 13),
            (y, 14),
            (yp, 15),
            (ynotp, 16),
            (yflag, 17),
        ] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }
        insert_label(&mut ctx, y, a, false);
        insert_label(&mut ctx, yp, a, false);
        insert_label(&mut ctx, yp, p, false);
        insert_label(&mut ctx, ynotp, a, false);
        insert_label(&mut ctx, ynotp, p, true);
        insert_label(&mut ctx, yflag, a, false);
        ctx.process_context_mut()
            .sat_node_mut(yflag)
            .indirect_status_flags
            .flags |= IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT;

        for target in [split_dep, flagged_dep, ok_dep] {
            ctx.process_context_mut()
                .sat_node_mut(origin)
                .add_copy_depending_individual_node_linker(NegLink {
                    target,
                    negated: true,
                });
        }

        // `origin` holds its own active trigger and creation links to `y`.
        let h_origin = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(origin, true);
        for r in [inv_f0, inv_f1, inv_q0, inv_q1] {
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_origin, r, y, r, 1);
        }

        // `split_dep` matches `inv_q0` to `yp` and `inv_q1` to `ynotp` (two distinct
        // witnesses for the same `y`!). Must be rejected.
        let h_split = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(split_dep, true);
        for (r, s) in [(inv_f0, yp), (inv_q0, yp), (inv_f1, ynotp), (inv_q1, ynotp)] {
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_split, r, s, r, 1);
        }

        // `flagged_dep` has a single unique witness `yflag`, but `yflag` is INSUFFICIENT.
        let h_flag = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(flagged_dep, true);
        for r in [inv_f0, inv_f1, inv_q0, inv_q1] {
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_flag, r, yflag, r, 1);
        }

        // `ok_dep` has a single clean unique witness `yp` covering all roles of `y`.
        let h_ok = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(ok_dep, true);
        for r in [inv_f0, inv_f1, inv_q0, inv_q1] {
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_ok, r, yp, r, 1);
        }

        algo.record_predecessor_merged_extension_on_node(origin, inv_f0, inv_q0, y, 1, &mut ctx);
        algo.record_predecessor_merged_extension_on_node(origin, inv_f1, inv_q1, y, 1, &mut ctx);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

        assert!(
            ctx.process_context()
                .sat_node(split_dep)
                .direct_status_flags
                .has_insufficient_flag(),
            "split witnesses (yp vs ynotp) for the same succ_node must mark dep INSUFFICIENT"
        );
        assert!(
            ctx.process_context()
                .sat_node(flagged_dep)
                .direct_status_flags
                .has_insufficient_flag(),
            "insufficient candidate witness must mark dep INSUFFICIENT"
        );
        assert!(
            !ctx.process_context()
                .sat_node(ok_dep)
                .direct_status_flags
                .has_insufficient_flag(),
            "single clean unique witness covering all trigger and creation roles stays sufficient"
        );
    }

    #[test]
    fn s08_dp2_rbox_identity_skip_vs_strict_subrole_upgrade() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role_f = make_role(&mut ctx, 8901);
        let inv_f = make_role(&mut ctx, 8903);
        let role_c = make_role(&mut ctx, 8905);
        let inv_c = make_role(&mut ctx, 8907);
        let role_s = make_role(&mut ctx, 8909);

        ctx.ontology_arenas_mut().role_mut(role_f).set_inverse_role(inv_f);
        ctx.ontology_arenas_mut().role_mut(inv_f).set_inverse_role(role_f);
        ctx.ontology_arenas_mut().role_mut(role_c).set_inverse_role(inv_c);
        ctx.ontology_arenas_mut().role_mut(inv_c).set_inverse_role(role_c);
        // c ⊑ f, s ⊑ inv_c
        ctx.ontology_arenas_mut()
            .role_mut(role_c)
            .add_indirect_super_role_linker(NegLink { target: role_f, negated: false });
        ctx.ontology_arenas_mut()
            .role_mut(inv_c)
            .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });
        ctx.ontology_arenas_mut()
            .role_mut(role_s)
            .add_indirect_super_role_linker(NegLink { target: inv_c, negated: false });
        ctx.ontology_arenas_mut()
            .role_mut(role_s)
            .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });

        let mut indi = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9001));
        let succ = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9002));
        let anc = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9003));
        for (n, id) in [(indi, 9001), (succ, 9002), (anc, 9003)] {
            ctx.process_context_mut()
                .sat_node_mut(n)
                .init_individual_saturation_process_node(id, Id::NONE, Id::NONE);
        }
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(anc, true);

        // `anc` already holds active `(inv_f, indi)` AND a sub-role `(role_s, indi)`
        // that populates `(inv_c, indi)` with creation role `role_s` (a48 MINOR-2 shape).
        let h_anc = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(anc, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_anc, inv_f, indi, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_anc, role_s, indi, role_s, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_anc, inv_c, indi, role_s, 1);

        // Case 1: exact RBox identity `creation_role == role_f` -> no strict role upgrade,
        // so DP-2 skips recording (and debug_assert confirms `(inv_f, indi)` is covered).
        algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role_f,
            succ,
            anc,
            &[NegLink { target: role_f, negated: false }],
            &mut ctx,
        );
        assert!(
            algo.predecessor_merged_extension_records.is_empty(),
            "exact RBox identity (inv_role == inv_creation_role) must not emit redundant DP-3 record"
        );

        // Case 2: strict role upgrade `creation_role == role_c` (`inv_c` not implied by `inv_f`).
        // Even though `anc` already has `(inv_c, indi)` via sub-role `role_s`, DP-2 MUST still
        // record `(anc, inv_f, inv_c, indi, 1)` so DP-3 verifies all copy-dependents of `anc`.
        algo.create_ancestor_successor_merging_extension(
            &mut indi,
            role_f,
            succ,
            anc,
            &[NegLink { target: role_c, negated: false }],
            &mut ctx,
        );
        assert!(
            algo.predecessor_merged_extension_records
                .iter()
                .any(|&(a, r, cr, s, cnt)| a == anc && r == inv_f && cr == inv_c && s == indi && cnt >= 1),
            "strict role upgrade must always record in DP-3 even when anc already has a link via sub-role"
        );
    }

    #[test]
    fn s08_dp3_does_not_skip_already_indirectly_flagged_intermediate_dep() {
        // a48 BLOCKER-1 regression: `mid` already carries non-dependent indirect
        // `INDSATFLAGINSUFFICIENT` (e.g. from an open disjunction), while clean `leaf`
        // is a copy-dependent of `mid`. DP-3 must NOT skip `mid`; it must mark both
        // `mid` and `leaf` with dependent direct `INDSATFLAGINSUFFICIENT`.
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9101);
        let inv_c = make_role(&mut ctx, 9103);

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9110));
        let mid = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9111));
        let leaf = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9112));
        let x = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9113));
        for (n, id) in [(origin, 9110), (mid, 9111), (leaf, 9112), (x, 9113)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }

        // `origin -> mid -> leaf` along copy_depending.
        ctx.process_context_mut()
            .sat_node_mut(origin)
            .add_copy_depending_individual_node_linker(NegLink { target: mid, negated: true });
        ctx.process_context_mut()
            .sat_node_mut(mid)
            .add_copy_depending_individual_node_linker(NegLink { target: leaf, negated: true });

        // `origin` itself covers `(inv_f, x)` and `(inv_c, x)`; `mid` and `leaf` only have `(inv_f, x)`.
        for (node, has_inv_c) in [(origin, true), (mid, false), (leaf, false)] {
            let h = ctx
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(node, true);
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h, inv_f, x, inv_f, 1);
            if has_inv_c {
                ctx.process_context_mut()
                    .linked_role_successor_hash_add_extension_successor(h, inv_c, x, inv_c, 1);
            }
        }

        // Pre-flag `mid` with non-dependent indirect INSUFFICIENT (open disjunction).
        ctx.process_context_mut()
            .sat_node_mut(mid)
            .indirect_status_flags
            .flags |= IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT;

        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, x, 1, &mut ctx);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

        assert!(
            ctx.process_context()
                .sat_node(mid)
                .propagated_direct_status_flags
                .has_insufficient_flag(),
            "mid must receive propagated direct INSUFFICIENT despite pre-existing indirect flag"
        );
        assert!(
            ctx.process_context()
                .sat_node(leaf)
                .direct_status_flags
                .has_insufficient_flag(),
            "leaf behind indirectly-flagged mid must be marked direct INSUFFICIENT"
        );
        assert!(
            !ctx.process_context()
                .sat_node(origin)
                .direct_status_flags
                .has_insufficient_flag(),
            "origin itself is covered and stays sufficient"
        );
    }

    #[test]
    fn s08_dp3_transitive_extra_deps_multi_hop_and_label_subset() {
        // a48 MINOR-3 regression:
        // (A) 2-hop transitive `extra_deps` chain `origin -> mid -> leaf` where `mid` covers
        //     the recorded extension but `leaf` misses it -> `leaf` must be marked INSUFFICIENT.
        // (B) When `records` is empty, `extra_deps` still verifies `L(src) <= L(dep)`.
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9201);
        let inv_c = make_role(&mut ctx, 9203);
        let a = atom(&mut ctx, 9205);

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9210));
        let mid = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9211));
        let leaf = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9212));
        let x = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9213));
        for (n, id) in [(origin, 9210), (mid, 9211), (leaf, 9212), (x, 9213)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
            insert_label(&mut ctx, n, a, false);
        }

        for (node, has_inv_c) in [(origin, true), (mid, true), (leaf, false)] {
            let h = ctx
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(node, true);
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h, inv_f, x, inv_f, 1);
            if has_inv_c {
                ctx.process_context_mut()
                    .linked_role_successor_hash_add_extension_successor(h, inv_c, x, inv_c, 1);
            }
        }

        algo.predecessor_merged_extension_dependents
            .entry(origin)
            .or_default()
            .push(mid);
        algo.predecessor_merged_extension_dependents
            .entry(mid)
            .or_default()
            .push(leaf);
        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, x, 1, &mut ctx);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

        assert!(
            !ctx.process_context().sat_node(mid).direct_status_flags.has_insufficient_flag(),
            "mid covers the recorded link and label"
        );
        assert!(
            ctx.process_context().sat_node(leaf).direct_status_flags.has_insufficient_flag(),
            "2-hop extra_deps leaf missing the link must be marked INSUFFICIENT"
        );

        // Part B: empty `records`, non-empty `extra_deps` with missing label on `dep2`.
        let src2 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9220));
        let dep2 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9221));
        ctx.process_context_mut().sat_node_mut(src2).set_individual_id(9220);
        ctx.process_context_mut().sat_node_mut(dep2).set_individual_id(9221);
        insert_label(&mut ctx, src2, a, false);
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(dep2, true);
        algo.predecessor_merged_extension_dependents
            .entry(src2)
            .or_default()
            .push(dep2);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);
        assert!(
            ctx.process_context().sat_node(dep2).direct_status_flags.has_insufficient_flag(),
            "extra_deps with L(src) !<= L(dep) must mark dep INSUFFICIENT even when records is empty"
        );
    }

    #[test]
    fn s08_dp3_origin_self_check_catches_role_splitting() {
        // a48 OLDER-A regression: `origin` has active `(inv_f, x)` and `(inv_c, x_k)`
        // (from `∀inv_c.K` splitting `inv_c` onto a separate successor `x_k`), while
        // lacking `(inv_c, x)` on `x` itself. Checking `(origin, origin)` catches it.
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9301);
        let inv_c = make_role(&mut ctx, 9303);
        let x_cls = atom(&mut ctx, 9305);
        let k_cls = atom(&mut ctx, 9307);

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9310));
        let x = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9311));
        let x_k = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9312));
        for (n, id) in [(origin, 9310), (x, 9311), (x_k, 9312)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }
        insert_label(&mut ctx, x, x_cls, false);
        insert_label(&mut ctx, x_k, x_cls, false);
        insert_label(&mut ctx, x_k, k_cls, false);

        let h_origin = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(origin, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_origin, inv_f, x, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_origin, inv_c, x_k, inv_c, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_origin, inv_f, x_k, inv_c, 1);

        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, x, 1, &mut ctx);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

        assert!(
            ctx.process_context()
                .sat_node(origin)
                .direct_status_flags
                .has_insufficient_flag(),
            "OLDER-A role-splitting on origin (inv_f->x without inv_c->x) must mark origin INSUFFICIENT"
        );
    }

    #[test]
    fn s08_dp3_universal_competitor_cover_disjoint_vs_uncovered() {
        // a48 MINOR-4 regression: universal competitor cover accepts multiple `inv_f`
        // successors when every competitor `u != w` is either already covered by `inv_c`
        // or provably disjoint from `succ_node` via complementary concepts, and rejects
        // an uncovered non-disjoint competitor.
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9401);
        let inv_c = make_role(&mut ctx, 9403);
        let cls_a = atom(&mut ctx, 9405);
        let cls_b = atom(&mut ctx, 9407);

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9410));
        let dep_disj = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9411));
        let dep_cov = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9412));
        let dep_bad = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9413));
        let y = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9414));
        let u_disj = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9415));
        let u_cov = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9416));
        let u_bad = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(9417));
        for (n, id) in [
            (origin, 9410),
            (dep_disj, 9411),
            (dep_cov, 9412),
            (dep_bad, 9413),
            (y, 9414),
            (u_disj, 9415),
            (u_cov, 9416),
            (u_bad, 9417),
        ] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }
        insert_label(&mut ctx, y, cls_a, false);
        insert_label(&mut ctx, u_disj, cls_a, true); // ¬A disjoint from y (+A)
        insert_label(&mut ctx, u_cov, cls_b, false);
        insert_label(&mut ctx, u_bad, cls_b, false); // compatible with y (+A)

        for dep in [dep_disj, dep_cov, dep_bad] {
            ctx.process_context_mut()
                .sat_node_mut(origin)
                .add_copy_depending_individual_node_linker(NegLink { target: dep, negated: true });
        }

        // `origin` has exact `(inv_f, y)` + `(inv_c, y)`.
        let h_o = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(origin, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_o, inv_f, y, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_o, inv_c, y, inv_c, 1);

        // `dep_disj` has `(inv_f, y) + (inv_c, y)` AND disjoint competitor `(inv_f, u_disj)`.
        let h_d = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(dep_disj, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d, inv_f, y, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d, inv_c, y, inv_c, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u_disj, inv_f, 1);

        // `dep_cov` has `(inv_f, y) + (inv_c, y)` AND covered competitor `(inv_f, u_cov) + (inv_c, u_cov)`.
        let h_c = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(dep_cov, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_c, inv_f, y, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_c, inv_c, y, inv_c, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_c, inv_f, u_cov, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_c, inv_c, u_cov, inv_c, 1);

        // `dep_bad` has `(inv_f, y) + (inv_c, y)` AND non-disjoint uncovered competitor `(inv_f, u_bad)`.
        let h_b = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(dep_bad, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_b, inv_f, y, inv_f, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_b, inv_c, y, inv_c, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_b, inv_f, u_bad, inv_f, 1);

        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, y, 1, &mut ctx);
        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

        assert!(
            !ctx.process_context().sat_node(dep_disj).direct_status_flags.has_insufficient_flag(),
            "provably disjoint competitor must not force false insufficiency"
        );
        assert!(
            !ctx.process_context().sat_node(dep_cov).direct_status_flags.has_insufficient_flag(),
            "covered competitor carrying inv_c must not force false insufficiency"
        );
        assert!(
            ctx.process_context().sat_node(dep_bad).direct_status_flags.has_insufficient_flag(),
            "non-disjoint uncovered competitor must mark dep INSUFFICIENT"
        );
    }

    #[test]
    fn s08_dp3_order_independence_under_shuffle_seeds() {
        // Build a nontrivial multi-hop graph combining copy_depending, extra_deps,
        // a coinductive replacement pair `(y, y_rep)` where `y` itself has records,
        // and a failing descendant propagating backward via `backward_sources`.
        // Run DP-3 under deterministic + 5 shuffled worklist orders and assert
        // bit-identical `(direct_insuff, indirect_insuff)` outcomes on every node.
        let _test_env = crate::test_env::read();
        let run_seed = |seed: Option<u64>| -> Vec<(bool, bool)> {
            let mut algo = SaturationTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let r1 = make_role(&mut ctx, 9501);
            let c1 = make_role(&mut ctx, 9503);
            let r2 = make_role(&mut ctx, 9505);
            let c2 = make_role(&mut ctx, 9507);
            let p_back = make_role(&mut ctx, 9509);
            let a = atom(&mut ctx, 9511);

            let o1 = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9520));
            let dep_chain = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9521));
            let dep_ok = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9522));
            let y = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9523));
            let y_rep = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9524));
            let z = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9525));
            let parent_of_chain = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9526));
            let nodes = [o1, dep_chain, dep_ok, y, y_rep, z, parent_of_chain];
            for (idx, &n) in nodes.iter().enumerate() {
                ctx.process_context_mut().sat_node_mut(n).set_individual_id(9520 + idx as Cint64);
                insert_label(&mut ctx, n, a, false);
            }

            // `o1` has `(r1, c1, y)` covered on `o1`.
            let h_o1 = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(o1, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o1, r1, y, r1, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o1, c1, y, c1, 1);

            // `y` itself has `(r2, c2, z)` covered on `y`.
            let h_y = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(y, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_y, r2, z, r2, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_y, c2, z, c2, 1);

            // `dep_chain` uses replacement `y_rep` for `y`, but `y_rep` misses `c2 -> z`!
            // Coinductively `(y, y_rep)` fails -> `y_rep` marked -> `(o1, dep_chain)` fails ->
            // `dep_chain` marked -> `parent_of_chain` receives indirect flag via backward link.
            let h_dc = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(dep_chain, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_dc, r1, y_rep, r1, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_dc, c1, y_rep, c1, 1);
            let h_yr = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(y_rep, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_yr, r2, z, r2, 1);

            // `dep_ok` directly references exact `y` -> remains sufficient.
            let h_ok = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(dep_ok, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_ok, r1, y, r1, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_ok, c1, y, c1, 1);

            ctx.process_context_mut()
                .sat_node_mut(o1)
                .add_copy_depending_individual_node_linker(NegLink { target: dep_chain, negated: true });
            algo.predecessor_merged_extension_dependents.entry(o1).or_default().push(dep_ok);

            let mut back_link = BackwardSaturationPropagationLink::new();
            back_link.init_backward_propagation_link(parent_of_chain, p_back);
            let back_link_id = ctx.process_context_mut().alloc_backward_sat_prop_link(back_link);
            algo.install_backward_propagation_link(
                parent_of_chain,
                dep_chain,
                p_back,
                back_link_id,
                false,
                false,
                &mut ctx,
            );

            algo.record_predecessor_merged_extension_on_node(o1, r1, c1, y, 1, &mut ctx);
            algo.record_predecessor_merged_extension_on_node(y, r2, c2, z, 1, &mut ctx);
            algo.verify_predecessor_merged_extension_copy_dependents_with_shuffle(seed, &mut ctx);

            nodes
                .iter()
                .map(|&n| {
                    let sn = ctx.process_context().sat_node(n);
                    (
                        sn.direct_status_flags.has_insufficient_flag(),
                        sn.indirect_status_flags.has_insufficient_flag(),
                    )
                })
                .collect()
        };

        let baseline = run_seed(None);
        // Sanity-check exact expected fixpoint:
        // o1=ok, dep_chain=direct+indirect, dep_ok=ok, y=ok, y_rep=direct+indirect, z=ok, parent_of_chain=indirect.
        assert_eq!(
            baseline,
            vec![
                (false, false),
                (true, true),
                (false, false),
                (false, false),
                (true, true),
                (false, false),
                (false, true),
            ]
        );
        for seed in [1u64, 7, 42, 9999, 0xDEAD_BEEF] {
            assert_eq!(
                run_seed(Some(seed)),
                baseline,
                "DP-3 result must be identical under shuffle seed {seed}"
            );
        }
    }

    #[test]
    fn s08_dp4_uniform_cleanliness_guards_and_strict_role_recording() {
        // a48 MINOR-1 regression: DP-4 must enforce all 4 cleanliness checks
        // (!is_abox, !has_nominal_integrated, !has_data_value_applied, !singleton)
        // uniformly on BOTH `source_indi` and `fsucc` (whether equal or distinct),
        // must record strict role obligations when exempting, and must not skip on
        // non-dependent indirect INSUFFICIENT.
        let _test_env = crate::test_env::read();

        enum Case {
            CleanSameNodeStrictRole,
            SameNodeNominal,
            SameNodeDataValue,
            DistinctNodeSingleton,
            IndirectlyFlaggedSourceUncleanFsucc,
        }

        for case in [
            Case::CleanSameNodeStrictRole,
            Case::SameNodeNominal,
            Case::SameNodeDataValue,
            Case::DistinctNodeSingleton,
            Case::IndirectlyFlaggedSourceUncleanFsucc,
        ] {
            let mut algo = SaturationTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let role_f = make_role(&mut ctx, 9601);
            let inv_f = make_role(&mut ctx, 9603);
            let role_c = make_role(&mut ctx, 9605);
            let inv_c = make_role(&mut ctx, 9607);
            ctx.ontology_arenas_mut().role_mut(role_f).set_inverse_role(inv_f);
            ctx.ontology_arenas_mut().role_mut(inv_f).set_inverse_role(role_f);
            ctx.ontology_arenas_mut().role_mut(role_c).set_inverse_role(inv_c);
            ctx.ontology_arenas_mut().role_mut(inv_c).set_inverse_role(role_c);
            ctx.ontology_arenas_mut()
                .role_mut(role_c)
                .add_indirect_super_role_linker(NegLink { target: role_f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });

            let atmost_f = {
                let mut c = Concept::new();
                c.set_operator_code(CCATMOST)
                    .set_role(role_f)
                    .set_parameter(1)
                    .set_concept_tag(9609);
                ctx.ontology_arenas_mut().alloc_concept(c)
            };
            let con_des = {
                let mut d = ConceptSaturationDescriptor::new();
                d.init_concept_saturation_descriptor(atmost_f, false);
                ctx.process_context_mut().alloc_con_sat_desc(d)
            };
            let a = atom(&mut ctx, 9611);

            let mut indi = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(9620));
            let source = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(9621));
            let fsucc = match case {
                Case::DistinctNodeSingleton | Case::IndirectlyFlaggedSourceUncleanFsucc => ctx
                    .process_context_mut()
                    .alloc_sat_node(IndividualSaturationProcessNode::new(9622)),
                _ => source,
            };
            ctx.process_context_mut().sat_node_mut(indi).set_individual_id(9620);
            ctx.process_context_mut().sat_node_mut(source).set_individual_id(9621);
            if fsucc != source {
                ctx.process_context_mut().sat_node_mut(fsucc).set_individual_id(9622);
            }
            insert_label(&mut ctx, source, a, false);
            if fsucc != source {
                insert_label(&mut ctx, fsucc, a, false);
            }

            // `source` has active `(inv_f, indi)` AND `(inv_c, indi)`, and backward link on `indi` for `role_f`.
            let h_src = ctx
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(source, true);
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_src, inv_f, indi, inv_f, 1);
            ctx.process_context_mut()
                .linked_role_successor_hash_add_extension_successor(h_src, inv_c, indi, inv_c, 1);

            let mut back_link = BackwardSaturationPropagationLink::new();
            back_link.init_backward_propagation_link(source, role_f);
            let back_link_id = ctx.process_context_mut().alloc_backward_sat_prop_link(back_link);
            algo.install_backward_propagation_link(
                source,
                indi,
                role_f,
                back_link_id,
                false,
                false,
                &mut ctx,
            );

            match case {
                Case::CleanSameNodeStrictRole => {}
                Case::SameNodeNominal => {
                    ctx.process_context_mut()
                        .sat_node_mut(source)
                        .set_integrated_nominal(super::super::super::model::IndividualId::new(1));
                }
                Case::SameNodeDataValue => {
                    ctx.process_context_mut()
                        .sat_node_mut(source)
                        .set_data_value_applied(true);
                }
                Case::DistinctNodeSingleton => {
                    algo.value_singletons.insert(a);
                    algo.singleton_carriers.insert(fsucc);
                }
                Case::IndirectlyFlaggedSourceUncleanFsucc => {
                    ctx.process_context_mut()
                        .sat_node_mut(source)
                        .indirect_status_flags
                        .flags |= IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT;
                    ctx.process_context_mut()
                        .sat_node_mut(fsucc)
                        .set_data_value_applied(true);
                }
            }

            let restricted = algo.mark_atmost_restricted_ancestors_as_insufficient(
                con_des,
                fsucc,
                &[NegLink { target: role_c, negated: false }],
                &mut indi,
                &mut ctx,
            );
            match case {
                Case::CleanSameNodeStrictRole => {
                    assert!(!restricted, "clean same-node source with covered inv_c may be exempt");
                    assert!(
                        !ctx.process_context().sat_node(source).direct_status_flags.has_insufficient_flag()
                    );
                    assert!(
                        algo.predecessor_merged_extension_records
                            .iter()
                            .any(|&(s, r, cr, i, cnt)| s == source && r == inv_f && cr == inv_c && i == indi && cnt >= 1),
                        "DP-4 exemption with strict role upgrade must record obligation for DP-3"
                    );
                }
                Case::SameNodeNominal
                | Case::SameNodeDataValue
                | Case::DistinctNodeSingleton => {
                    assert!(restricted, "unclean source or fsucc must NOT be exempt in DP-4");
                    assert!(
                        ctx.process_context()
                            .sat_node(source)
                            .direct_status_flags
                            .has_insufficient_flag()
                    );
                }
                Case::IndirectlyFlaggedSourceUncleanFsucc => {
                    assert!(restricted);
                    assert!(
                        ctx.process_context()
                            .sat_node(source)
                            .propagated_direct_status_flags
                            .has_insufficient_flag(),
                        "indirectly flagged source must still promote to dependent direct INSUFFICIENT"
                    );
                }
            }
        }
    }

    #[test]
    fn s08_dp3_case_c_independent_competitor_and_attack5_rejection() {
        // Case (c) universal competitor safety (a48 MINOR-4):
        //  1. Independent neighbor `u` with zero `c1`-successors and `(c2, v)` where
        //     `L(v) <= L(dep)` and `dep` already holds `(inv_c2, u)` -> ACCEPTED.
        //  2. Attack #5: same `u` when `dep` is MISSING `(inv_c2, u)` -> REJECTED.
        //  3. Same `u` when `L(v) !<= L(dep)` -> REJECTED.
        //  4. Same `u` when `u` carries `ObjectHasSelf(c1)` -> REJECTED.
        //  5. Same `u` when `u` has an active `c1`-successor -> REJECTED.
        let _test_env = crate::test_env::read();

        enum SubCase {
            AcceptCleanIndep,
            RejectMissingInvC2,
            RejectVLabelNotSubset,
            RejectSelfEdgeC1,
            RejectActiveC1Succ,
        }

        for sub in [
            SubCase::AcceptCleanIndep,
            SubCase::RejectMissingInvC2,
            SubCase::RejectVLabelNotSubset,
            SubCase::RejectSelfEdgeC1,
            SubCase::RejectActiveC1Succ,
        ] {
            let mut algo = SaturationTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let f = make_role(&mut ctx, 9701);
            let inv_f = make_role(&mut ctx, 9703);
            let c1 = make_role(&mut ctx, 9705);
            let inv_c1 = make_role(&mut ctx, 9707);
            let c2 = make_role(&mut ctx, 9709);
            let inv_c2 = make_role(&mut ctx, 9711);
            for (a, b) in [(f, inv_f), (c1, inv_c1), (c2, inv_c2)] {
                ctx.ontology_arenas_mut().role_mut(a).set_inverse_role(b);
                ctx.ontology_arenas_mut().role_mut(b).set_inverse_role(a);
            }
            for sub_r in [c1, c2] {
                ctx.ontology_arenas_mut()
                    .role_mut(sub_r)
                    .add_indirect_super_role_linker(NegLink { target: f, negated: false });
            }
            for sub_ir in [inv_c1, inv_c2] {
                ctx.ontology_arenas_mut()
                    .role_mut(sub_ir)
                    .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });
            }

            let disp = atom(&mut ctx, 9721);
            let qual = atom(&mut ctx, 9723);
            let bearer = atom(&mut ctx, 9725);
            let extra = atom(&mut ctx, 9727);
            let obs1 = atom(&mut ctx, 9729);
            let obs2 = atom(&mut ctx, 9731);
            // Make `inv_c1` and `inv_c2` genuinely observable with fillers NOT in `u_qual`
            // so Case (d) truth-invariance cannot short-circuit Case (c)'s rejection tests.
            {
                let mut c_all1 = Concept::new();
                c_all1.set_concept_tag(9791);
                c_all1.set_operator_code(CCALL);
                c_all1.set_role(inv_c1);
                c_all1.add_operand_linker(obs1, false);
                c_all1.set_operand_count(1);
                ctx.ontology_arenas_mut().alloc_concept(c_all1);

                let mut c_all2 = Concept::new();
                c_all2.set_concept_tag(9793);
                c_all2.set_operator_code(CCALL);
                c_all2.set_role(inv_c2);
                c_all2.add_operand_linker(obs2, false);
                c_all2.set_operand_count(1);
                ctx.ontology_arenas_mut().alloc_concept(c_all2);
            }

            let origin = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9730));
            let dep = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9731));
            let x_disp = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9732));
            let u_qual = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9733));
            let v_bearer = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9734));
            for (n, id) in [
                (origin, 9730),
                (dep, 9731),
                (x_disp, 9732),
                (u_qual, 9733),
                (v_bearer, 9734),
            ] {
                ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
            }
            insert_label(&mut ctx, origin, bearer, false);
            insert_label(&mut ctx, dep, bearer, false);
            insert_label(&mut ctx, x_disp, disp, false);
            insert_label(&mut ctx, u_qual, qual, false);
            insert_label(&mut ctx, v_bearer, bearer, false);
            if matches!(sub, SubCase::RejectVLabelNotSubset) {
                insert_label(&mut ctx, v_bearer, extra, false);
            }

            ctx.process_context_mut()
                .sat_node_mut(origin)
                .add_copy_depending_individual_node_linker(NegLink { target: dep, negated: true });

            // `origin` has `(inv_f, x_disp)` and `(inv_c1, x_disp)`.
            let h_o = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(origin, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o, inv_f, x_disp, inv_f, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o, inv_c1, x_disp, inv_c1, 1);

            // `dep` has `(inv_f, x_disp)`, `(inv_c1, x_disp)`, and competitor `(inv_f, u_qual)`.
            let h_d = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(dep, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_d, inv_f, x_disp, inv_f, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_d, inv_c1, x_disp, inv_c1, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_d, inv_f, u_qual, inv_f, 1);
            if !matches!(sub, SubCase::RejectMissingInvC2) {
                ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_d, inv_c2, u_qual, inv_c2, 1);
            }

            // `u_qual` has active `(f, v_bearer)` with creation role `c2`.
            let h_u = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(u_qual, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_u, f, v_bearer, c2, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_u, c2, v_bearer, c2, 1);
            if matches!(sub, SubCase::RejectActiveC1Succ) {
                ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_u, c1, v_bearer, c1, 1);
            }
            if matches!(sub, SubCase::RejectSelfEdgeC1) {
                ctx.process_context_mut()
                    .sat_node_add_self_connected_backward_propagation_link(u_qual, c1, u_qual);
            }

            algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c1, x_disp, 1, &mut ctx);
            algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

            let dep_insuff = ctx
                .process_context()
                .sat_node(dep)
                .direct_status_flags
                .has_insufficient_flag();
            match sub {
                SubCase::AcceptCleanIndep => {
                    assert!(!dep_insuff, "clean creation-role-free independent neighbor must be accepted");
                }
                _ => {
                    assert!(dep_insuff, "unsafe Case (c) variant must mark dep INSUFFICIENT");
                }
            }
        }
    }

    #[test]
    fn s08_dp3_fixpoint_inert_upgrade_truth_invariance_and_rejections() {
        // Model-Theoretic Truth-Invariance for Case (d) / Path-1 inert upgrade (a48 MINOR-4):
        // Upgrading `(dep, u)` from `inv_f` to `inv_c` is accepted iff every RBox axiom on
        // `Δ⁺ ∪ Δ⁻` is absent/satisfied, every `CCALL`/`CCIMPLALL` on `Δ⁺` already has its
        // filler in `L(u)`, every `CCSOME` on `Δ⁻` is already positive in `L(u)` (or falsified
        // in `L(dep)`), no forbidden operator (`CCATMOST`, etc.) exists on `Δ⁺ ∪ Δ⁻`, and
        // every `f`-successor `v` of `u` satisfies `L(v) <= L(dep)`.
        let _test_env = crate::test_env::read();

        #[derive(Clone, Copy, Debug)]
        enum Variant {
            AcceptTruthInvariant,
            RejectPosAllFillerMissingOnU,
            RejectNegSomeMissingAndNotFalsified,
            RejectNegSomeNegatedOnU,
            RejectAtmostOnDeltaNeg,
            RejectDisjointRoleOnDeltaPos,
            RejectVLabelNotSubsetDep,
        }

        for variant in [
            Variant::AcceptTruthInvariant,
            Variant::RejectPosAllFillerMissingOnU,
            Variant::RejectNegSomeMissingAndNotFalsified,
            Variant::RejectNegSomeNegatedOnU,
            Variant::RejectAtmostOnDeltaNeg,
            Variant::RejectDisjointRoleOnDeltaPos,
            Variant::RejectVLabelNotSubsetDep,
        ] {
            let mut algo = SaturationTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let f = make_role(&mut ctx, 9801);
            let inv_f = make_role(&mut ctx, 9803);
            let c = make_role(&mut ctx, 9805);
            let inv_c = make_role(&mut ctx, 9807);
            let p_disj = make_role(&mut ctx, 9809);
            ctx.ontology_arenas_mut().role_mut(f).set_inverse_role(inv_f);
            ctx.ontology_arenas_mut().role_mut(inv_f).set_inverse_role(f);
            ctx.ontology_arenas_mut().role_mut(c).set_inverse_role(inv_c);
            ctx.ontology_arenas_mut().role_mut(inv_c).set_inverse_role(c);
            ctx.ontology_arenas_mut()
                .role_mut(inv_c)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c)
                .add_indirect_super_role_linker(NegLink { target: c, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(inv_f)
                .add_indirect_super_role_linker(NegLink { target: f, negated: true });

            let disp = atom(&mut ctx, 9811);
            let bearer = atom(&mut ctx, 9813);
            let extra = atom(&mut ctx, 9815);

            // `CCIMPLALL(inv_c, disp)` on `Δ⁺` (mirroring `ore_ont_12451` BFO_0000107).
            let mut impl_all = Concept::new();
            impl_all.set_concept_tag(9821);
            impl_all.set_operator_code(CCIMPLALL);
            impl_all.set_role(inv_c);
            impl_all.add_operand_linker(disp, false);
            impl_all.set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(impl_all);

            // `CCSOME(c, bearer)` on `Δ⁻`.
            let mut c_some = Concept::new();
            c_some.set_concept_tag(9823);
            c_some.set_operator_code(CCSOME);
            c_some.set_role(c);
            c_some.add_operand_linker(bearer, false);
            c_some.set_operand_count(1);
            let c_some_id = ctx.ontology_arenas_mut().alloc_concept(c_some);

            if matches!(variant, Variant::RejectAtmostOnDeltaNeg) {
                let mut c_atmost = Concept::new();
                c_atmost.set_concept_tag(9825);
                c_atmost.set_operator_code(CCATMOST);
                c_atmost.set_role(c);
                c_atmost.set_parameter(1);
                c_atmost.add_operand_linker(bearer, false);
                c_atmost.set_operand_count(1);
                ctx.ontology_arenas_mut().alloc_concept(c_atmost);
            }
            if matches!(variant, Variant::RejectDisjointRoleOnDeltaPos) {
                ctx.ontology_arenas_mut()
                    .role_mut(inv_c)
                    .disjoint_roles
                    .push(NegLink { target: p_disj, negated: false });
            }

            let origin = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9830));
            let dep = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9831));
            let u = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9832));
            let v = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9833));
            for (n, id) in [(origin, 9830), (dep, 9831), (u, 9832), (v, 9833)] {
                ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
            }
            insert_label(&mut ctx, origin, bearer, false);
            insert_label(&mut ctx, dep, bearer, false);
            insert_label(&mut ctx, v, bearer, false);
            if matches!(variant, Variant::RejectVLabelNotSubsetDep) {
                insert_label(&mut ctx, v, extra, false);
            }
            if !matches!(variant, Variant::RejectPosAllFillerMissingOnU) {
                insert_label(&mut ctx, u, disp, false);
            }
            match variant {
                Variant::RejectNegSomeMissingAndNotFalsified => {
                    // `u` lacks `c_some_id` and `dep` has `+bearer` (not `¬bearer`).
                }
                Variant::RejectNegSomeNegatedOnU => {
                    insert_label(&mut ctx, u, c_some_id, true);
                }
                _ => {
                    insert_label(&mut ctx, u, c_some_id, false);
                }
            }

            ctx.process_context_mut()
                .sat_node_mut(origin)
                .add_copy_depending_individual_node_linker(NegLink { target: dep, negated: true });

            let h_o = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(origin, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o, inv_f, u, inv_f, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_o, inv_c, u, inv_c, 1);

            // `dep` has `(inv_f, u)` only (missing physical `(inv_c, u)`).
            let h_d = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(dep, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, inv_f, 1);

            // `u` has `(f, v)` with creation role `c`.
            let h_u = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(u, true);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_u, f, v, c, 1);
            ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h_u, c, v, c, 1);
            // Advance `h_u`'s examined concept descriptor cursor past `u`'s label head so
            // `u` is non-stale (mirroring `collect_linked_successor_nodes`).
            let u_head = {
                let pc = ctx.process_context();
                let ls = pc.sat_node(u).reapply_con_sat_label_set;
                if ls.is_some() {
                    (
                        pc.reapply_con_sat_label_set(ls)
                            .get_concept_saturation_description_linker(),
                        pc.reapply_con_sat_label_set(ls).lane_set,
                    )
                } else {
                    (ConceptSaturationDescriptorId::NONE, 0)
                }
            };
            ctx.process_context_mut()
                .linked_role_sat_succ_hash_mut(h_u)
                .set_last_examined_concept_descriptor(u_head.0)
                .last_examined_lane_set = u_head.1;

            algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, u, 1, &mut ctx);
            algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);

            let dep_insuff = ctx
                .process_context()
                .sat_node(dep)
                .direct_status_flags
                .has_insufficient_flag();
            match variant {
                Variant::AcceptTruthInvariant => {
                    assert!(
                        !dep_insuff,
                        "truth-invariant inert edge upgrade must spare dep"
                    );
                }
                _ => {
                    assert!(
                        dep_insuff,
                        "variant {:?} must reject inert upgrade and mark dep INSUFFICIENT",
                        variant
                    );
                }
            }
        }
    }

    #[test]
    fn s08_dp8_predecessor_merged_owner_returns_zero_mergeable() {
        // When the owner node carries a predecessor-merged extension link, DP-8
        // (`get_successor_link_simply_mergeable_cardinality_count`) MUST return `0`
        // (zero mergeable cardinality, never `succ_count`), so `s09` retains full
        // cardinality and marks `≤k` insufficient instead of dropping sibling roles.
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9901);
        let inv_c = make_role(&mut ctx, 9903);
        let s = make_role(&mut ctx, 9905);
        ctx.ontology_arenas_mut()
            .role_mut(s)
            .add_indirect_super_role_linker(NegLink { target: inv_c, negated: false });

        let cls_x = atom(&mut ctx, 9911);
        let cls_p = atom(&mut ctx, 9913);

        let mut owner = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9920));
        let x = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9921));
        let xp = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9922));
        for (n, id) in [(owner, 9920), (x, 9921), (xp, 9922)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }
        insert_label(&mut ctx, x, cls_x, false);
        insert_label(&mut ctx, xp, cls_x, false);
        insert_label(&mut ctx, xp, cls_p, false);

        let h = ctx.process_context_mut().sat_node_ext_linked_role_successor_hash(owner, true);
        let sd_x = ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h, inv_c, x, inv_c, 1);
        let sd_xp = ctx.process_context_mut().linked_role_successor_hash_add_extension_successor(h, inv_c, xp, inv_c, 1);

        let l2 = algo.create_individual_saturation_successor_link_data_linker(&mut ctx);
        ctx.process_context_mut().indi_sat_succ_link_data_linker_mut(l2).init_successor_link_data_linker(sd_xp);
        let l1 = algo.create_individual_saturation_successor_link_data_linker(&mut ctx);
        ctx.process_context_mut().indi_sat_succ_link_data_linker_mut(l1).init_successor_link_data_linker(sd_x);
        ctx.process_context_mut().indi_sat_succ_link_data_linker_mut(l1).set_next(l2);

        // Before predecessor-merge flag: `x` (`L(x) <= L(xp)`, `inv_c ∈ Super⁺(s)`) merges (returns 1).
        let mut rem = crate::fxhash::FxHashMap::default();
        let mut dh = crate::fxhash::FxHashMap::default();
        let mut ds = crate::fxhash::FxHashSet::default();
        let before = algo.get_successor_link_simply_mergeable_cardinality_count(
            &mut owner, sd_x, l1, &mut rem, inv_c, 1, &mut dh, &mut ds, &mut ctx,
        );
        assert_eq!(before, 1, "unflagged owner allows simple subset merge of x into xp");

        // After predecessor-merge flag on `owner`: MUST return 0 mergeable (not 1!).
        algo.record_predecessor_merged_extension_on_node(owner, inv_f, inv_c, x, 1, &mut ctx);
        rem.clear();
        dh.clear();
        ds.clear();
        let after = algo.get_successor_link_simply_mergeable_cardinality_count(
            &mut owner, sd_x, l1, &mut rem, inv_c, 1, &mut dh, &mut ds, &mut ctx,
        );
        assert_eq!(after, 0, "predecessor-merged owner must return 0 mergeable cardinality");
    }

    #[test]
    fn s08_dp3_extra_dep_verified_certificate_exact_skip_and_incremental_growth() {
        // a51 BLOCKER-1 regression: verify exact O(1) skip (`kind == 0`), incremental
        // prefix scan (`kind == 1`) on matching/missing/opposite-polarity/ignored-CCAND
        // additions, uncertified fallback (`kind == 2`), and end-to-end DP-3 marking.
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let a = atom(&mut ctx, 9951);
        let b = atom(&mut ctx, 9953);
        let c = atom(&mut ctx, 9955);
        let d = atom(&mut ctx, 9957);
        let and_c = {
            let mut con = Concept::new();
            con.set_operator_code(CCAND).set_concept_tag(9959);
            ctx.ontology_arenas_mut().alloc_concept(con)
        };

        let src = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9960));
        let dep = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9961));
        ctx.process_context_mut().sat_node_mut(src).set_individual_id(9960);
        ctx.process_context_mut().sat_node_mut(dep).set_individual_id(9961);
        insert_label(&mut ctx, src, a, false);
        insert_label(&mut ctx, dep, a, false);
        insert_label(&mut ctx, dep, b, false);
        insert_label(&mut ctx, dep, d, false);

        // Register verified certificate at `src = {a}`, `dep = {a, b, d}`.
        algo.record_predecessor_merged_extension_dep_verified(src, dep, &mut ctx);
        let cert = algo
            .predecessor_merged_extension_dep_verified_src_count
            .get(&(src, dep))
            .copied();
        assert!(cert.is_some());

        // 1. Unchanged `src`: exact O(1) skip (`kind == 0`).
        let (ok0, kind0) = algo.is_extra_dep_label_subset_with_verified(src, dep, cert, &mut ctx);
        assert!(ok0 && kind0 == 0, "unchanged src must take O(1) exact skip");

        // 2. Uncertified edge: falls back to full scan (`kind == 2`).
        let (ok_uncert, kind_uncert) =
            algo.is_extra_dep_label_subset_with_verified(src, dep, None, &mut ctx);
        assert!(ok_uncert && kind_uncert == 2, "uncertified edge must run full scan");

        // 3. `src` grows with `b` (already in `dep`): incremental prefix scan (`kind == 1`, true).
        insert_label(&mut ctx, src, b, false);
        let (ok1, kind1) = algo.is_extra_dep_label_subset_with_verified(src, dep, cert, &mut ctx);
        assert!(ok1 && kind1 == 1, "growth with concept present in dep must pass via prefix scan");

        // 4. `src` grows with ignored positive `CCAND` while `src_count (3) <= dep_count (3)`: still true.
        insert_label(&mut ctx, src, and_c, false);
        let (ok_and, kind_and) =
            algo.is_extra_dep_label_subset_with_verified(src, dep, cert, &mut ctx);
        assert!(ok_and && kind_and == 1, "ignored positive CCAND with count <= dep_count must pass");

        // 5. `src` grows with opposite-polarity `!d` (while `dep` has `+d`, bump `dep` count with `c`).
        insert_label(&mut ctx, dep, c, false);
        let src_opp = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9962));
        ctx.process_context_mut().sat_node_mut(src_opp).set_individual_id(9962);
        insert_label(&mut ctx, src_opp, a, false);
        algo.record_predecessor_merged_extension_dep_verified(src_opp, dep, &mut ctx);
        let cert_opp = algo
            .predecessor_merged_extension_dep_verified_src_count
            .get(&(src_opp, dep))
            .copied();
        insert_label(&mut ctx, src_opp, d, true);
        let (ok_opp, kind_opp) =
            algo.is_extra_dep_label_subset_with_verified(src_opp, dep, cert_opp, &mut ctx);
        assert!(
            !ok_opp && kind_opp == 1,
            "opposite-polarity growth must fail via incremental prefix scan"
        );

        // 6. End-to-end DP-3 marks `dep_miss` when certified `src_miss` later gains `c`,
        //    while sparing `dep_ok` whose certified `src_ok` stayed unchanged.
        let src_ok = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9963));
        let dep_ok = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9964));
        let src_miss = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9965));
        let dep_miss = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9966));
        for (n, id) in [(src_ok, 9963), (dep_ok, 9964), (src_miss, 9965), (dep_miss, 9966)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
            insert_label(&mut ctx, n, a, false);
        }
        algo.predecessor_merged_extension_dependents
            .entry(src_ok)
            .or_default()
            .push(dep_ok);
        algo.record_predecessor_merged_extension_dep_verified(src_ok, dep_ok, &mut ctx);
        algo.predecessor_merged_extension_dependents
            .entry(src_miss)
            .or_default()
            .push(dep_miss);
        algo.record_predecessor_merged_extension_dep_verified(src_miss, dep_miss, &mut ctx);
        // `src_miss` grows AFTER merge certification; `dep_miss` does not receive `c`.
        insert_label(&mut ctx, src_miss, c, false);

        algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);
        assert!(
            !ctx.process_context().sat_node(dep_ok).direct_status_flags.has_insufficient_flag(),
            "unchanged certified extra_dep edge must not mark dep_ok"
        );
        assert!(
            ctx.process_context().sat_node(dep_miss).direct_status_flags.has_insufficient_flag(),
            "post-merge growth on certified src_miss must mark dep_miss INSUFFICIENT"
        );
    }

    #[test]
    fn s08_dp2_and_dp4_flag_flip_marks_reopen_for_critical_recheck() {
        // a51 MINOR-2 regression: flipping `has_predecessor_merged_extension_link`
        // from `false` to `true` via `record_predecessor_merged_extension_on_node`
        // must arm `critical_recheck_needed` when `has_critical_atmost` or
        // `INDSATFLAGCARDINALITYRESTRICTED` holds, even when no new hash links are written.
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let inv_f = make_role(&mut ctx, 9971);
        let inv_c = make_role(&mut ctx, 9973);
        let origin = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9975));
        let x = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9976));
        ctx.process_context_mut().sat_node_mut(origin).set_individual_id(9975);
        ctx.process_context_mut().sat_node_mut(x).set_individual_id(9976);

        algo.has_critical_atmost = true;
        assert!(!algo.critical_recheck_needed);
        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, x, 1, &mut ctx);
        assert!(
            algo.critical_recheck_needed,
            "false -> true flip of has_predecessor_merged_extension_link must arm critical_recheck_needed"
        );

        // Subsequent call on the same node (flag already true) does not re-arm it.
        algo.critical_recheck_needed = false;
        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c, x, 2, &mut ctx);
        assert!(
            !algo.critical_recheck_needed,
            "already-true has_predecessor_merged_extension_link must not spuriously re-arm critical_recheck_needed"
        );

        // Node-level `INDSATFLAGCARDINALITYRESTRICTED` alone also arms reopen on flip.
        let origin2 = ctx.process_context_mut().alloc_sat_node(IndividualSaturationProcessNode::new(9977));
        ctx.process_context_mut().sat_node_mut(origin2).set_individual_id(9977);
        ctx.process_context_mut()
            .sat_node_mut(origin2)
            .direct_status_flags
            .add_flags_code(IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYRESTRICTED);
        algo.has_critical_atmost = false;
        algo.critical_recheck_needed = false;
        algo.record_predecessor_merged_extension_on_node(origin2, inv_f, inv_c, x, 1, &mut ctx);
        assert!(
            algo.critical_recheck_needed,
            "INDSATFLAGCARDINALITYRESTRICTED origin must arm critical_recheck_needed on flag flip"
        );
    }

    #[test]
    fn s08_dp3_isomorphic_subtree_replacement_variants_and_rejections() {
        // Case (e) 1-hop non-dominated isomorphic subtree replacement (ore_ont_3794):
        // verifies acceptance when `u` is subsumed by `chosen`, a direct Case (c)
        // neighbor `w != chosen`, a multi-sub-role bundle, an unrelated at-most
        // restriction on `dep`, or a chain-RHS super-role without non-simple
        // restricted axioms; and verifies fail-closed rejection on every soundness
        // boundary (functional super-role, functional r_w, inv-functional inverse
        // of r_w, at-most flag/label on dep, incomparable creation role on u,
        // uncovered creation role on w's role-successor, non-subset label, mutual
        // dominance cycle, non-simple restricted axioms on chain, multi-role
        // disjoint/asymmetric/chain-LHS roles, backward functional super-role
        // outside `role`, backward `<=0` cardinality, and non-functional `role`).
        let _test_env = crate::test_env::read();

        #[derive(Clone, Copy, Debug)]
        enum Variant {
            AcceptChosenDominatesSupersededSucc,
            AcceptNonChosenDominator,
            AcceptMultiRoleBundle,
            AcceptUnrelatedDepCard,
            AcceptChainRhsSuperRoleInBundle,
            RejectFunctionalSuperRoleOfRw,
            RejectFunctionalRw,
            RejectInvFunctionalInverseOfRw,
            RejectDepHasAtMostFlag,
            RejectDepHasAtMostLabel,
            RejectULabelNotSubsetW,
            RejectIncomparableCreationRoleOnU,
            RejectWUncoveredRoleSuccCr,
            RejectMutualDominanceCycle,
            RejectNonSimpleCardOrFuncOnChain,
            RejectNonSimpleAsymmetricOnChain,
            RejectMultiRoleBundleDisjointTarget,
            RejectMultiRoleBundleAsymmetric,
            RejectMultiRoleBundleChainLhs,
            RejectBackwardFunctionalSuperRoleOutsideRole,
            RejectBackwardAtMostZeroOnRole,
            RejectNonFunctionalRole,
        }

        for variant in [
            Variant::AcceptChosenDominatesSupersededSucc,
            Variant::AcceptNonChosenDominator,
            Variant::AcceptMultiRoleBundle,
            Variant::AcceptUnrelatedDepCard,
            Variant::AcceptChainRhsSuperRoleInBundle,
            Variant::RejectFunctionalSuperRoleOfRw,
            Variant::RejectFunctionalRw,
            Variant::RejectInvFunctionalInverseOfRw,
            Variant::RejectDepHasAtMostFlag,
            Variant::RejectDepHasAtMostLabel,
            Variant::RejectULabelNotSubsetW,
            Variant::RejectIncomparableCreationRoleOnU,
            Variant::RejectWUncoveredRoleSuccCr,
            Variant::RejectMutualDominanceCycle,
            Variant::RejectNonSimpleCardOrFuncOnChain,
            Variant::RejectNonSimpleAsymmetricOnChain,
            Variant::RejectMultiRoleBundleDisjointTarget,
            Variant::RejectMultiRoleBundleAsymmetric,
            Variant::RejectMultiRoleBundleChainLhs,
            Variant::RejectBackwardFunctionalSuperRoleOutsideRole,
            Variant::RejectBackwardAtMostZeroOnRole,
            Variant::RejectNonFunctionalRole,
        ] {
            let mut algo = SaturationTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let f = make_role(&mut ctx, 10001);
            let inv_f = make_role(&mut ctx, 10003);
            let c1 = make_role(&mut ctx, 10005);
            let inv_c1 = make_role(&mut ctx, 10007);
            let c2 = make_role(&mut ctx, 10009);
            let inv_c2 = make_role(&mut ctx, 10011);

            ctx.ontology_arenas_mut().role_mut(f).functional =
                !matches!(variant, Variant::RejectNonFunctionalRole);
            ctx.ontology_arenas_mut().role_mut(c1).functional = true;
            ctx.ontology_arenas_mut().role_mut(c2).functional = true;
            ctx.ontology_arenas_mut().role_mut(inv_f).inv_functional = true;
            ctx.ontology_arenas_mut().role_mut(inv_c1).inv_functional = true;
            ctx.ontology_arenas_mut().role_mut(inv_c2).inv_functional = true;

            ctx.ontology_arenas_mut().role_mut(f).set_inverse_role(inv_f);
            ctx.ontology_arenas_mut().role_mut(inv_f).set_inverse_role(f);
            ctx.ontology_arenas_mut().role_mut(c1).set_inverse_role(inv_c1);
            ctx.ontology_arenas_mut().role_mut(inv_c1).set_inverse_role(c1);
            ctx.ontology_arenas_mut().role_mut(c2).set_inverse_role(inv_c2);
            ctx.ontology_arenas_mut().role_mut(inv_c2).set_inverse_role(c2);

            // Mirror Konclude's symmetric RBox super-role closure on both
            // forward (`f`, `c1`, `c2`) and inverse (`inv_f`, `inv_c1`, `inv_c2`) roles.
            ctx.ontology_arenas_mut()
                .role_mut(f)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(c1)
                .add_indirect_super_role_linker(NegLink { target: f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(c1)
                .add_indirect_super_role_linker(NegLink { target: inv_c1, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(c1)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(c2)
                .add_indirect_super_role_linker(NegLink { target: f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(c2)
                .add_indirect_super_role_linker(NegLink { target: inv_c2, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(c2)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: true });

            ctx.ontology_arenas_mut()
                .role_mut(inv_f)
                .add_indirect_super_role_linker(NegLink { target: f, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c1)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c1)
                .add_indirect_super_role_linker(NegLink { target: c1, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c1)
                .add_indirect_super_role_linker(NegLink { target: f, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c2)
                .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c2)
                .add_indirect_super_role_linker(NegLink { target: c2, negated: true });
            ctx.ontology_arenas_mut()
                .role_mut(inv_c2)
                .add_indirect_super_role_linker(NegLink { target: f, negated: true });

            if matches!(variant, Variant::RejectFunctionalSuperRoleOfRw) {
                ctx.ontology_arenas_mut().role_mut(inv_f).functional = true;
            }
            if matches!(variant, Variant::RejectFunctionalRw) {
                ctx.ontology_arenas_mut().role_mut(inv_c1).functional = true;
            }
            if matches!(variant, Variant::RejectInvFunctionalInverseOfRw) {
                ctx.ontology_arenas_mut().role_mut(c1).inv_functional = true;
            }
            if matches!(
                variant,
                Variant::RejectNonSimpleCardOrFuncOnChain
                    | Variant::RejectNonSimpleAsymmetricOnChain
                    | Variant::AcceptChainRhsSuperRoleInBundle
            ) {
                // Non-functional chain-RHS super-role above `inv_f`/`inv_c1`/`inv_c2`
                // (mirroring OpenGALEN7 `InverseStatusAttribute ⊑ InverseAttribute`):
                // valid OWL 2 DL when no non-simple restricted axiom exists, and
                // rejected when any non-simple role in the ontology carries a
                // functional/cardinality/asymmetric/irreflexive/disjoint axiom.
                let chain_rhs_super = make_role(&mut ctx, 10012);
                ctx.ontology_arenas_mut().role_mut(chain_rhs_super).complexity = true;
                ctx.ontology_arenas_mut()
                    .role_mut(chain_rhs_super)
                    .role_chain_super_sharing_linker
                    .push(RoleChainId::new(0));
                for r in [inv_f, inv_c1, inv_c2] {
                    ctx.ontology_arenas_mut()
                        .role_mut(r)
                        .add_indirect_super_role_linker(NegLink {
                            target: chain_rhs_super,
                            negated: false,
                        });
                }
                if matches!(variant, Variant::RejectNonSimpleCardOrFuncOnChain) {
                    let bad_ns = make_role(&mut ctx, 10013);
                    ctx.ontology_arenas_mut().role_mut(bad_ns).transetive = true;
                    ctx.ontology_arenas_mut().role_mut(bad_ns).functional = true;
                }
                if matches!(variant, Variant::RejectNonSimpleAsymmetricOnChain) {
                    let bad_ns = make_role(&mut ctx, 10013);
                    ctx.ontology_arenas_mut().role_mut(bad_ns).transetive = true;
                    ctx.ontology_arenas_mut().role_mut(bad_ns).asymmetric = true;
                }
            }
            if matches!(variant, Variant::RejectMultiRoleBundleDisjointTarget) {
                // One-sided `disjoint_roles` on an unrelated role targeting `inv_c1`:
                // symmetrized `role_has_disjoint` must reject multi-role bundling.
                let other_r = make_role(&mut ctx, 10015);
                ctx.ontology_arenas_mut()
                    .role_mut(other_r)
                    .disjoint_roles
                    .push(NegLink { target: inv_c1, negated: false });
            }
            if matches!(variant, Variant::RejectMultiRoleBundleAsymmetric) {
                ctx.ontology_arenas_mut().role_mut(inv_c1).asymmetric = true;
            }
            if matches!(variant, Variant::RejectMultiRoleBundleChainLhs) {
                ctx.ontology_arenas_mut()
                    .role_mut(inv_c1)
                    .role_chain_sub_sharing_linker
                    .push(RoleChainId::new(0));
            }
            if matches!(variant, Variant::RejectBackwardFunctionalSuperRoleOutsideRole) {
                // `inv_c1` has a negated functional super-role `g` that is NOT a
                // sub-role of `f`: duplicating `(dep, inv_c1, w)` could conflict
                // with `w`'s own `g`-successors not inspected in `w_role_succs`.
                let g = make_role(&mut ctx, 10017);
                ctx.ontology_arenas_mut().role_mut(g).functional = true;
                ctx.ontology_arenas_mut()
                    .role_mut(inv_c1)
                    .add_indirect_super_role_linker(NegLink { target: g, negated: true });
            }
            if matches!(variant, Variant::RejectBackwardAtMostZeroOnRole) {
                let mut c_zero = Concept::new();
                c_zero.set_concept_tag(10045);
                c_zero.set_operator_code(CCATMOST);
                c_zero.set_role(f);
                c_zero.set_parameter(0);
                ctx.ontology_arenas_mut().alloc_concept(c_zero);
            }

            let bearer = atom(&mut ctx, 10021);
            let status_a = atom(&mut ctx, 10023);
            let status_b = atom(&mut ctx, 10025);
            let extra = atom(&mut ctx, 10027);
            let other = atom(&mut ctx, 10029);

            let dep = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(10030));
            let u = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(10031));
            let w = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(10032));
            let chosen2 = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(10033));
            let succ2 = ctx
                .process_context_mut()
                .alloc_sat_node(IndividualSaturationProcessNode::new(10034));
            for (n, id) in [
                (dep, 10030),
                (u, 10031),
                (w, 10032),
                (chosen2, 10033),
                (succ2, 10034),
            ] {
                ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
            }
            insert_label(&mut ctx, dep, bearer, false);
            insert_label(&mut ctx, u, status_a, false);
            insert_label(&mut ctx, w, status_a, false);
            insert_label(&mut ctx, w, status_b, false);
            insert_label(&mut ctx, succ2, other, false);
            insert_label(&mut ctx, chosen2, other, false);
            if matches!(variant, Variant::RejectULabelNotSubsetW) {
                insert_label(&mut ctx, u, extra, false);
            }
            if matches!(variant, Variant::RejectDepHasAtMostFlag) {
                ctx.process_context_mut()
                    .sat_node_mut(dep)
                    .direct_status_flags
                    .add_flags_code(
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYRESTRICTED,
                    );
            }
            if matches!(variant, Variant::RejectDepHasAtMostLabel) {
                let mut c_am = Concept::new();
                c_am.set_concept_tag(10041);
                c_am.set_operator_code(CCATMOST);
                c_am.set_role(inv_f);
                c_am.set_parameter(1);
                let c_am_id = ctx.ontology_arenas_mut().alloc_concept(c_am);
                insert_label(&mut ctx, dep, c_am_id, false);
            }
            if matches!(variant, Variant::AcceptUnrelatedDepCard) {
                let unrelated_r = make_role(&mut ctx, 10019);
                let mut c_am = Concept::new();
                c_am.set_concept_tag(10043);
                c_am.set_operator_code(CCATMOST);
                c_am.set_role(unrelated_r);
                c_am.set_parameter(1);
                let c_am_id = ctx.ontology_arenas_mut().alloc_concept(c_am);
                insert_label(&mut ctx, dep, c_am_id, false);
            }

            let h_d = ctx
                .process_context_mut()
                .sat_node_ext_linked_role_successor_hash(dep, true);

            let mark_non_stale = |ctx: &mut CalculationAlgorithmContextBase,
                                  n: SatNodeId,
                                  h: LinkedRoleSaturationSuccessorHashId| {
                let head = {
                    let pc = ctx.process_context();
                    let ls = pc.sat_node(n).reapply_con_sat_label_set;
                    if ls.is_some() {
                        (
                            pc.reapply_con_sat_label_set(ls)
                                .get_concept_saturation_description_linker(),
                            pc.reapply_con_sat_label_set(ls).lane_set,
                        )
                    } else {
                        (ConceptSaturationDescriptorId::NONE, 0)
                    }
                };
                ctx.process_context_mut()
                    .linked_role_sat_succ_hash_mut(h)
                    .set_last_examined_concept_descriptor(head.0)
                    .last_examined_lane_set = head.1;
            };

            match variant {
                Variant::AcceptMultiRoleBundle
                | Variant::AcceptChainRhsSuperRoleInBundle
                | Variant::RejectMultiRoleBundleDisjointTarget
                | Variant::RejectMultiRoleBundleAsymmetric
                | Variant::RejectMultiRoleBundleChainLhs => {
                    // `w` has BOTH `c1` and `c2` as active creation roles on `(w, f, dep)`,
                    // so neither single role covers `w_inv_c_primes = [inv_c1, inv_c2]` alone;
                    // only the multi-role bundle `[inv_c1, inv_c2]` covers both simultaneously.
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, inv_f, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, w, inv_c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, w, inv_c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c1, w, inv_c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c2, w, inv_c2, 1);
                    let h_w = ctx
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(w, true);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, f, dep, c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, f, dep, c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, c1, dep, c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, c2, dep, c2, 1);
                    mark_non_stale(&mut ctx, dep, h_d);
                    mark_non_stale(&mut ctx, w, h_w);
                    algo.record_predecessor_merged_extension_on_node(
                        dep, inv_f, inv_c1, u, 1, &mut ctx,
                    );
                }
                Variant::AcceptNonChosenDominator => {
                    // Record on `dep`: `(inv_f, inv_c2, succ2)` witnessed by `chosen2`.
                    // Active superseded `(inv_f, u)` (with `u --(f/c1)--> dep`) is
                    // dominated by non-chosen `(inv_f, w) + (inv_c1, w)` (also `w --(f/c1)--> dep`).
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, chosen2, inv_c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c2, chosen2, inv_c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, inv_f, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, w, inv_c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c1, w, inv_c1, 1);
                    let h_u = ctx
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(u, true);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_u, f, dep, c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_u, c1, dep, c1, 1);
                    let h_w = ctx
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(w, true);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, f, dep, c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, c1, dep, c1, 1);
                    mark_non_stale(&mut ctx, dep, h_d);
                    mark_non_stale(&mut ctx, u, h_u);
                    mark_non_stale(&mut ctx, w, h_w);
                    algo.record_predecessor_merged_extension_on_node(
                        dep, inv_f, inv_c2, succ2, 1, &mut ctx,
                    );
                }
                Variant::RejectMutualDominanceCycle => {
                    // Two distinct equal-label competitors `u1`, `u2` both under `inv_f`,
                    // both with active `c2`-successor `dep` (so neither passes Case (c)
                    // directly for `inv_c2`), alongside witness `chosen2`. Neither may
                    // dominate the other in a cycle.
                    let u2_fresh = ctx
                        .process_context_mut()
                        .alloc_sat_node(IndividualSaturationProcessNode::new(10035));
                    ctx.process_context_mut().sat_node_mut(u2_fresh).set_individual_id(10035);
                    insert_label(&mut ctx, u2_fresh, status_a, false);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, chosen2, inv_c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c2, chosen2, inv_c2, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, inv_f, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u2_fresh, inv_f, 1);
                    for comp in [u, u2_fresh] {
                        let hc = ctx
                            .process_context_mut()
                            .sat_node_ext_linked_role_successor_hash(comp, true);
                        ctx.process_context_mut()
                            .linked_role_successor_hash_add_extension_successor(hc, f, dep, c2, 1);
                        ctx.process_context_mut()
                            .linked_role_successor_hash_add_extension_successor(hc, c2, dep, c2, 1);
                        mark_non_stale(&mut ctx, comp, hc);
                    }
                    mark_non_stale(&mut ctx, dep, h_d);
                    algo.record_predecessor_merged_extension_on_node(
                        dep, inv_f, inv_c2, succ2, 1, &mut ctx,
                    );
                }
                _ => {
                    // Record on `dep`: `(inv_f, inv_c1, u)` replaced by `chosen = w`
                    // (after s06 ALL-resolution deactivated `inv_c1` on `u` while
                    // leaving `u` active under `inv_f`).
                    let u_cr = if matches!(variant, Variant::RejectIncomparableCreationRoleOnU) {
                        inv_c2
                    } else {
                        inv_f
                    };
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, u_cr, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_f, w, inv_c1, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_d, inv_c1, w, inv_c1, 1);
                    let h_w = ctx
                        .process_context_mut()
                        .sat_node_ext_linked_role_successor_hash(w, true);
                    let w_cr = if matches!(variant, Variant::RejectWUncoveredRoleSuccCr) {
                        c2
                    } else {
                        c1
                    };
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, f, dep, w_cr, 1);
                    ctx.process_context_mut()
                        .linked_role_successor_hash_add_extension_successor(h_w, w_cr, dep, w_cr, 1);
                    mark_non_stale(&mut ctx, dep, h_d);
                    mark_non_stale(&mut ctx, w, h_w);
                    algo.record_predecessor_merged_extension_on_node(
                        dep, inv_f, inv_c1, u, 1, &mut ctx,
                    );
                }
            }

            algo.verify_predecessor_merged_extension_copy_dependents(&mut ctx);
            let dep_insuff = ctx
                .process_context()
                .sat_node(dep)
                .direct_status_flags
                .has_insufficient_flag();
            match variant {
                Variant::AcceptChosenDominatesSupersededSucc
                | Variant::AcceptNonChosenDominator
                | Variant::AcceptMultiRoleBundle
                | Variant::AcceptUnrelatedDepCard
                | Variant::AcceptChainRhsSuperRoleInBundle => {
                    assert!(
                        !dep_insuff,
                        "variant {:?} must accept 1-hop isomorphic subtree replacement",
                        variant
                    );
                }
                _ => {
                    assert!(
                        dep_insuff,
                        "variant {:?} must reject Case (e) and mark dep INSUFFICIENT",
                        variant
                    );
                }
            }
        }
    }

    #[test]
    fn s08_repair_missing_predecessor_merge_backward_links_installs_and_is_idempotent() {
        // Exercises `repair_missing_predecessor_merge_backward_links`:
        // 1. Copy-dependent `dep` (`rm=2`) of predecessor-merged `origin` has an
        //    active `(inv_f, u)` edge without `(inv_c1, u)`, while `u` has an
        //    active `(f, v)` edge with creation role `c1` and lacks
        //    `BackwardSaturationPropagationLink(dep, f)`. Repair installs the
        //    missing backlink and returns `true`.
        // 2. Once `(inv_c1, u)` is active on `dep`, repair is a no-op (`false`).
        // 3. When `(dep, inv_c1, u)` is already ALL-resolved to `w != u`, repair
        //    does not install redundant links and returns `false`.
        let _test_env = crate::test_env::read();

        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let f = make_role(&mut ctx, 11001);
        let inv_f = make_role(&mut ctx, 11003);
        let c1 = make_role(&mut ctx, 11005);
        let inv_c1 = make_role(&mut ctx, 11007);
        ctx.ontology_arenas_mut().role_mut(f).functional = true;
        ctx.ontology_arenas_mut().role_mut(c1).functional = true;
        ctx.ontology_arenas_mut().role_mut(inv_f).inv_functional = true;
        ctx.ontology_arenas_mut().role_mut(inv_c1).inv_functional = true;
        ctx.ontology_arenas_mut().role_mut(f).set_inverse_role(inv_f);
        ctx.ontology_arenas_mut().role_mut(inv_f).set_inverse_role(f);
        ctx.ontology_arenas_mut().role_mut(c1).set_inverse_role(inv_c1);
        ctx.ontology_arenas_mut().role_mut(inv_c1).set_inverse_role(c1);
        ctx.ontology_arenas_mut()
            .role_mut(c1)
            .add_indirect_super_role_linker(NegLink { target: f, negated: false });
        ctx.ontology_arenas_mut()
            .role_mut(inv_c1)
            .add_indirect_super_role_linker(NegLink { target: inv_f, negated: false });

        let origin = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11010));
        let dep = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11011));
        let u = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11012));
        let v = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11013));
        let w = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11014));
        for (n, id) in [(origin, 11010), (dep, 11011), (u, 11012), (v, 11013), (w, 11014)] {
            ctx.process_context_mut().sat_node_mut(n).set_individual_id(id);
        }
        ctx.process_context_mut().sat_node_mut(dep).set_reference_mode(2);
        ctx.process_context_mut()
            .sat_node_mut(origin)
            .add_copy_depending_individual_node_linker(NegLink {
                target: dep,
                negated: false,
            });

        let h_d = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(dep, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d, inv_f, u, inv_f, 1);
        let h_u = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(u, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_u, f, v, c1, 1);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_u, c1, v, c1, 1);

        algo.record_predecessor_merged_extension_on_node(origin, inv_f, inv_c1, u, 1, &mut ctx);

        let mut rechecked = crate::fxhash::FxHashSet::default();
        assert!(
            algo.repair_missing_predecessor_merge_backward_links(&mut rechecked, &mut ctx),
            "expected repair to install missing BackwardSaturationPropagationLink(dep, f) on u"
        );
        let back_hash = ctx
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(u, false);
        assert!(back_hash.is_some(), "u must have backward propagation hash after repair");
        let mut found_link = false;
        let mut link_it = ctx
            .process_context()
            .role_backward_sat_prop_hash(back_hash)
            .get_role_backward_propagation_data_hash()
            .get(&f)
            .map(|d| d.link_linker)
            .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
        while link_it.is_some() {
            let link = ctx.process_context().backward_sat_prop_link(link_it);
            if link.source_individual == dep {
                found_link = true;
                break;
            }
            link_it = link.next;
        }
        assert!(
            found_link,
            "repair must install BackwardSaturationPropagationLink(dep, f) on u"
        );

        // Once `(inv_c1, u)` is active on `dep`, repair becomes a no-op.
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d, inv_c1, u, inv_c1, 1);
        assert!(
            !algo.repair_missing_predecessor_merge_backward_links(&mut rechecked, &mut ctx),
            "repair must be a no-op when (inv_c1, u) is already active on dep"
        );

        // Separate copy-dependent `dep2` whose `(dep2, inv_c1, u)` is already
        // ALL-resolved to `w != u` must be skipped without installing a link.
        let dep2 = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(11015));
        ctx.process_context_mut().sat_node_mut(dep2).set_individual_id(11015);
        ctx.process_context_mut().sat_node_mut(dep2).set_reference_mode(2);
        ctx.process_context_mut()
            .sat_node_mut(origin)
            .add_copy_depending_individual_node_linker(NegLink {
                target: dep2,
                negated: false,
            });
        let h_d2 = ctx
            .process_context_mut()
            .sat_node_ext_linked_role_successor_hash(dep2, true);
        ctx.process_context_mut()
            .linked_role_successor_hash_add_extension_successor(h_d2, inv_f, u, inv_f, 1);
        let succ_ext = ctx
            .process_context_mut()
            .sat_node_ext_successor_extension_data(dep2, true);
        let all_ext = ctx
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, true);
        let indi_all_ext = ctx
            .process_context_mut()
            .sat_all_linked_successor_individual_concepts_extension_data(all_ext, u, true);
        let role_all_ext = ctx
            .process_context_mut()
            .sat_role_successor_all_concept_extension_data(indi_all_ext, inv_c1, true);
        ctx.process_context_mut()
            .sat_successor_all_concept_ext_data_mut(role_all_ext)
            .set_last_resolved_individual_node(w)
            .add_required_successor_cardinality(1);

        assert!(
            !algo.repair_missing_predecessor_merge_backward_links(&mut rechecked, &mut ctx),
            "repair must skip already-ALL-resolved (dep2, inv_c1, u) -> w"
        );
    }

}
