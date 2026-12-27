//! `saturation::s09` — Critical-concept / insufficiency detection + disjunct
//! common-concept extraction (port unit #9 of 12).
//!
//! Faithful port of groups **H** (critical-concept / insufficiency markers) and
//! **I** (disjunct-common-concept over-approximation extraction) of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp`
//! (manifest `03-saturation-calc.md`, PU-SAT-9). The exact `.cpp` definition
//! ranges ported here:
//!
//!   group H — critical-concept detection / insufficiency:
//!   * `hasNextCriticalConcepts`                       (cpp 838–847),
//!   * `checkNextCriticalConcepts`                     (cpp 850–870),
//!   * `checkCriticalIndividuals`                      (cpp 872–906),
//!   * `addCriticalORConceptTestedForDependentNodes`   (cpp 2933–2981),
//!   * `addCriticalConceptForDependentNodes`           (cpp 2985–2998),
//!   * `checkCriticalConceptsForNode`                  (cpp 3002–3189),
//!   * `addCriticalConceptDescriptor`                  (cpp 3386–3406),
//!   * `testInsufficientALLConcepts`                   (cpp 3412–3458),
//!   * `isCriticalALLConceptDescriptorInsufficient`    (cpp 3462–3578),
//!   * `isCriticalORConceptDescriptorInsufficient`     (cpp 3582–3602),
//!   * `isCriticalEQCANDConceptDescriptorProblematic`  (cpp 3606–3622),
//!   * `isCriticalATMOSTConceptDescriptorInsufficient` (cpp 3625–3770),
//!   * `isCriticalNOMINALConceptDescriptorInsufficient`(cpp 4843–4873),
//!   * `isCriticalVALUEConceptDescriptorInsufficient`  (cpp 4876–4933),
//!
//!   group I — disjunct common-concept extraction:
//!   * `updateExtractDisjunctCommonConcept`            (cpp 4936–4965),
//!   * `initializeExtractDisjunctCommonConcept`        (cpp 4970–5005),
//!   * `addDisjunctCommonConceptExtractionToProcessingQueue` (cpp 5009–5018).
//!
//! (The cpp interleaves group-F successor-collection helpers — `collectLinkedSuccessorNodes`
//! 3194, `addLinkedSuccessorNodeForRoleAssertion` 3234, `addLinkedSuccessorNodeForConcept`
//! 3250 — between these definitions; those belong to PU-SAT-7 and are NOT ported here,
//! only called as siblings.)
//!
//! KONCLUDE-PORT-NOTE[ownership]: each method is a member of
//! `CCalculationTableauApproximationSaturationTaskHandleAlgorithm` ⇒ `&mut self`.
//! Per the port-wide context convention the shared
//! `CCalculationAlgorithmContextBase*` is threaded explicitly as a trailing
//! `calc_alg_context: &mut CalculationAlgorithmContextBase` (the C++ methods take
//! it directly). The in/out node references `CIndividualSaturationProcessNode*&`
//! become `&mut SatNodeId` (an arena id into the per-test `sat_nodes` pool); plain
//! `CIndividualSaturationProcessNode*` value out-params (the ATMOST
//! `functionallyRestrictedSuccessorNode`) likewise `&mut SatNodeId`. The C++
//! `bool& ancestorPossiblyCriticalFlag` becomes `&mut bool`. Sibling
//! `apply*`/`update*`/`mark*`/pool/queue/resolve methods land in the other
//! `s01..s12` units and are called as `self.x(...)`.
//!
//! KONCLUDE-PORT-NOTE[api]: this whole family is the saturation *analysis* layer —
//! almost every line dereferences a not-yet-ported satellite:
//!   * `CConceptSaturationDescriptor*` (the per-concept saturation descriptor,
//!     `process::stubs::ConceptSaturationDescriptorId`) — its `getConcept()` /
//!     `isNegated()` and the `CConcept` operand/role/parameter/nominal accessors;
//!   * `CReapplyConceptSaturationLabelSet*` (the node saturated label) and its
//!     `containsConcept` / descriptor-linker iteration;
//!   * the `CCriticalSaturationConceptTypeQueues` / `CCriticalSaturationConceptQueue`
//!     per-node critical-concept worklists, the `CCriticalIndividualNodeProcessingQueue`,
//!     and the `CCriticalIndividualNodeConceptTestSet` tested-pair set;
//!   * the `CLinkedRoleSaturationSuccessorHash` / `CLinkedRoleSaturationSuccessorData`
//!     successor hashes and the `CRoleBackwardSaturationPropagationHash`;
//!   * the `CSaturationDisjunctCommonConceptExtractionData` extraction satellite
//!     (group I), its count-hash and extraction-linker chains.
//! None are concrete arena types yet (they are `process::stubs` markers, or opaque
//! `Cint64` handles on the sat-node). Control flow is transcribed faithfully with
//! every unported satellite deref flagged inline `// W4-DEFER[api]` and the C++
//! preserved; the genuinely-resolvable leaves (the `self.*` sibling critical /
//! status-flag / queue calls, the sat-node scalar getters, the `conf_*` member
//! gates, the databox queue getter) are emitted as real code. No logic is dropped;
//! the per-queue / per-descriptor iterations that cannot be materialised without
//! their satellite types fall through to the C++ default return.
//!
//! KONCLUDE-PORT-NOTE[api]: the `CCriticalSaturationConceptTypeQueues::CRITICALSATURATIONCONCEPTQUEUETYPE`
//! discriminants (`CCT_FORALL` / `CCT_ATMOST` / `CCT_VALUE` / `CCT_NOMINAL` /
//! `CCT_DISJUNCTION` / `CCT_EQCANDIDATE`) and the `INDSATFLAG*` status masks are
//! pending associated constants (see the sibling `s03`–`s05` units that already
//! reference the masks); modelled here as opaque `Cint64` pass-through tags until
//! `CCriticalSaturationConceptTypeQueues` / the status-flag mask unit land.

#![allow(dead_code)]
#![allow(unused_variables)]
#![allow(unused_mut)]

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::model::substrate::{Cint64, INVALID};
use super::super::model::{ConceptId, NegLink, RoleId};
use super::super::process::sat_node::{
    IndividualSaturationProcessNode, IndividualSaturationProcessNodeStatusFlags,
};
use super::super::process::sat_queue::{
    CriticalIndividualNodeConceptTestSetId, CriticalSaturationConceptQueueType,
};
use super::super::process::stubs::{
    ConceptSaturationDescriptorId, ConceptSaturationProcessLinkerId,
};
use super::super::process::context::ProcessContext;
use super::super::process::SatNodeId;
use super::satellites::{
    IndividualSaturationSuccessorLinkDataLinkerId, SaturationDisjunctExtractionLinker,
    SaturationModificationProcessUpdateType, SaturationSuccessorDataId,
};
use crate::fxhash::{FxHashMap as HashMap, FxHashSet as HashSet};

fn native_nominal_prefix_is_insufficient(
    prefixes: Option<&HashMap<Cint64, Vec<(ConceptId, bool)>>>,
    nominal_id: Cint64,
    saturated: Option<&HashSet<(ConceptId, bool)>>,
) -> bool {
    let Some(prefix) = prefixes.and_then(|prefixes| prefixes.get(&nominal_id)) else {
        return true;
    };
    if prefix.is_empty() {
        return false;
    }
    let Some(saturated) = saturated else {
        return true;
    };
    prefix.iter().any(|literal| !saturated.contains(literal))
}

// ---------------------------------------------------------------------------
// W4-DEFER[api]: pending `CCriticalSaturationConceptTypeQueues::CRITICALSATURATIONCONCEPTQUEUETYPE`
// discriminants — carried as opaque pass-through tags (the queue-type machinery
// they select is itself deferred). Real values resolve when the queue class lands.
// ---------------------------------------------------------------------------
const CCT_FORALL: Cint64 = 0;
const CCT_ATMOST: Cint64 = 1;
const CCT_DISJUNCTION: Cint64 = 2;
const CCT_EQCANDIDATE: Cint64 = 3;
const CCT_VALUE: Cint64 = 4;
const CCT_NOMINAL: Cint64 = 5;

fn sat_common_debug_matches(
    concept: ConceptId,
    calc_alg_context: &CalculationAlgorithmContextBase,
) -> bool {
    let requested = super::sat_common_debug_operands();
    let debug_tag = super::sat_common_debug_tag();
    if debug_tag.is_none() && requested.is_empty() {
        return false;
    }
    let tag = calc_alg_context
        .ontology_arenas()
        .concept(concept)
        .get_concept_tag();
    if debug_tag == Some(tag) {
        return true;
    }
    let operand_tags: std::collections::BTreeSet<Cint64> = calc_alg_context
        .ontology_arenas()
        .concept(concept)
        .get_operand_list()
        .iter()
        .map(|operand| {
            calc_alg_context
                .ontology_arenas()
                .concept(operand.target)
                .get_concept_tag()
        })
        .collect();
    !requested.is_empty() && requested == &operand_tags
}

impl super::algorithm::SaturationTaskHandleAlgorithm {
    // =======================================================================
    // Group H — main loop predicates / drivers (cpp 838–906)
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::hasNextCriticalConcepts`
    /// (cpp 838–847).
    pub fn has_next_critical_concepts(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // CProcessingDataBox* procDataBox = calcAlgContext->getUsedProcessingDataBox();
        // CCriticalIndividualNodeProcessingQueue* critIndNodeProcQueue =
        //     procDataBox->getSaturationCriticalIndividualNodeProcessingQueue(false);
        let crit_ind_node_proc_queue =
            calc_alg_context.saturation_critical_individual_node_processing_queue(false);
        if !crit_ind_node_proc_queue.is_none() {
            if !calc_alg_context
                .process_context()
                .sat_critical_ind_node_proc_queue(crit_ind_node_proc_queue)
                .is_empty()
            {
                return true;
            }
        }
        false
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::checkNextCriticalConcepts`
    /// (cpp 850–870).
    pub fn check_next_critical_concepts(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CProcessingDataBox* procDataBox = calcAlgContext->getUsedProcessingDataBox();
        // CCriticalIndividualNodeProcessingQueue* critIndNodeProcQueue =
        //     procDataBox->getSaturationCriticalIndividualNodeProcessingQueue(false);
        let crit_ind_node_proc_queue =
            calc_alg_context.saturation_critical_individual_node_processing_queue(false);
        if !crit_ind_node_proc_queue.is_none() {
            // CIndividualSaturationProcessNode* indiProcSatNode = critIndNodeProcQueue->takeNextProcessIndividual();
            let mut indi_proc_sat_node = calc_alg_context
                .process_context_mut()
                .sat_critical_ind_node_proc_queue_mut(crit_ind_node_proc_queue)
                .take_next_process_individual();
            if indi_proc_sat_node.is_some() {
                // bool checkCriticalConcepts = true;
                // if (indiProcSatNode->getDirectStatusFlags()->hasMissedABoxConsistencyFlag()) {
                //     if (!isConsistenceDataAvailable(calcAlgContext)) { checkCriticalConcepts = false; ... } }
                // W2-DEFER[api]: the `hasMissedABoxConsistencyFlag` status bit is not
                // ported (constant false, same deferral as the s01 driver), so
                // checkCriticalConcepts is always true here.
                self.check_critical_concepts_for_node(&mut indi_proc_sat_node, calc_alg_context);
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::checkCriticalIndividuals`
    /// (cpp 872–906).
    pub fn check_critical_individuals(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CProcessingDataBox* procDataBox = calcAlgContext->getUsedProcessingDataBox();
        // CIndividualSaturationProcessNodeLinker* indiSaturationAnalysingNodeLinker =
        //     procDataBox->getIndividualSaturationAnalysationNodeLinker();
        // CCriticalIndividualNodeConceptTestSet* criticalIndiNodeConTestSet =
        //     procDataBox->getSaturationCriticalIndividualNodeConceptTestSet(true);
        //
        // W4-DEFER[api]: the whole body walks the unported
        //   CIndividualSaturationProcessNodeLinker analysation chain and, per node, the
        //   CReapplyConceptSaturationLabelSet descriptor linker, gated by
        //   CIndividualSaturationProcessNodeStatusFlags predicates and the
        //   CCriticalIndividualNodeConceptTestSet tested-pair set. Faithful transcription:
        //
        //   if (indiSaturationAnalysingNodeLinker && calcAlgContext->getSatisfiableCalculationTask()
        //          ->getSaturationIndividualsAnalysationObserver()) {
        //       for (...indiSaturationAnalysingNodeLinkerIt...) {
        //           CIndividualSaturationProcessNode* satIndiNode = ...->getProcessingIndividual();
        //           CIndividualSaturationProcessNodeStatusFlags* indStatFlags = satIndiNode->getIndirectStatusFlags();
        //           CIndividualSaturationProcessNodeStatusFlags* dirStatFlags = satIndiNode->getDirectStatusFlags();
        //           if (!indStatFlags->hasClashedFlag() && !dirStatFlags->hasPropagationIncompleteFlag()) {
        //               CReapplyConceptSaturationLabelSet* succConSet = satIndiNode->getReapplyConceptSaturationLabelSet(false);
        //               if (succConSet) {
        //                   for (CConceptSaturationDescriptor* conSatDesIt = succConSet->getConceptSaturationDescriptionLinker();
        //                        conSatDesIt && !dirStatFlags->hasPropagationIncompleteFlag(); conSatDesIt = conSatDesIt->getNext()) {
        //                       CConcept* concept = conSatDesIt->getConcept();
        //                       bool negation = conSatDesIt->isNegated();
        //                       if (!negation && concept->getConceptOperator()->hasPartialOperatorCodeFlag(CConceptOperator::CCFS_ALL_AQALL_TYPE)
        //                           || negation && concept->getConceptOperator()->hasPartialOperatorCodeFlag(CConceptOperator::CCFS_SOME_TYPE)) {
        //                           if (!criticalIndiNodeConTestSet->isConceptTestedForIndividual(conSatDesIt, satIndiNode)) {
        //                               criticalIndiNodeConTestSet->insertConceptTestedForIndividual(conSatDesIt, satIndiNode);
        //                               STATINC(SATURATIONCRITICALTESTCOUNT, calcAlgContext);
        //                               if (isCriticalALLConceptDescriptorInsufficient(conSatDesIt, satIndiNode, calcAlgContext)) {
        //                                   updateDirectAddingIndividualStatusFlags(satIndiNode, INDSATFLAGINSUFFICIENT, calcAlgContext);
        //                                   updateDirectAddingIndividualStatusFlags(satIndiNode, INDSATFLAGPROPAGATIONINCOMPLETE, calcAlgContext);
        //                                   setInsufficientNodeOccured(calcAlgContext);
        //                                   ++mInsufficientALLCount;
        //                               }
        //                           }
        //                       }
        //                   }
        //               }
        //           }
        //       }
        //   }
        //
        // Resolvable leaves: `self.is_critical_all_concept_descriptor_insufficient` (below),
        // `self.update_direct_adding_individual_status_flags` / `self.set_insufficient_node_occured`
        // (group L/B) and the `self.insufficient_all_count` counter — they fire per descriptor
        // once the label-set linker yields concrete `(ConceptSaturationDescriptorId, SatNodeId)`
        // pairs and the status-flag predicates land.
        let _ = calc_alg_context.saturation_critical_individual_node_concept_test_set(true);
    }

    // =======================================================================
    // Group H — critical-concept descriptor enqueue / fan-out (cpp 2933–3406)
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::addCriticalORConceptTestedForDependentNodes`
    /// (cpp 2933–2981).
    ///
    pub fn add_critical_or_concept_tested_for_dependent_nodes(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        concept_type: Cint64,
        indi_proc_sat_node: &mut SatNodeId,
        critical_indi_node_con_test_set: CriticalIndividualNodeConceptTestSetId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let mut update_nodes = vec![*indi_proc_sat_node];
        while let Some(update_node) = update_nodes.pop() {
            let depending_nodes: Vec<SatNodeId> = calc_alg_context
                .process_context()
                .sat_node(update_node)
                .get_copy_depending_individual_node_linker()
                .iter()
                .filter(|link| link.negated)
                .map(|link| link.target)
                .collect();
            for mut depending_node in depending_nodes {
                let already_insufficient = calc_alg_context
                    .process_context()
                    .sat_node(depending_node)
                    .direct_status_flags
                    .has_flags_code(
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        false,
                    );
                let mut continue_depending = already_insufficient;
                if !already_insufficient {
                    let already_tested = calc_alg_context
                        .process_context()
                        .sat_critical_ind_node_con_test_set(critical_indi_node_con_test_set)
                        .is_concept_tested_for_individual(concept, depending_node);
                    if !already_tested {
                        calc_alg_context
                            .process_context_mut()
                            .sat_critical_ind_node_con_test_set_mut(critical_indi_node_con_test_set)
                            .insert_concept_tested_for_individual(concept, depending_node);
                        let insufficient = if concept_type == CCT_NOMINAL {
                            self.is_critical_nominal_concept_descriptor_insufficient(
                                con_des,
                                &mut depending_node,
                                calc_alg_context,
                            )
                        } else {
                            self.is_critical_or_concept_descriptor_insufficient(
                                con_des,
                                &mut depending_node,
                                calc_alg_context,
                            )
                        };
                        if insufficient {
                            self.update_direct_not_dependent_adding_individual_status_flags(
                                depending_node,
                                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                                calc_alg_context,
                            );
                            self.set_insufficient_node_occured(calc_alg_context);
                            continue_depending = true;
                        }
                    }
                }
                if continue_depending {
                    update_nodes.push(depending_node);
                }
            }
        }
        let _ = concept_type;
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::addCriticalConceptForDependentNodes`
    /// (cpp 2985–2998).
    pub fn add_critical_concept_for_dependent_nodes(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        concept_type: Cint64,
        indi_proc_sat_node: &mut SatNodeId,
        direct_flags_check: bool,
        check_flags: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let depending_nodes: Vec<SatNodeId> = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .get_copy_depending_individual_node_linker()
            .iter()
            .map(|link| link.target)
            .collect();
        for mut depending_indi_node in depending_nodes {
            let has_check_flags = if check_flags == 0 {
                false
            } else {
                let depending_node_ref = calc_alg_context
                    .process_context()
                    .sat_node(depending_indi_node);
                let status_flags = if direct_flags_check {
                    &depending_node_ref.direct_status_flags
                } else {
                    &depending_node_ref.indirect_status_flags
                };
                status_flags.has_flags_code(check_flags, false)
            };
            if check_flags == 0 || !has_check_flags {
                self.add_critical_concept_descriptor(
                    con_des,
                    concept_type,
                    &mut depending_indi_node,
                    calc_alg_context,
                );
            }
        }
    }

    /// Whether the forwarded CCT_NOMINAL shortcut is sound for an unattached
    /// ABox template node: its saturated label holds no concept whose test
    /// depends on the role edges of the nodes that copy the template.
    ///
    /// The shortcut marks only the template insufficient, not its dependent
    /// representatives, and forwards the nominal check alone. A representative
    /// relies on the template for the critical tests of its copied label (the
    /// at-most test of a substituted node is skipped), and those tests stop at
    /// the template once it is insufficient. With an at-most, universal,
    /// self, disjunction or value restriction on an object role in the
    /// template's label (or on a data role while a representative carries a
    /// data value) that loses answers: `⊤ ⊑ ≤1 r.G`, `r(a5,a4)`, `r(a5,a1)`, `G(a4)`, `G(a1)`,
    /// disjoint `C(a4)`, `F(a1)` and the probe `P5 ≡ {a5}` came out
    /// consistent (78bbeb27). Such a template stays insufficient for its
    /// dependents too, as before 78bbeb27. Labels of atoms, conjunctions,
    /// existentials, nominals and implication triggers keep the shortcut
    /// (ore_ont_10949: `C_i ⊑ {a_i}`).
    fn template_label_free_of_edge_restrictions(
        &mut self,
        node: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        use super::super::model::op;
        let mut role_restriction = false;
        {
            let pc = calc_alg_context.process_context();
            let label = pc.sat_node(node).reapply_con_sat_label_set;
            if label.is_none() {
                return false;
            }
            let arenas = calc_alg_context.ontology_arenas();
            let mut descriptor = pc
                .reapply_con_sat_label_set(label)
                .get_concept_saturation_description_linker();
            let mut walked = 0usize;
            while descriptor.is_some() {
                walked += 1;
                if walked > pc.con_sat_desc_count() {
                    return false;
                }
                let d = pc.con_sat_desc(descriptor);
                let negated = d.get_negation();
                let code = arenas.concept(d.get_concept()).get_operator_code();
                let plain = if negated {
                    matches!(code, op::CCATOM | op::CCSUB | op::CCBOTTOM)
                } else {
                    matches!(
                        code,
                        op::CCATOM
                            | op::CCSUB
                            | op::CCTOP
                            | op::CCAND
                            | op::CCSOME
                            | op::CCNOMINAL
                            | op::CCIMPLTRIG
                            | op::CCIMPL
                            | op::CCEQ
                            | op::CCBRANCHTRIG
                            | op::CCDATATYPE
                            | op::CCDATALITERAL
                    )
                };
                // Universal and at-most restrictions constrain only the
                // edges of a node.
                let edge_restriction = matches!(
                    (negated, code),
                    (false, op::CCALL)
                        | (false, op::CCATMOST)
                        | (true, op::CCSOME)
                        | (true, op::CCATLEAST)
                        | (false, op::CCIMPLALL)
                        | (false, op::CCAQALL)
                        | (false, op::CCIMPLAQALL)
                        | (false, op::CCBRANCHALL)
                        | (false, op::CCBRANCHAQALL)
                );
                if !plain && !edge_restriction {
                    return false;
                }
                role_restriction |= edge_restriction;
                descriptor = d.get_next_concept_desciptor();
            }
            // w6: the automaton members of the label are not in the chain;
            // classify them as the walk above does (a transition is an edge
            // restriction, a state is neither plain nor an edge restriction). Empty when the lane is off.
            for lane_descriptor in pc.sat_label_lane_descriptors(label) {
                let code = arenas
                    .concept(pc.con_sat_desc(lane_descriptor).get_concept())
                    .get_operator_code();
                if !ProcessContext::sat_lane_all_code(code) {
                    return false;
                }
                role_restriction = true;
            }
        }
        if !role_restriction {
            return true;
        }
        // With a universal or at-most restriction in the template, every
        // representative that depends on it must be free of edges: no
        // linked successor or predecessor and no data value. Such a
        // restriction then holds at the representative without a test.
        let mut stack = vec![node];
        let mut seen = crate::fxhash::FxHashSet::default();
        while let Some(current) = stack.pop() {
            if !seen.insert(current) {
                continue;
            }
            let dependents: Vec<SatNodeId> = calc_alg_context
                .process_context()
                .sat_node(current)
                .get_copy_depending_individual_node_linker()
                .iter()
                .map(|link| link.target)
                .collect();
            for mut dependent in dependents {
                if calc_alg_context.process_context().sat_node(dependent).has_data_value_applied() {
                    return false;
                }
                self.collect_linked_successor_nodes(&mut dependent, calc_alg_context, INVALID);
                let linked = IndividualSaturationProcessNode::get_linked_role_successor_hash_in_context(
                    calc_alg_context.process_context_mut(),
                    dependent,
                    false,
                );
                if linked.is_some() {
                    let pc = calc_alg_context.process_context();
                    let any_edge = pc
                        .linked_role_sat_succ_hash(linked)
                        .role_succ_data_hash
                        .values()
                        .any(|&data| data.is_some() && pc.linked_role_sat_succ_data(data).succ_count > 0);
                    if any_edge {
                        return false;
                    }
                }
                stack.push(dependent);
            }
        }
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::checkCriticalConceptsForNode`
    /// (cpp 3002–3189). The per-node critical-concept dispatch: drains the node's
    /// per-type critical-concept queues (FORALL, ATMOST, VALUE, NOMINAL, DISJUNCTION,
    /// EQCANDIDATE) and, for each untested descriptor, runs the matching
    /// `isCritical*ConceptDescriptorInsufficient` / `*Problematic` test, marking the
    /// node insufficient / propagation-incomplete / cardinality-problematic / eq-cand
    /// problematic or fanning the critical descriptor out to dependent nodes.
    pub fn check_critical_concepts_for_node(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CCriticalSaturationConceptTypeQueues* criticalConceptQueues = indiProcSatNode->getCriticalConceptTypeQueues(false);
        let critical_concept_queues =
            IndividualSaturationProcessNode::get_critical_concept_type_queues_in_context(
                calc_alg_context.process_context_mut(),
                *indi_proc_sat_node,
                false,
            );
        // CCriticalIndividualNodeConceptTestSet* criticalIndiNodeConTestSet =
        //     processingDataBox->getSaturationCriticalIndividualNodeConceptTestSet(true);
        let critical_indi_node_con_test_set =
            calc_alg_context.saturation_critical_individual_node_concept_test_set(true);
        if critical_concept_queues.is_none() {
            // Queued without allocated typed queues — nothing to drain. (The C++
            // never queues a node before its queues satellite exists.)
            return;
        }
        // criticalConceptQueues->setProcessNodeQueued(false);
        calc_alg_context
            .process_context_mut()
            .critical_sat_concept_type_queues_mut(critical_concept_queues)
            .set_process_node_queued(false);

        // Drain helper reads, re-evaluated per iteration: the C++ holds live
        // pointers to the node's flag objects, which mutate inside the loops.
        macro_rules! indirect_flags {
            () => {{
                let flags = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node)
                    .indirect_status_flags;
                (flags.has_insufficient_flag(), flags.has_clashed_flag())
            }};
        }
        macro_rules! take_untested {
            ($queue_type:expr) => {{
                let queue = calc_alg_context
                    .process_context()
                    .critical_sat_concept_type_queues(critical_concept_queues)
                    .get_critical_saturation_concept_queue_id($queue_type);
                if queue.is_none()
                    || !calc_alg_context
                        .process_context()
                        .critical_sat_concept_queue(queue)
                        .has_critical_concept_descriptor_linker()
                {
                    None
                } else {
                    let critical_con_proc_des = calc_alg_context
                        .process_context_mut()
                        .critical_sat_concept_queue_take_next_critical_concept_descriptor(queue);
                    let critical_con_des = calc_alg_context
                        .process_context()
                        .con_sat_proc_linker(critical_con_proc_des)
                        .get_concept_saturation_descriptor();
                    let concept = calc_alg_context
                        .process_context()
                        .con_sat_desc(critical_con_des)
                        .get_concept();
                    let already_tested = calc_alg_context
                        .process_context()
                        .sat_critical_ind_node_con_test_set(critical_indi_node_con_test_set)
                        .is_concept_tested_for_individual(concept, *indi_proc_sat_node);
                    if !already_tested {
                        calc_alg_context
                            .process_context_mut()
                            .sat_critical_ind_node_con_test_set_mut(critical_indi_node_con_test_set)
                            .insert_concept_tested_for_individual(concept, *indi_proc_sat_node);
                    }
                    Some((critical_con_proc_des, critical_con_des, already_tested))
                }
            }};
        }

        // ---- 1. CCT_FORALL (cpp 3010-3037) ----
        self.lane_test_critical_forall(indi_proc_sat_node, critical_concept_queues, calc_alg_context);
        loop {
            let (insufficient, clashed) = indirect_flags!();
            if insufficient || clashed {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::Forall)
            else {
                break;
            };
            if !already_tested {
                // STATINC(SATURATIONCRITICALTESTCOUNT, calcAlgContext);
                if self.is_critical_all_concept_descriptor_insufficient(
                    critical_con_des,
                    indi_proc_sat_node,
                    calc_alg_context,
                ) {
                    self.update_direct_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    let is_abox = calc_alg_context
                        .process_context()
                        .sat_node(*indi_proc_sat_node)
                        .is_abox_individual_representation_node();
                    if is_abox {
                        self.update_direct_adding_individual_status_flags(
                            *indi_proc_sat_node,
                            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGPROPAGATIONINCOMPLETE,
                            calc_alg_context,
                        );
                    }
                    self.set_insufficient_node_occured(calc_alg_context);
                    self.insufficient_all_count += 1;
                } else {
                    self.add_critical_concept_for_dependent_nodes(
                        critical_con_des,
                        CCT_FORALL,
                        indi_proc_sat_node,
                        false,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }

        // ---- 2. CCT_ATMOST (cpp 3039-3091) ----
        loop {
            let (insufficient, clashed) = indirect_flags!();
            if insufficient || clashed {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::Atmost)
            else {
                break;
            };
            if !already_tested {
                let mut ancestor_possibly_insufficient = false;
                let mut functionally_restricted_successor_node = SatNodeId::NONE;
                let mut functionally_restricted_successor_creation_role_linker: Vec<
                    NegLink<RoleId>,
                > = Vec::new();
                // STATINC(SATURATIONCRITICALTESTCOUNT, calcAlgContext);
                if self.is_critical_atmost_concept_descriptor_insufficient(
                    critical_con_des,
                    &mut ancestor_possibly_insufficient,
                    &mut functionally_restricted_successor_node,
                    &mut functionally_restricted_successor_creation_role_linker,
                    indi_proc_sat_node,
                    calc_alg_context,
                ) {
                    // KONCLUDE-PORT-NOTE[conservative]: the C++ delayed-merging arm
                    // (mConfDelayedMergingCriticalATMOSTConcepts && maxAtleastCardinality >
                    // threshold ⇒ queue via getATMOSTSuccessorMergingData +
                    // addSaturationATMOSTMergingProcessLinker + addMergingProcessingConcept)
                    // is deferred — the merging-queue enqueue plumbing has no live producer
                    // yet. Marking INSUFFICIENT immediately (the C++ else-arm) is strictly
                    // more conservative: the node reads as UNKNOWN and defers to the
                    // tableau probe. Costs saturation coverage only on nodes with
                    // atleast-cardinality > 100.
                    self.insufficient_atmost_count += 1;
                    self.update_direct_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                } else {
                    self.add_critical_concept_for_dependent_nodes(
                        critical_con_des,
                        CCT_ATMOST,
                        indi_proc_sat_node,
                        false,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                }
                let nominal_integrated = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node)
                    .has_nominal_integrated();
                if nominal_integrated {
                    self.mark_nominal_atmost_restricted_ancestors_as_insufficient(
                        critical_con_des,
                        indi_proc_sat_node,
                        calc_alg_context,
                    );
                }
                if ancestor_possibly_insufficient {
                    self.mark_atmost_restricted_ancestors_as_insufficient(
                        critical_con_des,
                        functionally_restricted_successor_node,
                        &functionally_restricted_successor_creation_role_linker,
                        indi_proc_sat_node,
                        calc_alg_context,
                    );
                    self.update_direct_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCARDINALITYPROPLEMATIC,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }

        // ---- 3. CCT_VALUE (cpp 3096-3120) ----
        loop {
            let (insufficient, clashed) = indirect_flags!();
            if insufficient || clashed {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::Value)
            else {
                break;
            };
            if !already_tested {
                if self.is_critical_value_concept_descriptor_insufficient(
                    critical_con_des,
                    indi_proc_sat_node,
                    calc_alg_context,
                ) {
                    self.insufficient_value_count += 1;
                    self.update_direct_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                } else {
                    self.add_critical_concept_for_dependent_nodes(
                        critical_con_des,
                        CCT_VALUE,
                        indi_proc_sat_node,
                        false,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }

        // ---- 4. CCT_NOMINAL (cpp 3124-3148) ----
        loop {
            let (insufficient, clashed) = indirect_flags!();
            let unattached_abox_template = {
                let node_ref = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node);
                node_ref.is_abox_individual_representation_node()
                    && node_ref.get_nominal_individual().is_none()
            };
            if clashed || (insufficient && !unattached_abox_template) {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::Nominal)
            else {
                break;
            };
            if !already_tested {
                if self.is_critical_nominal_concept_descriptor_insufficient(
                    critical_con_des,
                    indi_proc_sat_node,
                    calc_alg_context,
                ) {
                    self.insufficient_nominal_count += 1;
                    if unattached_abox_template
                        && self.template_label_free_of_edge_restrictions(
                            *indi_proc_sat_node,
                            calc_alg_context,
                        )
                    {
                        self.update_direct_not_dependent_adding_individual_status_flags(
                            *indi_proc_sat_node,
                            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                        self.set_insufficient_node_occured(calc_alg_context);
                        self.add_critical_or_concept_tested_for_dependent_nodes(
                            critical_con_des,
                            CCT_NOMINAL,
                            indi_proc_sat_node,
                            critical_indi_node_con_test_set,
                            calc_alg_context,
                        );
                    } else {
                        self.update_direct_adding_individual_status_flags(
                            *indi_proc_sat_node,
                            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                        self.set_insufficient_node_occured(calc_alg_context);
                    }
                } else {
                    self.add_critical_concept_for_dependent_nodes(
                        critical_con_des,
                        CCT_NOMINAL,
                        indi_proc_sat_node,
                        false,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }

        // ---- 5. CCT_DISJUNCTION (cpp 3153-3177) — guarded by !clashed only ----
        loop {
            let (_, clashed) = indirect_flags!();
            if clashed {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::Disjunction)
            else {
                break;
            };
            if !already_tested {
                let unresolved = self.is_critical_or_concept_descriptor_insufficient(
                    critical_con_des,
                    indi_proc_sat_node,
                    calc_alg_context,
                );
                let choice = super::s03::OR_CHOICE.with(|choice| choice.get());
                let is_abox_or_nominal = {
                    let node_ref = calc_alg_context.process_context().sat_node(*indi_proc_sat_node);
                    node_ref.is_abox_individual_representation_node()
                        || node_ref.get_nominal_individual().is_some()
                };
                if unresolved
                    && self.or_lookahead
                    && self.start_or_lookahead(critical_con_des, *indi_proc_sat_node, calc_alg_context)
                {
                    // Decided in `resolve_or_lookahead` once the probes are
                    // saturated.
                } else if let (true, Some(pick_last), false, false) = (
                    unresolved,
                    choice,
                    // A blind choice inside a probe can clash the probe and so
                    // "refute" a disjunct that is possible: probes get the
                    // ordinary treatment below instead. ABox/nominal nodes
                    // likewise stay outside disjunct-choice strengthening.
                    self.or_lookahead_probe_nodes.contains(indi_proc_sat_node),
                    is_abox_or_nominal,
                ) {
                    // KM extension: the disjunct-choice pass (bridge
                    // `refine_outcome_with_disjunct_choices`). No disjunct is
                    // in the saturated label, so the disjunction is satisfied
                    // by one fixed disjunct. That strengthens the ontology: a
                    // sufficient unclashed node is then a model of the
                    // original ontology too, and its label bounds the node's
                    // subsumers from above. The labels of this pass are NOT
                    // consequences of the ontology.
                    let (concept, negation) = {
                        let d = calc_alg_context.process_context().con_sat_desc(critical_con_des);
                        (d.get_concept(), d.get_negation())
                    };
                    let operands = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operand_list();
                    let pick_last = pick_last ^ super::s03::OR_CHOICE_FLIPPED.with(|flipped| flipped.borrow().contains(&concept));
                    let picked = if pick_last { operands[operands.len() - 1] } else { operands[0] };
                    super::s03::OR_CHOICE_FIRED.with(|fired| fired.set(fired.get() + 1));
                    let node = *indi_proc_sat_node;
                    let _ = self.apply_disjunct_choice(node, critical_con_des, picked, negation, false, calc_alg_context);
                } else if unresolved {
                    self.insufficient_or_count += 1;
                    if std::env::var_os("KM_SAT_OR_TRACE").is_some() {
                        let (c, neg) = {
                            let d = calc_alg_context.process_context().con_sat_desc(critical_con_des);
                            (d.get_concept(), d.get_negation())
                        };
                        let arenas = calc_alg_context.ontology_arenas();
                        let con = arenas.concept(c);
                        let operands: Vec<(Cint64, bool)> = con
                            .get_operand_list()
                            .iter()
                            .map(|l| (if l.target.is_some() { arenas.concept(l.target).get_concept_tag() } else { -1 }, l.negated))
                            .collect();
                        let reference = calc_alg_context
                            .process_context()
                            .sat_node(*indi_proc_sat_node)
                            .get_saturation_concept_reference_linking();
                        let node_tag = if reference.is_some() {
                            arenas
                                .concept(
                                    calc_alg_context
                                        .process_context()
                                        .extended_con_ref_linking_data(reference)
                                        .get_saturation_concept(),
                                )
                                .get_concept_tag()
                        } else {
                            -1
                        };
                        eprintln!(
                            "SAT-OR-INSUFFICIENT tag={} negated={neg} code={} operands={operands:?} node-concept-tag={node_tag}",
                            con.get_concept_tag(),
                            con.get_operator_code(),
                        );
                    }
                    self.update_direct_not_dependent_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                    self.add_critical_or_concept_tested_for_dependent_nodes(
                        critical_con_des,
                        CCT_DISJUNCTION,
                        indi_proc_sat_node,
                        critical_indi_node_con_test_set,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }

        // ---- 6. CCT_EQCANDIDATE (cpp 3169-3188) — guarded by !clashed only ----
        loop {
            let (_, clashed) = indirect_flags!();
            if clashed {
                break;
            }
            let Some((critical_con_proc_des, critical_con_des, already_tested)) =
                take_untested!(CriticalSaturationConceptQueueType::EqCandidate)
            else {
                break;
            };
            if !already_tested {
                if self.is_critical_eqcand_concept_descriptor_problematic(
                    critical_con_des,
                    indi_proc_sat_node,
                    calc_alg_context,
                ) {
                    self.insufficient_eqcand_count += 1;
                    self.update_direct_not_dependent_adding_individual_status_flags(
                        *indi_proc_sat_node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGEQCANDPROPLEMATIC,
                        calc_alg_context,
                    );
                    self.set_problematic_eq_candidate_occured(calc_alg_context);
                    self.add_critical_concept_for_dependent_nodes(
                        critical_con_des,
                        CCT_EQCANDIDATE,
                        indi_proc_sat_node,
                        true,
                        0,
                        calc_alg_context,
                    );
                }
            }
            self.release_concept_saturation_process_linker(critical_con_proc_des, calc_alg_context);
        }
    }

    /// Disjunct-choice pass only: give `node` the picked disjunct.
    ///
    /// A node passes its label on to the nodes that copied it, so a disjunct
    /// added here also reaches copies in which the disjunction is already
    /// satisfied by another disjunct. That is still a model, but its label
    /// bounds little. So a node with a satisfied copy below, and to which no
    /// other node points, gets the ordinary INSUFFICIENT flag instead (no
    /// bound for it), and its unresolved copies are treated the same way in
    /// turn. Every other unresolved node gets the disjunct.
    fn apply_disjunct_choice(
        &mut self,
        node: SatNodeId,
        con_des: ConceptSaturationDescriptorId,
        picked: NegLink<ConceptId>,
        negation: bool,
        may_wait: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // Refutation nodes for `node` and for the copies that would inherit
        // its disjunct.
        let below: Vec<SatNodeId> = self
            .refutation_todo
            .keys()
            .copied()
            .filter(|&todo| {
                let mut current = todo;
                for _ in 0..64 {
                    if current == node {
                        return true;
                    }
                    current = calc_alg_context.process_context().sat_node(current).get_copy_individual_node();
                    if current.is_none() {
                        break;
                    }
                }
                false
            })
            .collect();
        for todo in below {
            self.create_refutation_nodes(todo, calc_alg_context);
        }
        let concept = calc_alg_context.process_context().con_sat_desc(con_des).get_concept();
        super::s03::OR_CHOICE_LOG.with(|log| log.borrow_mut().push((node, concept)));
        // Copy tree below `node`, parents before children.
        let mut order: Vec<(SatNodeId, usize)> = vec![(node, usize::MAX)];
        let mut seen: HashSet<SatNodeId> = HashSet::default();
        seen.insert(node);
        let mut at = 0;
        while at < order.len() {
            let current = order[at].0;
            let depending: Vec<SatNodeId> = calc_alg_context
                .process_context()
                .sat_node(current)
                .get_copy_depending_individual_node_linker()
                .iter()
                .map(|link| link.target)
                .collect();
            for dependent in depending {
                let dep_is_abox_or_nominal = {
                    let dep_ref = calc_alg_context.process_context().sat_node(dependent);
                    dep_ref.is_abox_individual_representation_node()
                        || dep_ref.get_nominal_individual().is_some()
                };
                // Look-ahead probes are scratch copies, not classes; ABox and
                // nominal nodes stay outside disjunct-choice strengthening.
                if !dep_is_abox_or_nominal
                    && !self.or_lookahead_probe_nodes.contains(&dependent)
                    && seen.insert(dependent)
                {
                    order.push((dependent, at));
                }
            }
            at += 1;
        }
        let unresolved: Vec<bool> = order
            .iter()
            .map(|(n, _)| {
                let mut n = *n;
                self.is_critical_or_concept_descriptor_insufficient(con_des, &mut n, calc_alg_context)
            })
            .collect();
        // A node "has a satisfied copy below" when it or a descendant is resolved.
        let mut satisfied_below: Vec<bool> = unresolved.iter().map(|u| !u).collect();
        for i in (1..order.len()).rev() {
            if satisfied_below[i] {
                satisfied_below[order[i].1] = true;
            }
        }
        // Copies that would inherit the disjunct decide for themselves
        // first: a copy may refute a disjunct the node cannot. Their
        // look-ahead is started here and the node's own choice waits a round
        // (`false`).
        let mut started = false;
        for i in 1..order.len() {
            if unresolved[i]
                && may_wait
                && self.or_choice_copy_asked.insert((order[i].0, con_des))
                && self.start_or_lookahead(con_des, order[i].0, calc_alg_context)
            {
                started = true;
            }
        }
        if started {
            return false;
        }
        if let Some(own) = calc_alg_context.process_context().or_lookahead_probes.get(&node).cloned() {
            let own: Vec<(NegLink<ConceptId>, SatNodeId)> = own.into_iter().map(|probe| (picked, probe)).collect();
            self.detach_or_lookahead_probes(node, &own, calc_alg_context);
        }
        // `given[i]`: the disjunct reaches node i through an ancestor.
        let mut given = vec![false; order.len()];
        for i in 0..order.len() {
            let parent = order[i].1;
            if parent != usize::MAX && given[parent] {
                given[i] = true;
                continue;
            }
            if !unresolved[i] {
                continue;
            }
            let mut target = order[i].0;
            // A node that other nodes point to keeps the disjunct: without it
            // every node that reaches it would lose its bound too.
            let pointed_to = !calc_alg_context
                .process_context()
                .sat_node_role_backward_source_individuals(target)
                .is_empty();
            if satisfied_below[i] && !pointed_to {
                self.insufficient_or_count += 1;
                self.update_direct_not_dependent_adding_individual_status_flags(
                    target,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            } else {
                // Copies that already satisfy the disjunction keep their own
                // disjunct, and ABox/nominal copies stay untouched: cut them
                // loose first (as the probes are).
                let satisfied: Vec<SatNodeId> = (i + 1..order.len())
                    .filter(|&j| order[j].1 == i && !unresolved[j])
                    .map(|j| order[j].0)
                    .collect();
                let abox_children: Vec<SatNodeId> = calc_alg_context
                    .process_context()
                    .sat_node(target)
                    .get_copy_depending_individual_node_linker()
                    .iter()
                    .map(|link| link.target)
                    .filter(|&child| {
                        let child_ref = calc_alg_context.process_context().sat_node(child);
                        child_ref.is_abox_individual_representation_node()
                            || child_ref.get_nominal_individual().is_some()
                    })
                    .collect();
                if (!satisfied.is_empty() && !self.or_choice_keep_copies)
                    || !abox_children.is_empty()
                {
                    calc_alg_context
                        .process_context_mut()
                        .sat_node_mut(target)
                        .depending_indi_node_linker
                        .retain(|link| {
                            !abox_children.contains(&link.target)
                                && (self.or_choice_keep_copies
                                    || !satisfied.contains(&link.target))
                        });
                }
                self.mark_reopen_for_critical_recheck(calc_alg_context);
                self.add_concepts_filtered_to_individual(&[picked], negation, &mut target, calc_alg_context);
                given[i] = true;
            }
        }
        true
    }

    /// End of the fixpoint: a probe counts as a model only if every
    /// disjunction in its label has a disjunct there. A probe copies
    /// concepts its node has already processed and gets no critical entry
    /// for them, so this is tested here, once, on the final labels.
    ///
    /// A refutation node with such a disjunction gets the look-ahead it
    /// missed instead; `true` then reopens the fixpoint.
    pub fn flag_open_or_lookahead_probes(&mut self, calc_alg_context: &mut CalculationAlgorithmContextBase) -> bool {
        use super::super::model::op;
        let mut reopened = false;
        let probes: Vec<SatNodeId> = self
            .or_lookahead_probe_nodes
            .iter()
            .chain(self.refutation_nodes.iter())
            .copied()
            .collect();
        for mut probe in probes {
            {
                let n = calc_alg_context.process_context().sat_node(probe);
                if n.indirect_status_flags.has_clashed_flag() || n.direct_status_flags.has_clashed_flag() {
                    continue;
                }
            }
            let mut disjunctions = Vec::new();
            {
                let pc = calc_alg_context.process_context();
                let label = pc.sat_node(probe).reapply_con_sat_label_set;
                if label.is_none() {
                    continue;
                }
                let arenas = calc_alg_context.ontology_arenas();
                let mut descriptor = pc.reapply_con_sat_label_set(label).get_concept_saturation_description_linker();
                while descriptor.is_some() {
                    let d = pc.con_sat_desc(descriptor);
                    let code = arenas.concept(d.get_concept()).get_operator_code();
                    if matches!((d.get_negation(), code), (false, op::CCOR) | (true, op::CCAND | op::CCEQ)) {
                        disjunctions.push(descriptor);
                    }
                    descriptor = d.get_next_concept_desciptor();
                }
            }
            for con_des in disjunctions {
                if self.is_critical_or_concept_descriptor_insufficient(con_des, &mut probe, calc_alg_context) {
                    if self.refutation_nodes.contains(&probe)
                        && self.refutation_asked.insert((probe, con_des))
                        && self.start_or_lookahead(con_des, probe, calc_alg_context)
                    {
                        reopened = true;
                        continue;
                    }
                    self.update_direct_not_dependent_adding_individual_status_flags(
                        probe,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    break;
                }
            }
        }
        reopened
    }

    /// Diagnostic (KM_SAT_REFUTE_TRACE): how the refutation nodes ended.
    pub fn report_refutation_nodes(&self, calc_alg_context: &CalculationAlgorithmContextBase) {
        if std::env::var_os("KM_SAT_REFUTE_TRACE").is_none() {
            return;
        }
        let tag = |node: SatNodeId| {
            let pc = calc_alg_context.process_context();
            let reference = pc.sat_node(node).get_saturation_concept_reference_linking();
            if reference.is_some() {
                let concept = pc.extended_con_ref_linking_data(reference).get_saturation_concept();
                format!("{concept:?}")
            } else {
                String::from("none")
            }
        };
        for (node, excluded) in &self.refutation_todo {
            eprintln!("SAT-REFUTE never created: class={} candidates={}", tag(*node), excluded.len());
        }
        for &refuter in &self.refutation_nodes {
            let n = calc_alg_context.process_context().sat_node(refuter);
            eprintln!(
                "SAT-REFUTE node={} clashed={} insufficient={}",
                refuter.raw,
                n.indirect_status_flags.has_clashed_flag() || n.direct_status_flags.has_clashed_flag(),
                n.indirect_status_flags.has_insufficient_flag() || n.direct_status_flags.has_insufficient_flag(),
            );
        }
    }

    /// Disjunct-choice pass: the pairs (C, E) of `OR_CHOICE_REFUTE`, by C's
    /// node.
    pub fn prepare_refutation_nodes(&mut self, calc_alg_context: &mut CalculationAlgorithmContextBase) {
        let pairs = super::s03::OR_CHOICE_REFUTE.with(|pairs| pairs.borrow().clone());
        for (subject, excluded) in pairs {
            let node = Self::s07_concept_reference_node(subject, false, calc_alg_context);
            if node.is_some() {
                self.refutation_todo.entry(node).or_default().push((subject, excluded));
            }
        }
    }

    /// Disjunct-choice pass, before `node` (the node of a class C) takes its
    /// first disjunct: for every open candidate E a root node for `C and
    /// not E`. It is no copy of C's node, so it makes its own choices; when
    /// it ends without INSUFFICIENT and CLASHED it is a model of C outside
    /// E, so it is listed with C's probes, whose labels bound C's subsumers.
    fn create_refutation_nodes(&mut self, node: SatNodeId, calc_alg_context: &mut CalculationAlgorithmContextBase) {
        let Some(excluded) = self.refutation_todo.remove(&node) else {
            return;
        };
        let separated = calc_alg_context.process_context().sat_node(node).is_separated();
        for (subject, excluded) in excluded {
            let mut copy_node = node;
            let base = self.base_extension_resolve_data_for_node(node, calc_alg_context);
            let resolve_data =
                self.get_resolved_individual_node_extension(base, excluded, true, &mut copy_node, calc_alg_context);
            if resolve_data == base
                || calc_alg_context
                    .process_context()
                    .sat_indi_node_ext_resolve_data(resolve_data)
                    .has_processing_individual_node()
            {
                continue;
            }
            self.mark_reopen_for_critical_recheck(calc_alg_context);
            let mut refuter =
                self.create_resolved_individual_node(resolve_data, &mut SatNodeId::NONE, true, calc_alg_context);
            calc_alg_context.process_context_mut().sat_node_mut(refuter).set_separated(separated);
            let _ = calc_alg_context
                .process_context_mut()
                .sat_node_reapply_concept_saturation_label_set(refuter, true);
            let top = calc_alg_context.processing_data_box().ontology_top_concept;
            if top.is_some() {
                self.add_concept_filtered_to_individual(top, false, &mut refuter, calc_alg_context);
            }
            self.add_concept_filtered_to_individual(subject, false, &mut refuter, calc_alg_context);
            self.add_concept_filtered_to_individual(excluded, true, &mut refuter, calc_alg_context);
            if std::env::var_os("KM_SAT_REFUTE_TRACE").is_some() {
                eprintln!("SAT-REFUTE node={} is {subject:?} and not {excluded:?}", refuter.raw);
            }
            self.refutation_nodes.push(refuter);
            let pc = calc_alg_context.process_context_mut();
            pc.or_lookahead_choice_pass = true;
            pc.or_lookahead_probes.entry(node).or_default().push(refuter);
        }
    }

    /// Disjunct-choice pass: cut the probes of one disjunction loose from
    /// their node before the node takes a disjunct of that disjunction. A
    /// copy inherits what its source gets later; a probe must keep showing
    /// the node with the probe's own disjunct. From here on it is saturated
    /// on its own, from the node's label as of now.
    fn detach_or_lookahead_probes(
        &mut self,
        node: SatNodeId,
        probes: &[(NegLink<ConceptId>, SatNodeId)],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if self.or_choice_keep_copies {
            return;
        }
        for (_, probe) in probes {
            let source = calc_alg_context.process_context().sat_node(*probe).get_copy_individual_node();
            for holder in [node, source] {
                if holder.is_some() {
                    calc_alg_context
                        .process_context_mut()
                        .sat_node_mut(holder)
                        .depending_indi_node_linker
                        .retain(|link| link.target != *probe);
                }
            }
        }
    }

    /// KM extension (not in Konclude): look-ahead for an unresolved disjunction.
    ///
    /// For every disjunct `d` create a probe node: a copy of the node's label
    /// plus `d`. Saturation labels are consequences of the node's concept, so
    /// a clash in the probe proves that the node cannot satisfy `d`. Returns
    /// false (the caller keeps the ordinary treatment) for probe nodes
    /// themselves, for individual nodes, and for long disjunctions.
    pub fn start_or_lookahead(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        node: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        const MAX_DISJUNCTS: usize = 8;
        // One level of nesting: a probe may get probes, their probes not.
        if self.or_lookahead_stats.0 >= self.or_lookahead_limit || self.or_lookahead_deep_probes.contains(&node) {
            return false;
        }
        let nested = self.or_lookahead_probe_nodes.contains(&node);
        {
            let node_ref = calc_alg_context.process_context().sat_node(node);
            if node_ref.is_abox_individual_representation_node()
                || node_ref.get_nominal_individual().is_some()
            {
                return false;
            }
        }
        let (concept, negation) = {
            let d = calc_alg_context.process_context().con_sat_desc(con_des);
            (d.get_concept(), d.get_negation())
        };
        let operands: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();
        if operands.len() < 2 || operands.len() > MAX_DISJUNCTS {
            return false;
        }
        let separated = calc_alg_context.process_context().sat_node(node).is_separated();
        let mut probes = Vec::with_capacity(operands.len());
        for operand in operands {
            let operand_negation = operand.negated ^ negation;
            let mut copy_node = node;
            let base = self.base_extension_resolve_data_for_node(node, calc_alg_context);
            let resolve_data = self.get_resolved_individual_node_extension(
                base,
                operand.target,
                operand_negation,
                &mut copy_node,
                calc_alg_context,
            );
            if resolve_data == base {
                // The disjunct is in the label after all: nothing to decide.
                return false;
            }
            let probe = if calc_alg_context
                .process_context()
                .sat_indi_node_ext_resolve_data(resolve_data)
                .has_processing_individual_node()
            {
                calc_alg_context
                    .process_context()
                    .sat_indi_node_ext_resolve_data(resolve_data)
                    .get_processing_individual_node()
            } else {
                self.mark_reopen_for_critical_recheck(calc_alg_context);
                let mut probe = self.create_resolved_individual_node(
                    resolve_data,
                    &mut copy_node,
                    true,
                    calc_alg_context,
                );
                calc_alg_context
                    .process_context_mut()
                    .sat_node_mut(probe)
                    .set_separated(separated);
                let _ = calc_alg_context
                    .process_context_mut()
                    .sat_node_reapply_concept_saturation_label_set(probe, true);
                self.add_concept_filtered_to_individual(
                    operand.target,
                    operand_negation,
                    &mut probe,
                    calc_alg_context,
                );
                // The disjunctions get their test in
                // `flag_open_or_lookahead_probes`.
                self.or_lookahead_stats.0 += 1;
                probe
            };
            self.or_lookahead_probe_nodes.insert(probe);
            if nested {
                self.or_lookahead_deep_probes.insert(probe);
            }
            probes.push((operand, probe));
        }
        self.or_lookahead_pending.push((node, con_des, probes));
        true
    }

    /// Record that look-ahead, disjunct choice, or refutation node creation
    /// has created late copies or reopened the saturation fixpoint. The first
    /// call snapshots `sat_node_count()` so end-of-fixpoint re-verification
    /// knows which nodes are late copies.
    #[inline]
    pub(super) fn mark_reopen_for_critical_recheck(
        &mut self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        if self.reopen_node_watermark.is_none() {
            self.reopen_node_watermark = Some(calc_alg_context.process_context().sat_node_count());
        }
        if self.reopen_succ_data_watermark.is_none() {
            self.reopen_succ_data_watermark =
                Some(calc_alg_context.process_context().sat_succ_data_count());
        }
        self.critical_recheck_needed = true;
    }

    /// KM extension: single-pass end-of-fixpoint critical-concept
    /// re-verification after look-ahead, disjunct choice, or refutation nodes
    /// reopened the fixpoint or created late copies.
    ///
    /// Every critical check whose soundness depends on the final saturation
    /// graph (`CCT_ATMOST`, `CCT_FORALL`, `CCT_EQCANDIDATE`, `CCT_VALUE`,
    /// `CCT_NOMINAL`) is re-verified directly from each candidate node's
    /// persistent `reapply_con_sat_label_set` descriptor chain (zero per-node
    /// side maps). Nodes with no matching outgoing successor role (and no data
    /// role, self edge, or integrated nominal) skip the label-chain walk in O(1).
    pub fn recheck_critical_concepts_after_reopen(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        use super::super::model::concept_process::ConceptProcessDataId;
        use super::super::model::{op, IndividualId};
        use super::super::process::stubs::ReapplyConceptSaturationLabelSetId;
        use super::satellites::LinkedRoleSaturationSuccessorHashId;
        use IndividualSaturationProcessNodeStatusFlags as F;

        if !self.has_critical_atmost
            && !self.has_critical_forall
            && !self.has_critical_eqcand
            && !self.has_critical_value_nominal
        {
            return;
        }

        let watermark = self.reopen_node_watermark.unwrap_or(0);
        let succ_watermark = self.reopen_succ_data_watermark.unwrap_or(0);
        let node_count = calc_alg_context.process_context().sat_node_count();
        let test_set = if self.has_critical_forall || self.has_critical_eqcand {
            Some(calc_alg_context.saturation_critical_individual_node_concept_test_set(true))
        } else {
            None
        };

        let mut atmost_descs: Vec<ConceptSaturationDescriptorId> = Vec::new();
        let mut forall_descs: Vec<ConceptSaturationDescriptorId> = Vec::new();
        let mut eqcand_descs: Vec<ConceptSaturationDescriptorId> = Vec::new();
        let mut valnom_descs: Vec<(ConceptSaturationDescriptorId, Cint64)> = Vec::new();

        for raw in 0..node_count {
            let mut node = SatNodeId::new(raw as Cint64);
            let (
                eligible,
                direct_flags,
                prop_direct_insuff,
                has_nominal_integrated,
                self_connected,
                is_abox_rep,
                node_nominal,
                label_head,
                linked_succ_hash,
                linked_stale,
                post_reopen_forall_succ,
            ) = {
                let pc = calc_alg_context.process_context();
                let sn = pc.sat_node(node);
                let df = sn.direct_status_flags.get_flags();
                let flags = df | sn.indirect_status_flags.get_flags();
                if sn.has_substitute_individual_node()
                    || flags & F::INDSATFLAGCLASHED != 0
                    || sn.reapply_con_sat_label_set.is_none()
                {
                    (
                        false,
                        0,
                        false,
                        false,
                        false,
                        false,
                        IndividualId::NONE,
                        ConceptSaturationDescriptorId::NONE,
                        LinkedRoleSaturationSuccessorHashId::NONE,
                        false,
                        false,
                    )
                } else {
                    let label_set: ReapplyConceptSaturationLabelSetId =
                        sn.reapply_con_sat_label_set;
                    let label_head = pc
                        .reapply_con_sat_label_set(label_set)
                        .get_concept_saturation_description_linker();
                    let linked = if sn.indi_extension_data.is_some() {
                        pc.indi_sat_node_ext_data(sn.indi_extension_data)
                            .linked_role_succ_hash
                    } else {
                        LinkedRoleSaturationSuccessorHashId::NONE
                    };
                    let role_ass_head = pc.sat_node_ext_role_assertion_linker(node);
                    let stale = linked.is_none()
                        || pc
                            .linked_role_sat_succ_hash(linked)
                            .get_last_examined_concept_descriptor()
                            != label_head
                        || pc.linked_role_sat_succ_hash(linked).last_examined_lane_set
                            != pc.reapply_con_sat_label_set(label_set).lane_set
                        || pc
                            .linked_role_sat_succ_hash(linked)
                            .get_last_examined_role_assertion_linker()
                            != role_ass_head.raw;
                    let self_conn = sn.role_back_prop_hash.is_some()
                        && pc
                            .role_backward_sat_prop_hash(sn.role_back_prop_hash)
                            .self_connected;
                    let post_reopen_forall_succ = self.has_critical_forall
                        && (df & F::INDSATFLAGCRITICAL != 0)
                        && !sn.propagated_direct_status_flags.has_insufficient_flag()
                        && linked.is_some()
                        && {
                            let succ_map =
                                &pc.linked_role_sat_succ_hash(linked).role_succ_data_hash;
                            if self.has_critical_data_forall {
                                true
                            } else if succ_map.len() <= self.critical_forall_roles.len() {
                                succ_map.iter().any(|(r, d)| {
                                    d.is_some()
                                        && self.critical_forall_roles.contains(r)
                                        && {
                                            let last = pc
                                                .linked_role_sat_succ_data(*d)
                                                .get_last_successor_link_data();
                                            last.is_some() && last.index() >= succ_watermark
                                        }
                                })
                            } else {
                                self.critical_forall_roles.iter().any(|r| {
                                    succ_map.get(r).is_some_and(|d| {
                                        d.is_some() && {
                                            let last = pc
                                                .linked_role_sat_succ_data(*d)
                                                .get_last_successor_link_data();
                                            last.is_some() && last.index() >= succ_watermark
                                        }
                                    })
                                })
                            }
                        };
                    (
                        true,
                        df,
                        sn.propagated_direct_status_flags.has_insufficient_flag(),
                        sn.has_nominal_integrated(),
                        self_conn,
                        sn.is_abox_individual_representation_node(),
                        sn.get_nominal_individual(),
                        label_head,
                        linked,
                        stale,
                        post_reopen_forall_succ,
                    )
                }
            };
            // w6: a label can hold automaton members while its descriptor
            // chain is empty (`lane_set` stays 0 when the lane is off).
            if !eligible
                || (label_head.is_none() && {
                    let pc = calc_alg_context.process_context();
                    pc.reapply_con_sat_label_set(pc.sat_node(node).reapply_con_sat_label_set)
                        .lane_set
                        == 0
                })
            {
                continue;
            }

            let is_late = raw >= watermark;
            let direct_not_dep_insuff =
                (direct_flags & F::INDSATFLAGINSUFFICIENT != 0) && !prop_direct_insuff;

            let mut check_atmost = self.has_critical_atmost
                && (direct_flags & F::INDSATFLAGCARDINALITYRESTRICTED != 0);
            let mut check_forall = self.has_critical_forall
                && (direct_flags & F::INDSATFLAGCRITICAL != 0)
                && !prop_direct_insuff
                && (is_late || linked_stale || direct_not_dep_insuff || post_reopen_forall_succ);
            let check_eqcand = self.has_critical_eqcand
                && is_late
                && (direct_flags & F::INDSATFLAGEQCANDPROPLEMATIC == 0);
            let check_valnom = self.has_critical_value_nominal
                && !prop_direct_insuff
                && (direct_flags & F::INDSATFLAGNOMINALCONNECTION != 0);

            if !check_atmost && !check_forall && !check_eqcand && !check_valnom {
                continue;
            }

            let mut current_linked = linked_succ_hash;
            if (check_atmost || check_forall) && linked_stale {
                self.collect_linked_successor_nodes(&mut node, calc_alg_context, INVALID);
                current_linked =
                    IndividualSaturationProcessNode::get_linked_role_successor_hash_in_context(
                        calc_alg_context.process_context_mut(),
                        node,
                        false,
                    );
            }

            if check_atmost
                && !self.has_critical_data_atmost
                && !self.has_critical_zero_atmost
                && !has_nominal_integrated
                && !self_connected
            {
                let has_matching_succ = current_linked.is_some() && {
                    let succ_map = &calc_alg_context
                        .process_context()
                        .linked_role_sat_succ_hash(current_linked)
                        .role_succ_data_hash;
                    if succ_map.len() <= self.critical_atmost_roles.len() {
                        succ_map
                            .iter()
                            .any(|(r, d)| d.is_some() && self.critical_atmost_roles.contains(r))
                    } else {
                        self.critical_atmost_roles
                            .iter()
                            .any(|r| succ_map.get(r).is_some_and(|d| d.is_some()))
                    }
                };
                if !has_matching_succ {
                    check_atmost = false;
                }
            }

            if check_forall && !self.has_critical_data_forall {
                let has_matching_succ = current_linked.is_some() && {
                    let succ_map = &calc_alg_context
                        .process_context()
                        .linked_role_sat_succ_hash(current_linked)
                        .role_succ_data_hash;
                    if succ_map.len() <= self.critical_forall_roles.len() {
                        succ_map
                            .iter()
                            .any(|(r, d)| d.is_some() && self.critical_forall_roles.contains(r))
                    } else {
                        self.critical_forall_roles
                            .iter()
                            .any(|r| succ_map.get(r).is_some_and(|d| d.is_some()))
                    }
                };
                if !has_matching_succ {
                    check_forall = false;
                }
            }

            if !check_atmost && !check_forall && !check_eqcand && !check_valnom {
                continue;
            }

            atmost_descs.clear();
            forall_descs.clear();
            eqcand_descs.clear();
            valnom_descs.clear();
            {
                let pc = calc_alg_context.process_context();
                let arenas = calc_alg_context.ontology_arenas();
                let mut descriptor = label_head;
                while descriptor.is_some() {
                    let d = pc.con_sat_desc(descriptor);
                    let concept = d.get_concept();
                    let neg = d.get_negation();
                    let c = arenas.concept(concept);
                    let code = c.get_operator_code();
                    if check_atmost
                        && ((!neg && code == op::CCATMOST) || (neg && code == op::CCATLEAST))
                    {
                        atmost_descs.push(descriptor);
                    } else if check_forall
                        && ((!neg
                            && matches!(
                                code,
                                op::CCALL
                                    | op::CCAQALL
                                    | op::CCIMPLALL
                                    | op::CCBRANCHALL
                                    | op::CCBRANCHAQALL
                                    | op::CCIMPLAQALL
                            ))
                            || (neg && code == op::CCSOME))
                    {
                        let role = c.get_role();
                        let is_data = role.is_some() && arenas.role(role).is_data_role();
                        let prop_into_creation = c.has_concept_data()
                            && arenas
                                .concept_process_data(ConceptProcessDataId::new(
                                    c.get_concept_data(),
                                ))
                                .propagation_into_creation_direction;
                        if is_data || prop_into_creation {
                            forall_descs.push(descriptor);
                        }
                    } else if check_eqcand && !neg && code == op::CCEQCAND {
                        eqcand_descs.push(descriptor);
                    } else if check_valnom && !neg {
                        if code == op::CCVALUE {
                            valnom_descs.push((descriptor, CCT_VALUE));
                        } else if code == op::CCNOMINAL && is_abox_rep {
                            let nom = c.get_nominal_individual();
                            if nom.is_some() && nom != node_nominal {
                                valnom_descs.push((descriptor, CCT_NOMINAL));
                            }
                        }
                    }
                    descriptor = d.get_next_concept_desciptor();
                }
                // w6: the automaton members of the label are not in the chain.
                // Of the branches above only the universal one applies to them
                // (transitions; states match none). Empty when
                // the lane is off.
                if check_forall {
                    let lane_label = pc.sat_node(node).reapply_con_sat_label_set;
                    for lane_descriptor in pc.sat_label_lane_descriptors(lane_label) {
                        let c = arenas.concept(pc.con_sat_desc(lane_descriptor).get_concept());
                        if !ProcessContext::sat_lane_all_code(c.get_operator_code()) {
                            continue;
                        }
                        let role = c.get_role();
                        let is_data = role.is_some() && arenas.role(role).is_data_role();
                        let prop_into_creation = c.has_concept_data()
                            && arenas
                                .concept_process_data(ConceptProcessDataId::new(
                                    c.get_concept_data(),
                                ))
                                .propagation_into_creation_direction;
                        if is_data || prop_into_creation {
                            forall_descs.push(lane_descriptor);
                        }
                    }
                }
            }

            // 1. CCT_ATMOST (non-monotone: new successors, new successor labels /
            //    broken mergeability, new self edges, or new backward predecessors).
            for &con_des in &atmost_descs {
                let (role, is_data_role, allowed_cardinality) = {
                    let desc = calc_alg_context.process_context().con_sat_desc(con_des);
                    let concept = desc.get_concept();
                    let neg = desc.get_negation();
                    let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
                    let role = concept_ref.get_role();
                    let allowed = concept_ref.get_parameter() - Cint64::from(neg);
                    let is_data =
                        role.is_some() && calc_alg_context.ontology_arenas().role(role).is_data_role();
                    (role, is_data, allowed)
                };
                if self_connected && Self::sat_node_has_self_edge_for_role(node, role, calc_alg_context)
                {
                    self.update_direct_adding_individual_status_flags(
                        node,
                        F::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                }
                let role_in_succ = is_data_role
                    || allowed_cardinality <= 0
                    || (current_linked.is_some()
                        && calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_hash(current_linked)
                            .role_succ_data_hash
                            .get(&role)
                            .is_some_and(|d| d.is_some()));
                let mut ancestor_possibly_insufficient = false;
                let mut successor = SatNodeId::NONE;
                let mut creation_roles: Vec<NegLink<RoleId>> = Vec::new();
                if role_in_succ
                    && self.is_critical_atmost_concept_descriptor_insufficient(
                        con_des,
                        &mut ancestor_possibly_insufficient,
                        &mut successor,
                        &mut creation_roles,
                        &mut node,
                        calc_alg_context,
                    )
                {
                    self.insufficient_atmost_count += 1;
                    self.update_direct_adding_individual_status_flags(
                        node,
                        F::INDSATFLAGINSUFFICIENT,
                        calc_alg_context,
                    );
                    self.set_insufficient_node_occured(calc_alg_context);
                }
                if has_nominal_integrated {
                    self.mark_nominal_atmost_restricted_ancestors_as_insufficient(
                        con_des,
                        &mut node,
                        calc_alg_context,
                    );
                }
                if ancestor_possibly_insufficient {
                    self.mark_atmost_restricted_ancestors_as_insufficient(
                        con_des,
                        successor,
                        &creation_roles,
                        &mut node,
                        calc_alg_context,
                    );
                    self.update_direct_adding_individual_status_flags(
                        node,
                        F::INDSATFLAGCARDINALITYPROPLEMATIC,
                        calc_alg_context,
                    );
                }
                let clashed = {
                    let sn = calc_alg_context.process_context().sat_node(node);
                    sn.direct_status_flags.has_clashed_flag()
                        || sn.indirect_status_flags.has_clashed_flag()
                };
                if clashed {
                    break;
                }
            }

            // 2. CCT_FORALL: recheck untested (late copy / probe / previously
            //    non-dependent-insufficient) or grown nodes.
            if !forall_descs.is_empty()
                && !calc_alg_context
                    .process_context()
                    .sat_node(node)
                    .propagated_direct_status_flags
                    .has_insufficient_flag()
            {
                for &con_des in &forall_descs {
                    let (concept, role, is_data_role) = {
                        let concept = calc_alg_context
                            .process_context()
                            .con_sat_desc(con_des)
                            .get_concept();
                        let role = calc_alg_context.ontology_arenas().concept(concept).get_role();
                        let is_data = role.is_some()
                            && calc_alg_context.ontology_arenas().role(role).is_data_role();
                        (concept, role, is_data)
                    };
                    let role_succ_data = if !is_data_role && current_linked.is_some() {
                        calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_hash(current_linked)
                            .role_succ_data_hash
                            .get(&role)
                            .copied()
                            .filter(|d| d.is_some())
                    } else {
                        None
                    };
                    if !is_data_role && role_succ_data.is_none() {
                        continue;
                    }
                    let role_post_reopen_succ = role_succ_data.is_some_and(|d| {
                        let last = calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_data(d)
                            .get_last_successor_link_data();
                        last.is_some() && last.index() >= succ_watermark
                    });
                    if !linked_stale
                        && !role_post_reopen_succ
                        && (test_set.is_some_and(|ts| {
                            calc_alg_context
                                .process_context()
                                .sat_critical_ind_node_con_test_set(ts)
                                .is_concept_tested_for_individual(concept, node)
                        }) || Self::lane_critical_forall_tested(node, con_des, calc_alg_context))
                    {
                        continue;
                    }
                    if self.is_critical_all_concept_descriptor_insufficient(
                        con_des,
                        &mut node,
                        calc_alg_context,
                    ) {
                        self.insufficient_all_count += 1;
                        self.update_direct_adding_individual_status_flags(
                            node,
                            F::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                        if is_abox_rep {
                            self.update_direct_adding_individual_status_flags(
                                node,
                                F::INDSATFLAGPROPAGATIONINCOMPLETE,
                                calc_alg_context,
                            );
                        }
                        self.set_insufficient_node_occured(calc_alg_context);
                        break;
                    }
                }
            }

            // 3. CCT_EQCANDIDATE: untested late copies / probes.
            if !eqcand_descs.is_empty() {
                for &con_des in &eqcand_descs {
                    let concept = calc_alg_context
                        .process_context()
                        .con_sat_desc(con_des)
                        .get_concept();
                    if test_set.is_some_and(|ts| {
                        calc_alg_context
                            .process_context()
                            .sat_critical_ind_node_con_test_set(ts)
                            .is_concept_tested_for_individual(concept, node)
                    }) {
                        continue;
                    }
                    if self.is_critical_eqcand_concept_descriptor_problematic(
                        con_des,
                        &mut node,
                        calc_alg_context,
                    ) {
                        self.insufficient_eqcand_count += 1;
                        self.update_direct_not_dependent_adding_individual_status_flags(
                            node,
                            F::INDSATFLAGEQCANDPROPLEMATIC,
                            calc_alg_context,
                        );
                        self.set_problematic_eq_candidate_occured(calc_alg_context);
                        break;
                    }
                }
            }

            // 4. CCT_VALUE and CCT_NOMINAL.
            if !valnom_descs.is_empty()
                && !calc_alg_context
                    .process_context()
                    .sat_node(node)
                    .propagated_direct_status_flags
                    .has_insufficient_flag()
            {
                let unattached_abox_template = is_abox_rep && node_nominal.is_none();
                for &(con_des, kind) in &valnom_descs {
                    let insuff = if kind == CCT_VALUE {
                        self.is_critical_value_concept_descriptor_insufficient(
                            con_des,
                            &mut node,
                            calc_alg_context,
                        )
                    } else {
                        self.is_critical_nominal_concept_descriptor_insufficient(
                            con_des,
                            &mut node,
                            calc_alg_context,
                        )
                    };
                    if insuff {
                        if kind == CCT_VALUE {
                            self.insufficient_value_count += 1;
                            self.update_direct_adding_individual_status_flags(
                                node,
                                F::INDSATFLAGINSUFFICIENT,
                                calc_alg_context,
                            );
                            self.set_insufficient_node_occured(calc_alg_context);
                            break;
                        } else {
                            self.insufficient_nominal_count += 1;
                            if unattached_abox_template
                                && self.template_label_free_of_edge_restrictions(
                                    node,
                                    calc_alg_context,
                                )
                            {
                                self.update_direct_not_dependent_adding_individual_status_flags(
                                    node,
                                    F::INDSATFLAGINSUFFICIENT,
                                    calc_alg_context,
                                );
                                self.set_insufficient_node_occured(calc_alg_context);
                            } else {
                                self.update_direct_adding_individual_status_flags(
                                    node,
                                    F::INDSATFLAGINSUFFICIENT,
                                    calc_alg_context,
                                );
                                self.set_insufficient_node_occured(calc_alg_context);
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Decide the pending look-ahead disjunctions. Runs when every queue is
    /// empty, so the probe nodes are saturated. Returns whether anything was
    /// added or flagged.
    ///
    /// * every probe clashed: the node is unsatisfiable (CLASHED);
    /// * one probe did not: its disjunct is a consequence and is added;
    /// * several did not: the ordinary treatment (INSUFFICIENT), or in a
    ///   disjunct-choice pass the first or last surviving disjunct.
    /// A probe that has not clashed may still clash later; the decision is
    /// then only less precise, never wrong, because a clash is never retracted.
    pub fn resolve_or_lookahead(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.or_lookahead_pending.is_empty() {
            return false;
        }
        let mut pending = std::mem::take(&mut self.or_lookahead_pending);
        // Disjunctions inside probes first: what they decide changes the
        // probe, so the node that owns the probe is judged a round later.
        let inner: Vec<_> = pending
            .iter()
            .filter(|(node, _, _)| self.or_lookahead_probe_nodes.contains(node))
            .cloned()
            .collect();
        if !inner.is_empty() && inner.len() < pending.len() {
            pending.retain(|(node, _, _)| !self.or_lookahead_probe_nodes.contains(node));
            self.or_lookahead_pending = pending;
            pending = inner;
        }
        let test_set = calc_alg_context.saturation_critical_individual_node_concept_test_set(true);
        let choice = super::s03::OR_CHOICE.with(|choice| choice.get());
        let clashed = |node: SatNodeId, ctx: &CalculationAlgorithmContextBase| {
            let n = ctx.process_context().sat_node(node);
            n.indirect_status_flags.has_clashed_flag() || n.direct_status_flags.has_clashed_flag()
        };
        let mut changed = false;
        // Disjunct-choice pass: one choice per node and round. The probes of
        // the node's other disjunctions first take in the chosen disjunct.
        let mut chosen: HashSet<SatNodeId> = HashSet::default();
        for (mut node, con_des, probes) in pending {
            if clashed(node, calc_alg_context) {
                continue;
            }
            if chosen.contains(&node) {
                self.or_lookahead_pending.push((node, con_des, probes));
                continue;
            }
            if !self.is_critical_or_concept_descriptor_insufficient(con_des, &mut node, calc_alg_context) {
                // A disjunct arrived in the meantime. In a disjunct-choice
                // pass the probes still show the node with each disjunct.
                if choice.is_some() {
                    calc_alg_context.process_context_mut().or_lookahead_choice_pass = true;
                    calc_alg_context
                        .process_context_mut()
                        .or_lookahead_probes
                        .entry(node)
                        .or_default()
                        .extend(probes.iter().map(|(_, probe)| *probe));
                }
                continue;
            }
            let negation = calc_alg_context.process_context().con_sat_desc(con_des).get_negation();
            let survivors: Vec<NegLink<ConceptId>> = probes
                .iter()
                .filter(|(_, probe)| !clashed(*probe, calc_alg_context))
                .map(|(operand, _)| *operand)
                .collect();
            changed = true;
            if survivors.len() >= 2 {
                calc_alg_context.process_context_mut().or_lookahead_choice_pass = choice.is_some();
                calc_alg_context
                    .process_context_mut()
                    .or_lookahead_probes
                    .entry(node)
                    .or_default()
                    .extend(probes.iter().map(|(_, probe)| *probe));
            }
            let picked = match (survivors.len(), choice) {
                (0, _) => {
                    self.or_lookahead_stats.2 += 1;
                    self.update_direct_adding_individual_status_flags(
                        node,
                        IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCLASHED,
                        calc_alg_context,
                    );
                    None
                }
                (1, _) => {
                    self.or_lookahead_stats.1 += 1;
                    Some(survivors[0])
                }
                (_, Some(pick_last)) => {
                    let concept = calc_alg_context.process_context().con_sat_desc(con_des).get_concept();
                    let pick_last = pick_last ^ super::s03::OR_CHOICE_FLIPPED.with(|flipped| flipped.borrow().contains(&concept));
                    super::s03::OR_CHOICE_FIRED.with(|fired| fired.set(fired.get() + 1));
                    Some(if pick_last { survivors[survivors.len() - 1] } else { survivors[0] })
                }
                (_, None) => None,
            };
            match picked {
                Some(picked) if survivors.len() >= 2 => {
                    if self.apply_disjunct_choice(node, con_des, picked, negation, true, calc_alg_context) {
                        chosen.insert(node);
                    } else {
                        // Waits for its copies; asked again next round.
                        super::s03::OR_CHOICE_FIRED.with(|fired| fired.set(fired.get() - 1));
                        self.or_lookahead_pending.push((node, con_des, probes.clone()));
                    }
                }
                Some(picked) => {
                    self.add_concepts_filtered_to_individual(
                        &[picked],
                        negation,
                        &mut node,
                        calc_alg_context,
                    );
                    // Copies of the node carry its label, so the refutations
                    // hold for them too; they have no critical entry of their
                    // own.
                    let mut visited: HashSet<SatNodeId> = HashSet::default();
                    visited.insert(node);
                    let mut walk = vec![node];
                    while let Some(current) = walk.pop() {
                        let depending: Vec<SatNodeId> = calc_alg_context
                            .process_context()
                            .sat_node(current)
                            .get_copy_depending_individual_node_linker()
                            .iter()
                            .map(|link| link.target)
                            .collect();
                        for mut dependent in depending {
                            if !visited.insert(dependent) {
                                continue;
                            }
                            if self.is_critical_or_concept_descriptor_insufficient(
                                con_des,
                                &mut dependent,
                                calc_alg_context,
                            ) {
                                self.add_concepts_filtered_to_individual(
                                    &[picked],
                                    negation,
                                    &mut dependent,
                                    calc_alg_context,
                                );
                            }
                            walk.push(dependent);
                        }
                    }
                }
                None => {
                    // Unsatisfiable or undecided: the node (if undecided) and
                    // its copies get Konclude's INSUFFICIENT treatment.
                    if survivors.len() >= 2 && !self.or_lookahead_no_common {
                        // Case analysis: the node satisfies one of the
                        // surviving disjuncts, and a probe's label holds only
                        // consequences of the node's label plus its disjunct.
                        // What every surviving probe has is a consequence of
                        // the node itself.
                        let alive: Vec<SatNodeId> = probes
                            .iter()
                            .filter(|(_, probe)| !clashed(*probe, calc_alg_context))
                            .map(|(_, probe)| *probe)
                            .collect();
                        let label_of = |n: SatNodeId, ctx: &CalculationAlgorithmContextBase| {
                            ctx.process_context().sat_node(n).reapply_con_sat_label_set
                        };
                        let node_label = label_of(node, calc_alg_context);
                        let mut common: Vec<(ConceptId, bool)> = Vec::new();
                        let first_label = label_of(alive[0], calc_alg_context);
                        if first_label.is_some() && alive.iter().all(|p| label_of(*p, calc_alg_context).is_some()) {
                            // w6: the chain (newest first), then the automaton
                            // members of the label (none when the lane is off).
                            let first_label_descriptors = calc_alg_context
                                .process_context()
                                .sat_label_descriptors_until(
                                    first_label,
                                    ConceptSaturationDescriptorId::NONE,
                                );
                            for descriptor in first_label_descriptors {
                                let (concept, neg) = {
                                    let value = calc_alg_context.process_context().con_sat_desc(descriptor);
                                    (value.get_concept(), value.get_negation())
                                };
                                if node_label.is_some()
                                    && Self::sat_label_set_contains_concept_get_negation(node_label, concept, calc_alg_context) == Some(neg)
                                {
                                    continue;
                                }
                                if alive[1..].iter().all(|p| {
                                    Self::sat_label_set_contains_concept_get_negation(
                                        label_of(*p, calc_alg_context), concept, calc_alg_context) == Some(neg)
                                }) {
                                    common.push((concept, neg));
                                }
                            }
                        }
                        if !common.is_empty() {
                            self.or_lookahead_common += common.len() as u64;
                            let mut targets = vec![node];
                            let mut visited: HashSet<SatNodeId> = HashSet::default();
                            visited.insert(node);
                            let mut walk = vec![node];
                            while let Some(current) = walk.pop() {
                                let depending: Vec<SatNodeId> = calc_alg_context
                                    .process_context()
                                    .sat_node(current)
                                    .get_copy_depending_individual_node_linker()
                                    .iter()
                                    .map(|link| link.target)
                                    .collect();
                                for mut dependent in depending {
                                    if !visited.insert(dependent) {
                                        continue;
                                    }
                                    if self.is_critical_or_concept_descriptor_insufficient(
                                        con_des, &mut dependent, calc_alg_context) {
                                        targets.push(dependent);
                                    }
                                    walk.push(dependent);
                                }
                            }
                            for mut target in targets {
                                for (concept, neg) in &common {
                                    self.add_concept_filtered_to_individual(*concept, *neg, &mut target, calc_alg_context);
                                }
                            }
                        }
                    }
                    if !survivors.is_empty() {
                        self.insufficient_or_count += 1;
                        // As in the ordinary treatment: not to the copies,
                        // which are tested one by one below.
                        self.update_direct_not_dependent_adding_individual_status_flags(
                            node,
                            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                    }
                    self.set_insufficient_node_occured(calc_alg_context);
                    // The copies of the node have no critical entry of their
                    // own. A copy may refute a disjunct the node cannot, so
                    // each unresolved copy gets its own look-ahead; where
                    // that is not possible, the ordinary flag.
                    let copies: Vec<SatNodeId> = if survivors.len() >= 2 {
                        calc_alg_context
                            .process_context()
                            .sat_node(node)
                            .get_copy_depending_individual_node_linker()
                            .iter()
                            .filter(|link| link.negated)
                            .map(|link| link.target)
                            .collect()
                    } else {
                        Vec::new()
                    };
                    if survivors.len() < 2 {
                        self.add_critical_or_concept_tested_for_dependent_nodes(
                            con_des, CCT_DISJUNCTION, &mut node, test_set, calc_alg_context);
                    }
                    for mut copy in copies {
                        if !self.is_critical_or_concept_descriptor_insufficient(con_des, &mut copy, calc_alg_context) {
                            continue;
                        }
                        if self.start_or_lookahead(con_des, copy, calc_alg_context) {
                            continue;
                        }
                        self.update_direct_not_dependent_adding_individual_status_flags(
                            copy,
                            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                            calc_alg_context,
                        );
                        self.add_critical_or_concept_tested_for_dependent_nodes(
                            con_des, CCT_DISJUNCTION, &mut copy, test_set, calc_alg_context);
                    }
                }
            }
        }
        // Entries put back above, or started for copies, need another round.
        changed || !self.or_lookahead_pending.is_empty()
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::addCriticalConceptDescriptor`
    /// (cpp 3386–3406).
    pub fn add_critical_concept_descriptor(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        concept_type: Cint64,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if self.track_critical_concepts {
            match concept_type {
                CCT_ATMOST => {
                    self.has_critical_atmost = true;
                    let (concept, neg) = {
                        let d = calc_alg_context.process_context().con_sat_desc(con_des);
                        (d.get_concept(), d.get_negation())
                    };
                    let (role, allowed) = {
                        let c = calc_alg_context.ontology_arenas().concept(concept);
                        (c.get_role(), c.get_parameter() - Cint64::from(neg))
                    };
                    if allowed <= 0 {
                        self.has_critical_zero_atmost = true;
                    }
                    if role.is_some() {
                        if calc_alg_context.ontology_arenas().role(role).is_data_role() {
                            self.has_critical_data_atmost = true;
                        } else {
                            self.critical_atmost_roles.insert(role);
                        }
                    }
                }
                CCT_FORALL => {
                    self.has_critical_forall = true;
                    let concept = calc_alg_context
                        .process_context()
                        .con_sat_desc(con_des)
                        .get_concept();
                    let role = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_role();
                    if role.is_some() {
                        if calc_alg_context.ontology_arenas().role(role).is_data_role() {
                            self.has_critical_data_forall = true;
                        } else {
                            self.critical_forall_roles.insert(role);
                        }
                    }
                }
                CCT_EQCANDIDATE => {
                    self.has_critical_eqcand = true;
                }
                CCT_VALUE | CCT_NOMINAL => {
                    self.has_critical_value_nominal = true;
                }
                _ => {}
            }
        }
        if self.conf_add_critical_concepts_to_queues {
            // STATINC(SATURATIONCRITICALADDCOUNT, calcAlgContext);
            if let Some(queue_type) = Self::critical_concept_queue_type(concept_type) {
                let con_des_pro_linker_payload =
                    self.create_concept_saturation_process_linker(calc_alg_context);
                let con_des_pro_linker =
                    ConceptSaturationProcessLinkerId::new(con_des_pro_linker_payload.raw);
                calc_alg_context
                    .process_context_mut()
                    .con_sat_proc_linker_mut(con_des_pro_linker)
                    .init_concept_saturation_process_linker(con_des);

                let queues = calc_alg_context
                    .process_context_mut()
                    .sat_node_ext_critical_concept_type_queues(*indi_proc_sat_node, true);
                let critical_concept_queue = calc_alg_context
                    .process_context_mut()
                    .critical_sat_concept_type_queues_get_critical_saturation_concept_queue(
                        queues, queue_type, true,
                    );
                calc_alg_context
                    .process_context_mut()
                    .critical_sat_concept_queue_add_critical_concept_descriptor_linker(
                        critical_concept_queue,
                        con_des_pro_linker,
                    );

                let process_node_queued = calc_alg_context
                    .process_context()
                    .critical_sat_concept_type_queues(queues)
                    .is_process_node_queued();
                if !process_node_queued {
                    let critical_ind_node_proc_queue =
                        calc_alg_context.saturation_critical_individual_node_processing_queue(true);
                    let individual_id = calc_alg_context
                        .process_context()
                        .sat_node(*indi_proc_sat_node)
                        .get_individual_id();
                    calc_alg_context
                        .process_context_mut()
                        .sat_critical_ind_node_proc_queue_mut(critical_ind_node_proc_queue)
                        .insert_process_individual(*indi_proc_sat_node, individual_id);
                    calc_alg_context
                        .process_context_mut()
                        .critical_sat_concept_type_queues_mut(queues)
                        .set_process_node_queued(true);
                }
            }
        }
        if self.conf_directly_critical_to_insufficient {
            // KONCLUDE-PORT-NOTE[api]: C++ passes the member `mCalcAlgContext` here (an
            //   opaque alias of the threaded context); the port uses the threaded
            //   `calc_alg_context` consistently.
            self.update_direct_adding_individual_status_flags(
                *indi_proc_sat_node,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                calc_alg_context,
            );
            self.set_insufficient_node_occured(calc_alg_context);
        }
    }

    fn critical_concept_queue_type(
        concept_type: Cint64,
    ) -> Option<CriticalSaturationConceptQueueType> {
        match concept_type {
            CCT_FORALL => Some(CriticalSaturationConceptQueueType::Forall),
            CCT_ATMOST => Some(CriticalSaturationConceptQueueType::Atmost),
            CCT_DISJUNCTION => Some(CriticalSaturationConceptQueueType::Disjunction),
            CCT_EQCANDIDATE => Some(CriticalSaturationConceptQueueType::EqCandidate),
            CCT_VALUE => Some(CriticalSaturationConceptQueueType::Value),
            CCT_NOMINAL => Some(CriticalSaturationConceptQueueType::Nominal),
            _ => None,
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::testInsufficientALLConcepts`
    /// (cpp 3412–3458).
    ///
    /// KONCLUDE-PORT-NOTE[api]: a debug-only consistency assertion — it re-collects
    /// linked successors and, for every backward-propagation ALL operand missing from
    /// a successor's label, dumps the saturation model to `saturation-model.txt` and
    /// trips a `bool bug = true` breakpoint. The dump/breakpoint carry no calculus
    /// effect; only the `collectLinkedSuccessorNodes` re-collection is a live leaf.
    pub fn test_insufficient_all_concepts(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // collectLinkedSuccessorNodes(indiProcSatNode, calcAlgContext);
        self.collect_linked_successor_nodes(indi_proc_sat_node, calc_alg_context, INVALID);
        // W4-DEFER[api]: the verification walk over the unported CLinkedRoleSaturationSuccessorHash
        //   / CRoleBackwardSaturationPropagationHash + CSaturationIndividualNodeSuccessorExtensionData
        //   + per-successor CReapplyConceptSaturationLabelSet; on a missing operand it builds the
        //   debug model string (generateExtendedDebugIndiModelStringList), writes saturation-model.txt
        //   and trips `bool bug = true`. Deferred whole — no calculus state change, debug-only.
        //
        //   CLinkedRoleSaturationSuccessorHash* linkedSuccHash = indiProcSatNode->getLinkedRoleSuccessorHash(false);
        //   CRoleBackwardSaturationPropagationHash* backwardPropHash = indiProcSatNode->getRoleBackwardPropagationHash(false);
        //   if (backwardPropHash && linkedSuccHash) { ...for each active successor + backward-prop ALL operand:
        //       if (!succConSet || !succConSet->containsConcept(opConcept, opNegation)) { dump+breakpoint } }
    }

    // =======================================================================
    // Group H — per-descriptor insufficiency tests (cpp 3462–4933)
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalALLConceptDescriptorInsufficient`
    /// (cpp 3462–3578). True iff some `∀r.C` successor (or matching asserted data-role,
    /// or VALUE-nominal connection) lacks a required operand in its saturated label.
    pub fn is_critical_all_concept_descriptor_insufficient(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // STATINC(SATURATIONCRITICALALLCOUNT, calcAlgContext);
        // if (!indiProcSatNode->hasSubstituteIndividualNode()) {
        let has_substitute = calc_alg_context
            .process_context_mut()
            .sat_node_mut(*indi_proc_sat_node)
            .has_substitute_individual_node();
        if !has_substitute {
            // CConcept* concept = conDes->getConcept(); bool conceptNegation = conDes->isNegated();
            let concept = calc_alg_context
                .process_context()
                .con_sat_desc(con_des)
                .get_concept();
            let concept_negation = calc_alg_context
                .process_context()
                .con_sat_desc(con_des)
                .get_negation();
            // CRole* role = concept->getRole();
            let role = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_role();

            // if (role->isDataRole() && indiProcSatNode->getIndividualExtensionData(false)) { ... }
            // KONCLUDE-PORT-NOTE[conservative]: the asserted-data-role walk over
            // CLinkedDataValueAssertionSaturationData is deferred — a data-role ∀ is
            // reported insufficient outright (the C++ returns true exactly when a
            // matching assertion exists; without the walk, assuming "exists" is the
            // sound direction and only defers the subject to the tableau probe).
            if role.is_some() && calc_alg_context.ontology_arenas().role(role).is_data_role() {
                return true;
            }

            // collectLinkedSuccessorNodes(indiProcSatNode, calcAlgContext);
            self.collect_linked_successor_nodes(indi_proc_sat_node, calc_alg_context, INVALID);
            // CLinkedRoleSaturationSuccessorHash* linkedSuccHash = indiProcSatNode->getLinkedRoleSuccessorHash(false);
            let linked_succ_hash =
                IndividualSaturationProcessNode::get_linked_role_successor_hash_in_context(
                    calc_alg_context.process_context_mut(),
                    *indi_proc_sat_node,
                    false,
                );
            if linked_succ_hash.is_some() {
                // CLinkedRoleSaturationSuccessorData* succData = succHash->value(role);
                let succ_data = calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_hash(linked_succ_hash)
                    .role_succ_data_hash
                    .get(&role)
                    .copied();
                if let Some(succ_data) = succ_data.filter(|d| d.is_some()) {
                    let mut indi_succ_datas: Vec<(Cint64, SaturationSuccessorDataId)> =
                        calc_alg_context
                            .process_context()
                            .linked_role_sat_succ_data(succ_data)
                            .succ_node_data_map
                            .iter()
                            .map(|(indi_id, data)| (*indi_id, *data))
                            .collect();
                    if !super::algorithm::preserve_native_successor_iteration() {
                        indi_succ_datas.sort_by_key(|(indi_id, _)| {
                            super::algorithm::successor_iteration_key(0x0901, *indi_id as u64)
                        });
                    }
                    for (_, indi_succ_data) in indi_succ_datas {
                        let (active, value_nominal_connection, succ_node) = {
                            let d = calc_alg_context
                                .process_context()
                                .sat_succ_data(indi_succ_data);
                            (
                                d.active_count >= 1,
                                d.value_nominal_connection,
                                d.get_successor_individual_node(),
                            )
                        };
                        if !active {
                            continue;
                        }
                        if value_nominal_connection {
                            // KONCLUDE-PORT-NOTE[conservative]: the C++ checks the
                            // corrected completion-graph nominal node's label under
                            // isConsistenceDataAvailable (and silently skips without
                            // consistence data — impossible there, saturation runs
                            // after ABox consistency). The getCorrectedNode label walk
                            // is deferred; a VALUE-nominal-connected successor is
                            // reported insufficient outright — sound defer.
                            return true;
                        }
                        // succConSet = succNode->getReapplyConceptSaturationLabelSet(false);
                        let succ_con_set = calc_alg_context
                            .process_context()
                            .sat_node(succ_node)
                            .reapply_con_sat_label_set;
                        let mut operants_contained = succ_con_set.is_some();
                        if operants_contained {
                            let op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_operand_list()
                                .to_vec();
                            for op_linker_it in op_linker {
                                // succConSet->containsConcept(opConcept, opLinker->isNegated() ^ conceptNegation)
                                let contained = Self::sat_label_set_contains_concept_get_negation(
                                    succ_con_set,
                                    op_linker_it.target,
                                    calc_alg_context,
                                ) == Some(op_linker_it.negated ^ concept_negation);
                                if !contained {
                                    operants_contained = false;
                                    break;
                                }
                            }
                        }
                        if !operants_contained {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalORConceptDescriptorInsufficient`
    /// (cpp 3582–3602). True iff NO disjunct (under disjunct-checking-concept
    /// substitution) is present in the node's saturated label.
    ///
    /// KM extension: a disjunction that Konclude's test leaves open counts as
    /// satisfied when two of its disjuncts can be flipped on this node
    /// (`has_two_flip_disjuncts`).
    pub fn is_critical_or_concept_descriptor_insufficient(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if !self.is_critical_or_concept_descriptor_open(con_des, indi_proc_sat_node, calc_alg_context) {
            return false;
        }
        if self.flippable_disjuncts.is_empty() {
            return true;
        }
        !self.has_two_flip_disjuncts(con_des, *indi_proc_sat_node, calc_alg_context)
    }

    /// KM extension. Whether the disjunction `con_des`, open on `node`, has
    /// two different disjuncts that can be flipped there. A disjunct `d` can
    /// be flipped when it is positive and a flippable class name, every name
    /// `S` with a told axiom `d ⊑ S` is in the node's label, and neither `d`
    /// nor `¬d` is. Individual and nominal nodes are left to the ordinary
    /// treatment.
    ///
    /// Why such a disjunction needs no choice (bridge `flippable_disjuncts`
    /// has the conditions on `d`): the only clauses with `d` in the body are
    /// `d(x) → S(x)`, and nothing else in the ontology is antitone in `d`.
    /// Take an interpretation in which every clause holds except such
    /// disjunctions, each violated only at elements that are in every told
    /// `S` of the disjunct chosen for it there. Adding each such element to
    /// its chosen disjunct repairs the disjunctions, keeps every
    /// `d(x) → S(x)` true, and cannot falsify any other clause, because the
    /// flipped names occur in them only in heads. No other symbol changes.
    /// With two disjuncts to choose from, for every class name there is such
    /// a model in which the element is not added to that name: the classes of
    /// the node's element that hold in all models are exactly its label.
    pub fn has_two_flip_disjuncts(
        &self,
        con_des: ConceptSaturationDescriptorId,
        node: SatNodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if self.flippable_disjuncts.is_empty() {
            return false;
        }
        let pc = calc_alg_context.process_context();
        let node_ref = pc.sat_node(node);
        if node_ref.is_abox_individual_representation_node() || node_ref.get_nominal_individual().is_some() {
            return false;
        }
        let label = node_ref.reapply_con_sat_label_set;
        if label.is_none() {
            return false;
        }
        let (concept, concept_negation) = {
            let d = pc.con_sat_desc(con_des);
            (d.get_concept(), d.get_negation())
        };
        let operands = calc_alg_context.ontology_arenas().concept(concept).get_operand_list();
        let mut first: Option<ConceptId> = None;
        for operand in operands {
            if operand.negated ^ concept_negation {
                continue;
            }
            let Some(told) = self.flippable_disjuncts.get(&operand.target) else {
                continue;
            };
            if Self::sat_label_set_contains_concept_get_negation(label, operand.target, calc_alg_context).is_some() {
                // `¬d` forbids the flip (and `d` itself means: not open).
                continue;
            }
            if told.iter().all(|&s| {
                Self::sat_label_set_contains_concept_get_negation(label, s, calc_alg_context) == Some(false)
            }) {
                match first {
                    None => first = Some(operand.target),
                    Some(other) if other != operand.target => return true,
                    Some(_) => {}
                }
            }
        }
        false
    }

    /// KM extension. Whether some disjunction in the final label of `node`
    /// is satisfied by a flip only (`has_two_flip_disjuncts`): the element of
    /// such a node is in one more class than its label says.
    pub fn has_flipped_disjunct(&mut self, node: SatNodeId, calc_alg_context: &mut CalculationAlgorithmContextBase) -> bool {
        use super::super::model::op;
        if self.flippable_disjuncts.is_empty() {
            return false;
        }
        let mut disjunctions = Vec::new();
        {
            let pc = calc_alg_context.process_context();
            let label = pc.sat_node(node).reapply_con_sat_label_set;
            if label.is_none() {
                return false;
            }
            let arenas = calc_alg_context.ontology_arenas();
            let mut descriptor = pc.reapply_con_sat_label_set(label).get_concept_saturation_description_linker();
            while descriptor.is_some() {
                let d = pc.con_sat_desc(descriptor);
                let code = arenas.concept(d.get_concept()).get_operator_code();
                if matches!((d.get_negation(), code), (false, op::CCOR) | (true, op::CCAND | op::CCEQ)) {
                    disjunctions.push(descriptor);
                }
                descriptor = d.get_next_concept_desciptor();
            }
        }
        for con_des in disjunctions {
            let mut n = node;
            if self.is_critical_or_concept_descriptor_open(con_des, &mut n, calc_alg_context)
                && self.has_two_flip_disjuncts(con_des, node, calc_alg_context)
            {
                return true;
            }
        }
        false
    }

    /// Konclude's test proper (see `is_critical_or_concept_descriptor_insufficient`).
    pub fn is_critical_or_concept_descriptor_open(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // STATINC(SATURATIONCRITICALORCOUNT, calcAlgContext);
        // CConcept* concept = conDes->getConcept(); bool conceptNegation = conDes->isNegated();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let concept_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        // CReapplyConceptSaturationLabelSet* conSet = indiProcSatNode->getReapplyConceptSaturationLabelSet(false);
        let con_set = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .reapply_con_sat_label_set;
        let debug_target = super::sat_or_debug_tag().is_some_and(|target_tag| {
            let reference = calc_alg_context
                .process_context()
                .sat_node(*indi_proc_sat_node)
                .get_saturation_concept_reference_linking();
            reference.is_some()
                && calc_alg_context
                    .ontology_arenas()
                    .concept(
                        calc_alg_context
                            .process_context()
                            .extended_con_ref_linking_data(reference)
                            .get_saturation_concept(),
                    )
                    .get_concept_tag()
                    == target_tag
        });
        if con_set.is_some() {
            let own_nominal = {
                let node_ref = calc_alg_context.process_context().sat_node(*indi_proc_sat_node);
                if node_ref.is_abox_individual_representation_node() {
                    node_ref.get_nominal_individual()
                } else {
                    super::super::model::IndividualId::NONE
                }
            };
            let op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .to_vec();
            for op_linker_it in op_linker {
                let op_concept = op_linker_it.target; // getData()
                let op_concept_negation = op_linker_it.negated ^ concept_negation;

                let mut checking_negation = op_concept_negation;
                let op_checking_concept = self.get_disjunct_checking_concept(
                    op_concept,
                    op_concept_negation,
                    Some(&mut checking_negation),
                    calc_alg_context,
                );

                // conSet->containsConcept(opCheckingConcept, checkingNegation)
                let contained = Self::sat_label_set_contains_concept_get_negation(
                    con_set,
                    op_checking_concept,
                    calc_alg_context,
                ) == Some(checking_negation)
                    || (own_nominal.is_some()
                        && !checking_negation
                        && calc_alg_context
                            .ontology_arenas()
                            .concept(op_checking_concept)
                            .get_operator_code()
                            == super::super::model::op::CCNOMINAL
                        && calc_alg_context
                            .ontology_arenas()
                            .concept(op_checking_concept)
                            .get_nominal_individual()
                            == own_nominal);
                if debug_target {
                    eprintln!(
                        "SAT-OR-CHECK node={} or-tag={} or-neg={} operand-tag={} operand-neg={} checking-tag={} checking-neg={} contained={}",
                        indi_proc_sat_node.raw,
                        calc_alg_context.ontology_arenas().concept(concept).get_concept_tag(),
                        concept_negation,
                        calc_alg_context.ontology_arenas().concept(op_concept).get_concept_tag(),
                        op_concept_negation,
                        calc_alg_context
                            .ontology_arenas()
                            .concept(op_checking_concept)
                            .get_concept_tag(),
                        checking_negation,
                        contained,
                    );
                }
                if contained {
                    return false;
                }
            }
        }
        if debug_target {
            eprintln!(
                "SAT-OR-CHECK-INSUFFICIENT node={} or-tag={}",
                indi_proc_sat_node.raw,
                calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_concept_tag(),
            );
        }
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalEQCANDConceptDescriptorProblematic`
    /// (cpp 3606–3622). Like the OR test but without disjunct-checking substitution:
    /// problematic iff NO operand is present in the node's saturated label.
    pub fn is_critical_eqcand_concept_descriptor_problematic(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // STATINC(SATURATIONCRITICALORCOUNT, calcAlgContext);
        // CConcept* concept = conDes->getConcept(); bool conceptNegation = conDes->isNegated();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let concept_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        // CReapplyConceptSaturationLabelSet* conSet = indiProcSatNode->getReapplyConceptSaturationLabelSet(false);
        let con_set = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .reapply_con_sat_label_set;
        if con_set.is_some() {
            let own_nominal = {
                let node_ref = calc_alg_context.process_context().sat_node(*indi_proc_sat_node);
                if node_ref.is_abox_individual_representation_node() {
                    node_ref.get_nominal_individual()
                } else {
                    super::super::model::IndividualId::NONE
                }
            };
            let op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .to_vec();
            for op_linker_it in op_linker {
                // conSet->containsConcept(opConcept, opLinker->isNegated() ^ conceptNegation)
                let op_negation = op_linker_it.negated ^ concept_negation;
                let contained = Self::sat_label_set_contains_concept_get_negation(
                    con_set,
                    op_linker_it.target,
                    calc_alg_context,
                ) == Some(op_negation)
                    || (own_nominal.is_some()
                        && !op_negation
                        && calc_alg_context
                            .ontology_arenas()
                            .concept(op_linker_it.target)
                            .get_operator_code()
                            == super::super::model::op::CCNOMINAL
                        && calc_alg_context
                            .ontology_arenas()
                            .concept(op_linker_it.target)
                            .get_nominal_individual()
                            == own_nominal);
                if contained {
                    return false;
                }
            }
        }
        true
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalATMOSTConceptDescriptorInsufficient`
    /// (cpp 3625–3770). The SHIQ-hard cardinality test: counts the relevant `≤n r.C`
    /// successors, attempts trivial / detailed cardinality merging, and reports
    /// whether the unmergeable cardinality exceeds the bound (insufficient) or meets
    /// it (ancestor possibly critical), surfacing the functionally-restricted
    /// successor for the bound==1 case.
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: the C++ out-params
    /// `bool& ancestorPossiblyCriticalFlag`, `CIndividualSaturationProcessNode*& functionallyRestrictedSuccessorNode`
    /// and `CXNegLinker<CRole*>*& functionallyRestrictedSuccessorCreationRoleLinker`
    /// become `&mut bool`, `&mut SatNodeId` and `&mut Cint64` (the role-linker chain
    /// is an unported satellite, carried as an opaque `Cint64` handle).
    pub fn is_critical_atmost_concept_descriptor_insufficient(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        ancestor_possibly_critical_flag: &mut bool,
        functionally_restricted_successor_node: &mut SatNodeId,
        functionally_restricted_successor_creation_role_linker: &mut Vec<NegLink<RoleId>>,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // STATINC(SATURATIONCRITICALATMOSTCOUNT, calcAlgContext);
        let (concept, concept_negation) = {
            let con_des_ref = calc_alg_context.process_context().con_sat_desc(con_des);
            (con_des_ref.get_concept(), con_des_ref.get_negation())
        };
        // CRole* role = concept->getRole();
        // cint64 allowedCardinality = concept->getParameter() - 1*conceptNegation;
        let (role, allowed_cardinality) = {
            let concept_ref = calc_alg_context.ontology_arenas().concept(concept);
            (
                concept_ref.get_role(),
                concept_ref.get_parameter() - Cint64::from(concept_negation),
            )
        };
        if allowed_cardinality < 0 {
            return true;
        }
        if allowed_cardinality == 0 {
            *ancestor_possibly_critical_flag = true;
        }
        if role.is_some()
            && Self::sat_node_has_self_edge_for_role(*indi_proc_sat_node, role, calc_alg_context)
        {
            return true;
        }

        let mut found_cardinality: Cint64 = 0;
        // if (!indiProcSatNode->hasSubstituteIndividualNode()) {
        let has_substitute = calc_alg_context
            .process_context_mut()
            .sat_node_mut(*indi_proc_sat_node)
            .has_substitute_individual_node();
        if !has_substitute {
            // if (role->isDataRole() && indiProcSatNode->getIndividualExtensionData(false)) { ... }
            // KONCLUDE-PORT-NOTE[conservative]: the asserted data-value walk over
            // CLinkedDataValueAssertionSaturationData is deferred — a data-role ≤n
            // is reported insufficient outright (the C++ counts matching asserted
            // data roles against the bound; assuming "over the bound" is the sound
            // direction and only defers the subject to the tableau probe).
            if role.is_some() && calc_alg_context.ontology_arenas().role(role).is_data_role() {
                return true;
            }

            // collectLinkedSuccessorNodes(indiProcSatNode, calcAlgContext);
            self.collect_linked_successor_nodes(indi_proc_sat_node, calc_alg_context, INVALID);
            // CLinkedRoleSaturationSuccessorHash* linkedSuccHash = indiProcSatNode->getLinkedRoleSuccessorHash(false);
            let linked_succ_hash =
                IndividualSaturationProcessNode::get_linked_role_successor_hash_in_context(
                    calc_alg_context.process_context_mut(),
                    *indi_proc_sat_node,
                    false,
                );
            if linked_succ_hash.is_some() {
                let mut min_cardinality: Cint64 = 0;
                let mut merging_succ_data_linker =
                    IndividualSaturationSuccessorLinkDataLinkerId::NONE;

                // CLinkedRoleSaturationSuccessorData* succData = succHash->value(role);
                let succ_data = calc_alg_context
                    .process_context()
                    .linked_role_sat_succ_hash(linked_succ_hash)
                    .role_succ_data_hash
                    .get(&role)
                    .copied();
                if let Some(succ_data) = succ_data.filter(|d| d.is_some()) {
                    // if (succData->mSuccCount >= allowedCardinality) {
                    let succ_count = calc_alg_context
                        .process_context()
                        .linked_role_sat_succ_data(succ_data)
                        .succ_count;
                    if succ_count >= allowed_cardinality {
                        let mut last_successor_node = SatNodeId::NONE;
                        let mut last_successor_creation_role_linker: Vec<NegLink<RoleId>> =
                            Vec::new();

                        found_cardinality += self.collect_atmost_concept_relevant_successors(
                            con_des,
                            indi_proc_sat_node,
                            succ_data,
                            &mut merging_succ_data_linker,
                            &mut last_successor_node,
                            &mut last_successor_creation_role_linker,
                            &mut min_cardinality,
                            calc_alg_context,
                        );

                        if allowed_cardinality == 0 && found_cardinality > 0 {
                            if merging_succ_data_linker.is_some() {
                                self.release_individual_saturation_successor_link_data_linker(
                                    merging_succ_data_linker,
                                    calc_alg_context,
                                );
                            }
                            return true;
                        }

                        let mut mergeable_cardinality: Cint64 = 0;
                        if found_cardinality >= allowed_cardinality && found_cardinality > 1 {
                            // check whether some trivial merging is possible
                            let mut remain_mergeable_card_hash: crate::fxhash::FxHashMap<
                                SaturationSuccessorDataId,
                                Cint64,
                            > = crate::fxhash::FxHashMap::default();
                            let mut merge_distint_hash: crate::fxhash::FxHashMap<
                                SaturationSuccessorDataId,
                                Vec<SaturationSuccessorDataId>,
                            > = crate::fxhash::FxHashMap::default();
                            let mut merge_distint_set: crate::fxhash::FxHashSet<(
                                SaturationSuccessorDataId,
                                SaturationSuccessorDataId,
                            )> = crate::fxhash::FxHashSet::default();

                            if merging_succ_data_linker.is_some() {
                                if self.conf_simple_merging_test_for_atmost_critical_testing {
                                    let mut merging_it = merging_succ_data_linker;
                                    while merging_it.is_some()
                                        && found_cardinality - mergeable_cardinality
                                            >= allowed_cardinality
                                    {
                                        let (succ_link_data, next_linker) = {
                                            let linker = calc_alg_context
                                                .process_context()
                                                .indi_sat_succ_link_data_linker(merging_it);
                                            (linker.get_data(), linker.get_next())
                                        };
                                        let link_succ_count = calc_alg_context
                                            .process_context()
                                            .sat_succ_data(succ_link_data)
                                            .succ_count;
                                        if link_succ_count >= 1 {
                                            let max_required_merging_cardinality = found_cardinality
                                                - mergeable_cardinality
                                                - (allowed_cardinality - 1);
                                            let merging_cardinality = self
                                                .get_successor_link_simply_mergeable_cardinality_count(
                                                    indi_proc_sat_node,
                                                    succ_link_data,
                                                    merging_succ_data_linker,
                                                    &mut remain_mergeable_card_hash,
                                                    role,
                                                    max_required_merging_cardinality,
                                                    &mut merge_distint_hash,
                                                    &mut merge_distint_set,
                                                    calc_alg_context,
                                                );
                                            let remaining_cardinality =
                                                link_succ_count - merging_cardinality;
                                            remain_mergeable_card_hash
                                                .insert(succ_link_data, remaining_cardinality);
                                            mergeable_cardinality += merging_cardinality;
                                        }
                                        merging_it = next_linker;
                                    }
                                }

                                if self.conf_detailed_merging_test_for_atmost_critical_testing
                                    && found_cardinality - mergeable_cardinality
                                        >= allowed_cardinality
                                    && found_cardinality - mergeable_cardinality
                                        <= allowed_cardinality * 2
                                {
                                    let mut merging_it = merging_succ_data_linker;
                                    while merging_it.is_some()
                                        && found_cardinality - mergeable_cardinality
                                            >= allowed_cardinality
                                    {
                                        let (succ_link_data, next_linker) = {
                                            let linker = calc_alg_context
                                                .process_context()
                                                .indi_sat_succ_link_data_linker(merging_it);
                                            (linker.get_data(), linker.get_next())
                                        };
                                        let link_succ_count = calc_alg_context
                                            .process_context()
                                            .sat_succ_data(succ_link_data)
                                            .succ_count;
                                        if link_succ_count >= 1 {
                                            // remainMergeableCardHash->value(succLinkData, succLinkData->mSuccCount)
                                            let succ_remaining_cardinality =
                                                *remain_mergeable_card_hash
                                                    .get(&succ_link_data)
                                                    .unwrap_or(&link_succ_count);
                                            if succ_remaining_cardinality > 0 {
                                                let max_required_merging_cardinality =
                                                    found_cardinality
                                                        - mergeable_cardinality
                                                        - (allowed_cardinality - 1);
                                                let merging_cardinality = self
                                                    .get_successor_link_extended_mergeable_cardinality_count(
                                                        indi_proc_sat_node,
                                                        succ_link_data,
                                                        None,
                                                        next_linker,
                                                        &mut remain_mergeable_card_hash,
                                                        role,
                                                        max_required_merging_cardinality,
                                                        &mut merge_distint_hash,
                                                        &mut merge_distint_set,
                                                        calc_alg_context,
                                                    );
                                                if merging_cardinality > 0 {
                                                    let new_succ_card = succ_remaining_cardinality
                                                        .max(merging_cardinality);
                                                    remain_mergeable_card_hash
                                                        .insert(succ_link_data, new_succ_card);
                                                    let removed_succ_card =
                                                        succ_remaining_cardinality
                                                            .min(merging_cardinality);
                                                    mergeable_cardinality += removed_succ_card;
                                                }
                                            }
                                        }
                                        merging_it = next_linker;
                                    }
                                }
                            }
                            if merging_succ_data_linker.is_some() {
                                self.release_individual_saturation_successor_link_data_linker(
                                    merging_succ_data_linker,
                                    calc_alg_context,
                                );
                            }
                        }

                        if found_cardinality - mergeable_cardinality == allowed_cardinality
                            || min_cardinality >= allowed_cardinality
                        {
                            *ancestor_possibly_critical_flag = true;
                            if allowed_cardinality == 1
                                && mergeable_cardinality == 0
                                && found_cardinality <= 1
                            {
                                *functionally_restricted_successor_node = last_successor_node;
                                *functionally_restricted_successor_creation_role_linker =
                                    last_successor_creation_role_linker;
                            }
                        }
                        if found_cardinality - mergeable_cardinality > allowed_cardinality
                            || min_cardinality > allowed_cardinality
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalNOMINALConceptDescriptorInsufficient`
    /// (cpp 4843–4873). True iff the cached completion-graph nominal node carries a
    /// non-deterministic concept (beyond the deterministic prefix) that the saturated
    /// node label lacks — or the nominal node / consistence data is unavailable.
    pub fn is_critical_nominal_concept_descriptor_insufficient(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if con_des.is_none()
            || con_des.index() >= calc_alg_context.process_context().con_sat_desc_count()
            || indi_proc_sat_node.is_none()
            || indi_proc_sat_node.index() >= calc_alg_context.process_context().sat_node_count()
        {
            return true;
        }
        let (concept, con_negation) = {
            let desc = calc_alg_context.process_context().con_sat_desc(con_des);
            (desc.get_concept(), desc.get_negation())
        };
        if concept.is_none()
            || concept.index() >= calc_alg_context.ontology_arenas().concept_count() as usize
        {
            return true;
        }
        let nominal = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_nominal_individual();
        let node_ref = calc_alg_context.process_context().sat_node(*indi_proc_sat_node);
        if !con_negation
            && node_ref.is_abox_individual_representation_node()
            && nominal.is_some()
            && node_ref.get_nominal_individual() == nominal
        {
            return false;
        }
        // Native-ABox bridge equivalent of Konclude's cached deterministic /
        // non-deterministic consistency task pair. The snapshot stores exactly
        // the non-deterministic prefix before the deterministic label head.
        // Every prefix literal must already occur in this saturation label.
        if let Some(prefixes) = self
            .native_consistency_nominal_nondeterministic_prefix
            .as_ref()
        {
            if nominal.is_none()
                || nominal.index() >= calc_alg_context.ontology_arenas().individual_count() as usize
            {
                return true;
            }
            let nominal_id = calc_alg_context
                .ontology_arenas()
                .individual(nominal)
                .get_individual_id();
            let prefix = prefixes.get(&nominal_id);
            if prefix.is_some_and(Vec::is_empty) {
                return false;
            }

            let label = calc_alg_context
                .process_context()
                .sat_node(*indi_proc_sat_node)
                .reapply_con_sat_label_set;
            if label.is_none() {
                return true;
            }
            let mut saturated = HashSet::default();
            let mut descriptor = calc_alg_context
                .process_context()
                .reapply_con_sat_label_set(label)
                .get_concept_saturation_description_linker();
            let mut walked = 0usize;
            while descriptor.is_some() {
                if descriptor.index() >= calc_alg_context.process_context().con_sat_desc_count()
                    || walked > calc_alg_context.process_context().con_sat_desc_count()
                {
                    return true;
                }
                let descriptor_ref = calc_alg_context.process_context().con_sat_desc(descriptor);
                saturated.insert((descriptor_ref.get_concept(), descriptor_ref.get_negation()));
                descriptor = descriptor_ref.get_next_concept_desciptor();
                walked += 1;
            }
            // w6: the automaton members of the label are not in the chain
            // (none when the lane is off).
            for lane_descriptor in calc_alg_context
                .process_context()
                .sat_label_lane_descriptors(label)
            {
                let descriptor_ref = calc_alg_context.process_context().con_sat_desc(lane_descriptor);
                saturated.insert((descriptor_ref.get_concept(), descriptor_ref.get_negation()));
            }
            return native_nominal_prefix_is_insufficient(
                Some(prefixes),
                nominal_id,
                Some(&saturated),
            );
        }

        // CConcept* concept = conDes->getConcept(); CRole* role = concept->getRole();
        // CIndividual* nominal = concept->getNominalIndividual(); cint64 nominalID = nominal->getIndividualID();
        // if (isConsistenceDataAvailable(calcAlgContext)) {
        if self.is_consistence_data_available(calc_alg_context) {
            // W4-DEFER[api]: `concept->getNominalIndividual()->getIndividualID()` is an unported
            //   `CConcept`/`CIndividual` deref, so `nominalID` (the getCorrectedNode key) is deferred;
            //   the body then walks the cached det/non-det completion-graph nominal nodes:
            //   detNominalProcessNode = getCorrectedNode(nominalID, mDetCachedCGIndiVector, mCalcAlgContext);
            //   if (!detNominalProcessNode) return true;
            //   nonDetNominalProcessNode = getCorrectedNode(nominalID, mNonDetCachedCGIndiVector, mCalcAlgContext);
            //   detNominalReapplyConSet = detNominalProcessNode->getReapplyConceptLabelSet(false);
            //   nonDetNominalReapplyConSet = nonDetNominalProcessNode->getReapplyConceptLabelSet(false);
            //   satIndiNodeConSet = indiProcSatNode->getReapplyConceptSaturationLabelSet(false);
            //   lastDetConDesIt = detNominalReapplyConSet->getAddingSortedConceptDescriptionLinker();
            //   for (conDesIt = nonDetNominalReapplyConSet->getAddingSortedConceptDescriptionLinker();
            //        conDesIt && conDesIt != lastDetConDesIt; conDesIt = conDesIt->getNext())
            //       if (!satIndiNodeConSet->containsConcept(conDesIt->getConcept(), conDesIt->isNegated())) return true;
            //   return false;
            //   Live leaf: `self.get_corrected_node` (group C) over the cached det/non-det
            //   CG vectors `det_cached_cg_indi_vector` / `non_det_cached_cg_indi_vector`; the
            //   label sets + `containsConcept` are unported satellites.
            //
            // KONCLUDE-PORT-NOTE[conservative]: the deferred verdict must be
            // INSUFFICIENT (true), not the C++ all-checks-passed default (false):
            // assuming the cached nominal node carries no extra non-deterministic
            // concept without actually checking would let a nominal-dependent node
            // complete SAT-certain — unsound. Sound defer instead.
            let _ = (con_des, *indi_proc_sat_node);
            true
        } else {
            true
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::isCriticalVALUEConceptDescriptorInsufficient`
    /// (cpp 4876–4933). Inspects the cached non-deterministic nominal node's reapply
    /// role-successor hash for super-role re-applications whose ALL/AQALL/SOME operands
    /// (deterministically held on the nominal) are not yet propagated into the saturated
    /// node — surfacing missing automaton transitions where needed.
    pub fn is_critical_value_concept_descriptor_insufficient(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // CConcept* concept = conDes->getConcept(); CRole* role = concept->getRole();
        // CIndividual* nominal = concept->getNominalIndividual(); cint64 nominalID = nominal->getIndividualID();
        // if (isConsistenceDataAvailable(calcAlgContext)) {
        if self.is_consistence_data_available(calc_alg_context) {
            // W4-DEFER[api]: walks the cached non-det nominal node's CReapplyRoleSuccessorHash
            //   over each non-inverse super-role of `role`; for a deterministically-held,
            //   non-negated reapply concept it returns true on a PROPAGATION_ALL trigger, on a
            //   missing ALL/AQALL (or ¬SOME) operand in the saturated node label, or on an
            //   unhandled operator code; an AQAND trigger calls the sibling
            //   `testAutomateTransitionOperandsAddable`. The `CConcept`/`CRole`/`CIndividual`
            //   derefs, the getCorrectedNode label sets, the CReapplyRoleSuccessorHash reapply
            //   iterator and the CConceptOperator flag tests are unported satellites. Faithful body:
            //
            //   detNominalProcessNode = getCorrectedNode(nominalID, mDetCachedCGIndiVector, mCalcAlgContext);
            //   if (detNominalProcessNode) {
            //       nonDetNominalProcessNode = getCorrectedNode(nominalID, mNonDetCachedCGIndiVector, mCalcAlgContext);
            //       detNominalReapplyConSet = detNominalProcessNode->getReapplyConceptLabelSet(false);
            //       nonDetNominalReapplyRoleSuccHash = nonDetNominalProcessNode->getReapplyRoleSuccessorHash(false);
            //       satIndiNodeConSet = indiProcSatNode->getReapplyConceptSaturationLabelSet(false);
            //       if (nonDetNominalReapplyRoleSuccHash) for (superRoleIt : role->getIndirectSuperRoleList()) if (!inversed) {
            //           for (reapplyDes : nonDetNominalReapplyRoleSuccHash->getRoleReapplyIterator(superRole)) {
            //               reapplyConDes = reapplyDes->getConceptDescriptor(); reapplyConcept = reapplyConDes->getConcept();
            //               if (!reapplyConDes->isNegated() && detNominalReapplyConSet->containsConcept(reapplyConcept, false)) {
            //                   reapplyConceptOperator = reapplyConcept->getConceptOperator();
            //                   if (CCFS_PROPAGATION_ALL_TYPE) return true;
            //                   else if (CCFS_ALL_AQALL_TYPE || (negated && CCSOME))
            //                       for (op : reapplyConcept->getOperandList())
            //                           if (!satIndiNodeConSet->containsConcept(op, op.neg ^ reapplyNeg)) return true;
            //                   else if (CCFS_AQAND_TYPE) testAutomateTransitionOperandsAddable(indiProcSatNode, reapplyConcept, role, mCalcAlgContext);
            //                   else return true;
            //                   return false;
            //               }
            //           }
            //       }
            //   }
            //   return false;
            //   Live leaves: `self.get_corrected_node` (group C), `self.test_automate_transition_operands_addable`
            //   (group D, s03).
            //
            // KONCLUDE-PORT-NOTE[conservative]: the deferred verdict must be
            // INSUFFICIENT (true), not the C++ all-checks-passed default (false):
            // assuming no super-role reapplication is pending on the cached nominal
            // node without walking it would let a VALUE-connected node complete
            // SAT-certain — unsound. Sound defer instead.
            let _ = (con_des, *indi_proc_sat_node);
            true
        } else {
            true
        }
    }

    // =======================================================================
    // Group I — disjunct common-concept extraction (cpp 4936–5018)
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::updateExtractDisjunctCommonConcept`
    /// (cpp 4936–4965). Re-scans each tracked disjunct node's newly-added saturation
    /// descriptors and, when a concept's common-occurrence count across all disjuncts
    /// reaches the disjunct count, folds it into the disjunction node's label (the OR
    /// over-approximation common-concept extraction).
    pub fn update_extract_disjunct_common_concept(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CSaturationConceptDataItem* conceptSatItem = (CSaturationConceptDataItem*)indiProcSatNode->getSaturationConceptReferenceLinking();
        // CConcept* disjunctionConcept = conceptSatItem->getSaturationConcept();
        // bool disjunctionNegation = conceptSatItem->getSaturationNegation();
        // CSortedNegLinker<CConcept*>* disjunctConceptLinker = disjunctionConcept->getOperandList();
        // CSaturationDisjunctCommonConceptExtractionData* extractionData = indiProcSatNode->getDisjunctCommonConceptExtractionData(false);
        let (node_concept, node_concept_tag) = {
            let item = calc_alg_context
                .process_context()
                .sat_node(*indi_proc_sat_node)
                .get_saturation_concept_reference_linking();
            if item.is_some()
                && item.index()
                    < calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data_count()
            {
                let concept = calc_alg_context
                    .process_context()
                    .extended_con_ref_linking_data(item)
                    .get_saturation_concept();
                (
                    Some(concept),
                    Some(
                        calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_concept_tag(),
                    ),
                )
            } else {
                (None, None)
            }
        };
        let debug = node_concept
            .map(|concept| sat_common_debug_matches(concept, calc_alg_context))
            .unwrap_or(false);
        let extraction_data = calc_alg_context
            .process_context_mut()
            .sat_node_ext_disjunct_common_concept_extraction_data(*indi_proc_sat_node, false);
        if extraction_data.is_some() {
            let mut scanned = 0usize;
            let mut added = 0usize;
            let mut common_ops: std::collections::BTreeMap<Cint64, usize> =
                std::collections::BTreeMap::new();
            let (target_copy_node, target_copy_head) = {
                let target_node = calc_alg_context.process_context().sat_node(*indi_proc_sat_node);
                let copy_node = target_node.get_copy_individual_node();
                let target_label = target_node.reapply_con_sat_label_set;
                let head = if copy_node.is_some() && target_label.is_some() {
                    let copy_label = calc_alg_context
                        .process_context()
                        .sat_node(copy_node)
                        .reapply_con_sat_label_set;
                    if copy_label.is_some() {
                        let candidate = calc_alg_context
                            .process_context()
                            .reapply_con_sat_label_set(copy_label)
                            .get_concept_saturation_description_linker();
                        if candidate.is_some() {
                            let desc = calc_alg_context.process_context().con_sat_desc(candidate);
                            if Self::sat_label_set_contains_concept_get_negation(
                                target_label,
                                desc.get_concept(),
                                calc_alg_context,
                            ) == Some(desc.get_negation())
                            {
                                candidate
                            } else {
                                ConceptSaturationDescriptorId::NONE
                            }
                        } else {
                            ConceptSaturationDescriptorId::NONE
                        }
                    } else {
                        ConceptSaturationDescriptorId::NONE
                    }
                } else {
                    ConceptSaturationDescriptorId::NONE
                };
                (copy_node, head)
            };
            let mut extraction_linker = calc_alg_context
                .process_context()
                .sat_disjunct_common_concept_extraction_data(extraction_data)
                .get_disjunct_individual_node_extraction_linker();
            while extraction_linker.is_some() {
                let (disjunct_node, last_examined, next_linker) = {
                    let linker = calc_alg_context
                        .process_context()
                        .sat_disjunct_extraction_linker(extraction_linker);
                    (
                        linker.get_disjunct_individual_saturation_process_node(),
                        linker.get_last_examined_concept_saturation_descriptor(),
                        linker.get_next(),
                    )
                };
                let label_set = calc_alg_context
                    .process_context_mut()
                    .sat_node_reapply_concept_saturation_label_set(disjunct_node, false);
                if label_set.is_some() {
                    let shared_copy_head = if target_copy_head.is_some()
                        && calc_alg_context
                            .process_context()
                            .sat_node(disjunct_node)
                            .get_copy_individual_node()
                            == target_copy_node
                    {
                        target_copy_head
                    } else {
                        ConceptSaturationDescriptorId::NONE
                    };
                    let mut node_scanned = 0usize;
                    let mut node_ops: std::collections::BTreeMap<Cint64, usize> =
                        std::collections::BTreeMap::new();
                    let new_last = calc_alg_context
                        .process_context()
                        .reapply_con_sat_label_set(label_set)
                        .get_concept_saturation_description_linker();
                    calc_alg_context
                        .process_context_mut()
                        .sat_disjunct_extraction_linker_mut(extraction_linker)
                        .set_last_examined_concept_saturation_descriptor(new_last);
                    let mut descriptor = new_last;
                    while descriptor.is_some()
                        && descriptor != last_examined
                        && descriptor != shared_copy_head
                    {
                        scanned += 1;
                        node_scanned += 1;
                        let (concept, negation, next) = {
                            let value = calc_alg_context.process_context().con_sat_desc(descriptor);
                            (
                                value.get_concept(),
                                value.get_negation(),
                                value.get_next_concept_desciptor(),
                            )
                        };
                        let concept_tag = calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_concept_tag();
                        if debug
                            && calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_operator_code()
                                == super::super::model::op::CCIMPL
                        {
                            let operands = calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_operand_list()
                                .iter()
                                .map(|operand| {
                                    let target =
                                        calc_alg_context.ontology_arenas().concept(operand.target);
                                    format!(
                                        "{}{}:{}",
                                        if operand.negated { "-" } else { "+" },
                                        target.get_concept_tag(),
                                        target.get_operator_code(),
                                    )
                                })
                                .collect::<Vec<_>>()
                                .join(",");
                            eprintln!(
                                "SAT-COMMON-IMPL node={} concept={} neg={} operands=[{}]",
                                disjunct_node.raw, concept_tag, negation, operands,
                            );
                        }
                        *node_ops
                            .entry(
                                calc_alg_context
                                    .ontology_arenas()
                                    .concept(concept)
                                    .get_operator_code(),
                            )
                            .or_default() += 1;
                        let common = {
                            calc_alg_context
                                .process_context_mut()
                                .sat_disjunct_common_concept_extraction_data_mut(extraction_data)
                                .get_saturation_disjunct_common_concept_count_hash_mut()
                                .inc_common_concept_count_for_value_return_max_reached(
                                    concept,
                                    negation,
                                    concept_tag,
                                )
                        };
                        if common {
                            added += 1;
                            let common_op = calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_operator_code();
                            *common_ops.entry(common_op).or_default() += 1;
                            if debug
                                && matches!(
                                    common_op,
                                    super::super::model::op::CCATOM
                                        | super::super::model::op::CCSUB
                                        | super::super::model::op::CCSOME
                                        | super::super::model::op::CCAQSOME
                                        | super::super::model::op::CCIMPLTRIG
                                        | super::super::model::op::CCSELF
                                )
                            {
                                let common_concept =
                                    calc_alg_context.ontology_arenas().concept(concept);
                                let operands = common_concept
                                    .get_operand_list()
                                    .iter()
                                    .map(|operand| {
                                        let target = calc_alg_context
                                            .ontology_arenas()
                                            .concept(operand.target);
                                        format!(
                                            "{}{}:{}",
                                            if operand.negated { "-" } else { "+" },
                                            target.get_concept_tag(),
                                            target.get_operator_code(),
                                        )
                                    })
                                    .collect::<Vec<_>>()
                                    .join(",");
                                eprintln!(
                                    "SAT-COMMON-DETAIL op={} concept={} neg={} role={} operands=[{}]",
                                    common_op,
                                    concept_tag,
                                    negation,
                                    if common_concept.get_role().is_some() {
                                        calc_alg_context
                                            .ontology_arenas()
                                            .role(common_concept.get_role())
                                            .get_role_tag()
                                    } else {
                                        -1
                                    },
                                    operands,
                                );
                            }
                            self.add_concept_filtered_to_individual(
                                concept,
                                negation,
                                indi_proc_sat_node,
                                calc_alg_context,
                            );
                        }
                        descriptor = next;
                    }
                    // w6: the automaton-lane members of the disjunct's label
                    // that are new since this linker last looked. Each member
                    // is counted once per disjunct (set difference against
                    // the watermark), as each chain descriptor is.
                    let (lane_now, lane_before) = {
                        let pc = calc_alg_context.process_context();
                        (
                            pc.reapply_con_sat_label_set(label_set).lane_set,
                            pc.sat_disjunct_extraction_linker(extraction_linker)
                                .last_examined_lane_set,
                        )
                    };
                    if lane_now != lane_before {
                        calc_alg_context
                            .process_context_mut()
                            .sat_disjunct_extraction_linker_mut(extraction_linker)
                            .last_examined_lane_set = lane_now;
                        let lane_new_descriptors = calc_alg_context
                            .process_context_mut()
                            .sat_lane_new_descriptors(lane_now, lane_before);
                        for lane_descriptor in lane_new_descriptors {
                            scanned += 1;
                            node_scanned += 1;
                            let concept = calc_alg_context
                                .process_context()
                                .con_sat_desc(lane_descriptor)
                                .get_concept();
                            let concept_tag = calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_concept_tag();
                            let common = calc_alg_context
                                .process_context_mut()
                                .sat_disjunct_common_concept_extraction_data_mut(extraction_data)
                                .get_saturation_disjunct_common_concept_count_hash_mut()
                                .inc_common_concept_count_for_value_return_max_reached(
                                    concept,
                                    false,
                                    concept_tag,
                                );
                            if common {
                                added += 1;
                                self.add_concept_filtered_to_individual(
                                    concept,
                                    false,
                                    indi_proc_sat_node,
                                    calc_alg_context,
                                );
                            }
                        }
                    }
                    if debug {
                        eprintln!(
                            "SAT-COMMON-DISJUNCT node={} flags={:#x} scanned={} ops={:?}",
                            disjunct_node.raw,
                            calc_alg_context
                                .process_context()
                                .sat_node(disjunct_node)
                                .indirect_status_flags
                                .get_flags(),
                            node_scanned,
                            node_ops,
                        );
                    }
                }
                extraction_linker = next_linker;
            }
            if debug {
                let label = calc_alg_context
                    .process_context()
                    .sat_node(*indi_proc_sat_node)
                    .reapply_con_sat_label_set;
                eprintln!(
                    "SAT-COMMON-UPDATE node={} tag={} scanned={} added={} label={} common-ops={:?}",
                    indi_proc_sat_node.raw,
                    node_concept_tag.unwrap_or(-1),
                    scanned,
                    added,
                    if label.is_some() {
                        calc_alg_context
                            .process_context()
                            .reapply_con_sat_label_set(label)
                            .get_concept_count()
                    } else {
                        0
                    },
                    common_ops,
                );
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::initializeExtractDisjunctCommonConcept`
    /// (cpp 4970–5005). Seeds the disjunct-common-concept extraction: for every disjunct
    /// of the node's disjunction concept it resolves the per-disjunct saturation node,
    /// enqueues it uninitialized, registers an extraction linker + a modified-process
    /// update hook, records the disjunct count, then runs the first update pass.
    pub fn initialize_extract_disjunct_common_concept(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CMemoryAllocationManager* taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
        // CSaturationDisjunctCommonConceptExtractionData* extractionData = indiProcSatNode->getDisjunctCommonConceptExtractionData(true);
        let extraction_data = calc_alg_context
            .process_context_mut()
            .sat_node_ext_disjunct_common_concept_extraction_data(*indi_proc_sat_node, true);
        if extraction_data.is_none() {
            return;
        }
        // Initialization is a one-shot rule in Konclude.  Preserve that
        // property if a node is scheduled twice by an incremental caller.
        if calc_alg_context
            .process_context()
            .sat_disjunct_common_concept_extraction_data(extraction_data)
            .get_disjunct_individual_node_extraction_linker()
            .is_some()
        {
            self.update_extract_disjunct_common_concept(indi_proc_sat_node, calc_alg_context);
            return;
        }
        let concept_item = calc_alg_context
            .process_context()
            .sat_node(*indi_proc_sat_node)
            .get_saturation_concept_reference_linking();
        if concept_item.is_none()
            || concept_item.index()
                >= calc_alg_context
                    .process_context()
                    .extended_con_ref_linking_data_count()
        {
            return;
        }
        let (disjunction_concept, disjunction_negation) = {
            let item = calc_alg_context
                .process_context()
                .extended_con_ref_linking_data(concept_item);
            (
                item.get_saturation_concept(),
                item.get_saturation_negation(),
            )
        };
        let operands = calc_alg_context
            .ontology_arenas()
            .concept(disjunction_concept)
            .get_operand_list()
            .to_vec();
        let mut disjunct_count = 0;
        let debug = sat_common_debug_matches(disjunction_concept, calc_alg_context);
        for operand in operands {
            disjunct_count += 1;
            let disjunct_negation = operand.negated ^ disjunction_negation;
            let mut checking_negation = disjunct_negation;
            let checking_concept = self.get_disjunct_checking_concept(
                operand.target,
                disjunct_negation,
                Some(&mut checking_negation),
                calc_alg_context,
            );
            let mut disjunct_node = Self::s07_concept_reference_node(
                checking_concept,
                checking_negation,
                calc_alg_context,
            );
            if debug {
                eprintln!(
                    "SAT-COMMON-OPERAND root={} operand-tag={} operand-neg={} checking-tag={} checking-neg={} node={}",
                    indi_proc_sat_node.raw,
                    calc_alg_context
                        .ontology_arenas()
                        .concept(operand.target)
                        .get_concept_tag(),
                    disjunct_negation,
                    calc_alg_context
                        .ontology_arenas()
                        .concept(checking_concept)
                        .get_concept_tag(),
                    checking_negation,
                    disjunct_node.raw,
                );
            }
            if disjunct_node.is_none() {
                continue;
            }
            self.add_uninitialized_individual_to_processing_queue(
                &mut disjunct_node,
                calc_alg_context,
            );
            let mut extraction_linker = SaturationDisjunctExtractionLinker::new();
            extraction_linker.init_saturation_disjunct_extraction_linker(
                disjunct_node,
                ConceptSaturationDescriptorId::NONE,
            );
            let extraction_linker = calc_alg_context
                .process_context_mut()
                .alloc_sat_disjunct_extraction_linker(extraction_linker);
            calc_alg_context
                .process_context_mut()
                .sat_disjunct_common_concept_extraction_data_add_linker(
                    extraction_data,
                    extraction_linker,
                );

            let update_linker = self.create_modified_process_update_linker(calc_alg_context);
            calc_alg_context
                .process_context_mut()
                .sat_modified_process_update_linker_mut(update_linker)
                .init_process_update_linker(
                    *indi_proc_sat_node,
                    SaturationModificationProcessUpdateType::UpdateDisjunctCommonConceptExtraction,
                );
            let label_set = calc_alg_context
                .process_context_mut()
                .sat_node_reapply_concept_saturation_label_set(disjunct_node, true);
            calc_alg_context
                .process_context_mut()
                .reapply_con_sat_label_set_add_modified_update_linker(label_set, update_linker);
        }
        calc_alg_context
            .process_context_mut()
            .sat_disjunct_common_concept_extraction_data_mut(extraction_data)
            .get_saturation_disjunct_common_concept_count_hash_mut()
            .set_disjunct_count(disjunct_count);
        if debug {
            eprintln!(
                "SAT-COMMON-INIT root={} tag={} disjuncts={}",
                indi_proc_sat_node.raw,
                calc_alg_context
                    .ontology_arenas()
                    .concept(disjunction_concept)
                    .get_concept_tag(),
                disjunct_count,
            );
        }
        self.update_extract_disjunct_common_concept(indi_proc_sat_node, calc_alg_context);
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::addDisjunctCommonConceptExtractionToProcessingQueue`
    /// (cpp 5009–5018). Re-enqueues the node's extraction continuation linker onto the
    /// databox disjunct-common-concept extract queue (idempotent on its queued flag).
    pub fn add_disjunct_common_concept_extraction_to_processing_queue(
        &mut self,
        indi_proc_sat_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CSaturationDisjunctCommonConceptExtractionData* extractionData = indiProcSatNode->getDisjunctCommonConceptExtractionData(false);
        let extraction_data = calc_alg_context
            .process_context_mut()
            .sat_node_ext_disjunct_common_concept_extraction_data(*indi_proc_sat_node, false);
        if extraction_data.is_some() {
            let process_node_linker = calc_alg_context
                .process_context()
                .sat_disjunct_common_concept_extraction_data(extraction_data)
                .get_extraction_continue_process_linker();
            if process_node_linker.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_sat_process_node_linker(process_node_linker)
                    .is_processing_queued()
            {
                calc_alg_context
                    .process_context_mut()
                    .indi_sat_process_node_linker_mut(process_node_linker)
                    .set_processing_queued(true);
                calc_alg_context
                    .processing_data_box_mut()
                    .add_individual_disjunct_common_concept_extract_process_linker(
                        process_node_linker,
                    );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::model::concept::Concept;
    use super::super::super::model::substrate::NegLink;
    use super::super::super::process::sat_node::IndividualSaturationProcessNode;
    use super::super::algorithm::SaturationTaskHandleAlgorithm;
    use super::super::satellites::ConceptSaturationDescriptor;
    use super::*;

    fn nominal_prefix_fixture() -> (
        HashMap<Cint64, Vec<(ConceptId, bool)>>,
        HashSet<(ConceptId, bool)>,
    ) {
        let literal = (ConceptId::new(17), false);
        (
            HashMap::from_iter([(7, vec![literal])]),
            HashSet::from_iter([literal]),
        )
    }

    #[test]
    fn native_nominal_prefix_equal_is_sufficient() {
        let _test_env = crate::test_env::read();
        let (prefixes, saturated) = nominal_prefix_fixture();
        assert!(!native_nominal_prefix_is_insufficient(
            Some(&prefixes),
            7,
            Some(&saturated),
        ));
    }

    #[test]
    fn native_nominal_prefix_missing_snapshot_fails_closed() {
        let _test_env = crate::test_env::read();
        let (_, saturated) = nominal_prefix_fixture();
        assert!(native_nominal_prefix_is_insufficient(
            None,
            7,
            Some(&saturated),
        ));
    }

    #[test]
    fn native_nominal_prefix_missing_literal_is_insufficient() {
        let _test_env = crate::test_env::read();
        let (prefixes, _) = nominal_prefix_fixture();
        assert!(native_nominal_prefix_is_insufficient(
            Some(&prefixes),
            7,
            Some(&HashSet::default()),
        ));
    }

    #[test]
    fn native_nominal_prefix_polarity_mismatch_is_insufficient() {
        let _test_env = crate::test_env::read();
        let (prefixes, _) = nominal_prefix_fixture();
        let saturated = HashSet::from_iter([(ConceptId::new(17), true)]);
        assert!(native_nominal_prefix_is_insufficient(
            Some(&prefixes),
            7,
            Some(&saturated),
        ));
    }

    #[test]
    fn s09_disjunct_common_extraction_adds_only_common_label() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let make_concept = |ctx: &mut CalculationAlgorithmContextBase, tag| {
            let mut concept = Concept::new();
            concept.set_concept_tag(tag);
            concept.set_operator_code(super::super::super::model::op::CCATOM);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let common = make_concept(&mut ctx, 10);
        let left_only = make_concept(&mut ctx, 11);
        let right_only = make_concept(&mut ctx, 12);
        let root = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(0));
        let mut left = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(1));
        let mut right = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(2));
        algo.add_concept_filtered_to_individual(common, false, &mut left, &mut ctx);
        algo.add_concept_filtered_to_individual(left_only, false, &mut left, &mut ctx);
        algo.add_concept_filtered_to_individual(common, false, &mut right, &mut ctx);
        algo.add_concept_filtered_to_individual(right_only, false, &mut right, &mut ctx);

        let extraction = ctx
            .process_context_mut()
            .sat_node_ext_disjunct_common_concept_extraction_data(root, true);
        for node in [left, right] {
            let mut linker = SaturationDisjunctExtractionLinker::new();
            linker.init_saturation_disjunct_extraction_linker(
                node,
                ConceptSaturationDescriptorId::NONE,
            );
            let linker = ctx
                .process_context_mut()
                .alloc_sat_disjunct_extraction_linker(linker);
            ctx.process_context_mut()
                .sat_disjunct_common_concept_extraction_data_add_linker(extraction, linker);
        }
        ctx.process_context_mut()
            .sat_disjunct_common_concept_extraction_data_mut(extraction)
            .get_saturation_disjunct_common_concept_count_hash_mut()
            .set_disjunct_count(2);

        let mut root_ref = root;
        algo.update_extract_disjunct_common_concept(&mut root_ref, &mut ctx);
        let root_label = ctx
            .process_context()
            .sat_node(root)
            .reapply_con_sat_label_set;
        assert_eq!(
            SaturationTaskHandleAlgorithm::sat_label_set_contains_concept_get_negation(
                root_label, common, &ctx
            ),
            Some(false)
        );
        assert_eq!(
            SaturationTaskHandleAlgorithm::sat_label_set_contains_concept_get_negation(
                root_label, left_only, &ctx
            ),
            None
        );
        assert_eq!(
            SaturationTaskHandleAlgorithm::sat_label_set_contains_concept_get_negation(
                root_label, right_only, &ctx
            ),
            None
        );
    }

    fn queued_descriptor(
        ctx: &mut CalculationAlgorithmContextBase,
        node: SatNodeId,
        queue_type: CriticalSaturationConceptQueueType,
    ) -> ConceptSaturationDescriptorId {
        let queues = ctx
            .process_context_mut()
            .sat_node_ext_critical_concept_type_queues(node, false);
        if queues.is_none() {
            return ConceptSaturationDescriptorId::NONE;
        }
        let queue = ctx
            .process_context_mut()
            .critical_sat_concept_type_queues_get_critical_saturation_concept_queue(
                queues, queue_type, false,
            );
        if queue.is_none() {
            return ConceptSaturationDescriptorId::NONE;
        }
        let linker = ctx
            .process_context()
            .critical_sat_concept_queue(queue)
            .get_critical_concept_descriptor_linker();
        if linker.is_none() {
            return ConceptSaturationDescriptorId::NONE;
        }
        ctx.process_context()
            .con_sat_proc_linker(linker)
            .get_concept_saturation_descriptor()
    }

    #[test]
    fn s09_has_next_critical_concepts_reads_critical_queue() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(31));
        let queue = ctx.saturation_critical_individual_node_processing_queue(true);

        assert!(!algo.has_next_critical_concepts(&mut ctx));

        ctx.process_context_mut()
            .sat_critical_ind_node_proc_queue_mut(queue)
            .insert_process_individual(node, 31);

        assert!(algo.has_next_critical_concepts(&mut ctx));
    }

    #[test]
    fn s09_add_critical_concept_descriptor_enqueues_typed_queue_and_node_once() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        algo.conf_add_critical_concepts_to_queues = true;
        let mut ctx = CalculationAlgorithmContextBase::new();
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(47));
        let first = ConceptSaturationDescriptorId::new(701);
        let second = ConceptSaturationDescriptorId::new(703);

        algo.add_critical_concept_descriptor(first, CCT_VALUE, &mut node, &mut ctx);

        let queues = ctx
            .process_context_mut()
            .sat_node_ext_critical_concept_type_queues(node, false);
        assert!(ctx
            .process_context()
            .critical_sat_concept_type_queues(queues)
            .is_process_node_queued());
        let value_queue = ctx
            .process_context_mut()
            .critical_sat_concept_type_queues_get_critical_saturation_concept_queue(
                queues,
                CriticalSaturationConceptQueueType::Value,
                false,
            );
        let value_linker = ctx
            .process_context()
            .critical_sat_concept_queue(value_queue)
            .get_critical_concept_descriptor_linker();
        assert_eq!(
            ctx.process_context()
                .con_sat_proc_linker(value_linker)
                .get_concept_saturation_descriptor(),
            first
        );

        let critical_node_queue = ctx.saturation_critical_individual_node_processing_queue(false);
        assert_eq!(
            ctx.process_context()
                .sat_critical_ind_node_proc_queue(critical_node_queue)
                .get_queued_individual_count(),
            1
        );
        assert_eq!(
            ctx.process_context()
                .sat_critical_ind_node_proc_queue(critical_node_queue)
                .get_next_process_individual(),
            node
        );

        algo.add_critical_concept_descriptor(second, CCT_DISJUNCTION, &mut node, &mut ctx);

        let disjunction_queue = ctx
            .process_context_mut()
            .critical_sat_concept_type_queues_get_critical_saturation_concept_queue(
                queues,
                CriticalSaturationConceptQueueType::Disjunction,
                false,
            );
        let disjunction_linker = ctx
            .process_context()
            .critical_sat_concept_queue(disjunction_queue)
            .get_critical_concept_descriptor_linker();
        assert_eq!(
            ctx.process_context()
                .con_sat_proc_linker(disjunction_linker)
                .get_concept_saturation_descriptor(),
            second
        );
        assert_eq!(
            ctx.process_context()
                .sat_critical_ind_node_proc_queue(critical_node_queue)
                .get_queued_individual_count(),
            1
        );
    }

    #[test]
    fn s09_add_critical_concept_descriptor_directly_marks_insufficient() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        algo.conf_directly_critical_to_insufficient = true;
        let mut ctx = CalculationAlgorithmContextBase::new();
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(53));

        algo.add_critical_concept_descriptor(
            ConceptSaturationDescriptorId::new(709),
            CCT_FORALL,
            &mut node,
            &mut ctx,
        );

        assert!(ctx
            .process_context()
            .sat_node(node)
            .direct_status_flags
            .has_flags_code(
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                false
            ));
        assert!(ctx.processing_data_box().is_insufficient_node_occured());
        assert!(ctx
            .saturation_critical_individual_node_processing_queue(false)
            .is_none());
    }

    #[test]
    fn s09_critical_or_fanout_retests_only_negated_copy_dependents() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let make_atom = |ctx: &mut CalculationAlgorithmContextBase, tag| {
            let mut concept = Concept::new();
            concept.set_concept_tag(tag);
            concept.set_operator_code(super::super::super::model::op::CCATOM);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let left = make_atom(&mut ctx, 721);
        let right = make_atom(&mut ctx, 723);
        let mut disjunction = Concept::new();
        disjunction.set_concept_tag(725);
        disjunction.set_operator_code(super::super::super::model::op::CCOR);
        disjunction
            .add_operand_linker(left, false)
            .add_operand_linker(right, false);
        let disjunction = ctx.ontology_arenas_mut().alloc_concept(disjunction);
        let mut descriptor = ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(disjunction, false);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);

        let mut source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(727));
        let mut satisfied = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(729));
        let missing = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(731));
        let ignored = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(733));
        algo.add_concept_filtered_to_individual(left, false, &mut satisfied, &mut ctx);
        ctx.process_context_mut()
            .sat_node_mut(source)
            .add_copy_depending_individual_node_linker(NegLink {
                target: satisfied,
                negated: true,
            })
            .add_copy_depending_individual_node_linker(NegLink {
                target: missing,
                negated: true,
            })
            .add_copy_depending_individual_node_linker(NegLink {
                target: ignored,
                negated: false,
            });
        let tested = ctx.saturation_critical_individual_node_concept_test_set(true);

        algo.add_critical_or_concept_tested_for_dependent_nodes(
            descriptor,
            CCT_DISJUNCTION,
            &mut source,
            tested,
            &mut ctx,
        );

        let is_insufficient = |ctx: &CalculationAlgorithmContextBase, node| {
            ctx.process_context()
                .sat_node(node)
                .direct_status_flags
                .has_flags_code(
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    false,
                )
        };
        assert!(!is_insufficient(&ctx, satisfied));
        assert!(is_insufficient(&ctx, missing));
        assert!(!is_insufficient(&ctx, ignored));
        assert!(ctx
            .process_context()
            .sat_critical_ind_node_con_test_set(tested)
            .is_concept_tested_for_individual(disjunction, satisfied));
        assert!(ctx
            .process_context()
            .sat_critical_ind_node_con_test_set(tested)
            .is_concept_tested_for_individual(disjunction, missing));
        assert!(!ctx
            .process_context()
            .sat_critical_ind_node_con_test_set(tested)
            .is_concept_tested_for_individual(disjunction, ignored));
    }

    #[test]
    fn s09_add_critical_concept_for_dependent_nodes_enqueues_all_without_flag_check() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        algo.conf_add_critical_concepts_to_queues = true;
        let mut ctx = CalculationAlgorithmContextBase::new();
        let mut source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(61));
        let dep_a = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(63));
        let dep_b = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(65));
        ctx.process_context_mut()
            .sat_node_mut(dep_a)
            .set_individual_id(63);
        ctx.process_context_mut()
            .sat_node_mut(dep_b)
            .set_individual_id(65);
        ctx.process_context_mut()
            .sat_node_mut(source)
            .add_copy_depending_individual_node_linker(NegLink {
                target: dep_a,
                negated: false,
            })
            .add_copy_depending_individual_node_linker(NegLink {
                target: dep_b,
                negated: true,
            });
        let descriptor = ConceptSaturationDescriptorId::new(711);

        algo.add_critical_concept_for_dependent_nodes(
            descriptor,
            CCT_ATMOST,
            &mut source,
            false,
            0,
            &mut ctx,
        );

        assert_eq!(
            queued_descriptor(&mut ctx, dep_a, CriticalSaturationConceptQueueType::Atmost),
            descriptor
        );
        assert_eq!(
            queued_descriptor(&mut ctx, dep_b, CriticalSaturationConceptQueueType::Atmost),
            descriptor
        );
        let critical_node_queue = ctx.saturation_critical_individual_node_processing_queue(false);
        assert_eq!(
            ctx.process_context()
                .sat_critical_ind_node_proc_queue(critical_node_queue)
                .get_queued_individual_count(),
            2
        );
    }

    #[test]
    fn s09_add_critical_concept_for_dependent_nodes_respects_direct_or_indirect_flags() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        algo.conf_add_critical_concepts_to_queues = true;
        let mut ctx = CalculationAlgorithmContextBase::new();
        let mut source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(67));
        let direct_blocked = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(69));
        let indirect_blocked = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(71));
        ctx.process_context_mut()
            .sat_node_mut(direct_blocked)
            .set_individual_id(69);
        ctx.process_context_mut()
            .sat_node_mut(indirect_blocked)
            .set_individual_id(71);
        ctx.process_context_mut()
            .sat_node_mut(source)
            .add_copy_depending_individual_node_linker(NegLink {
                target: direct_blocked,
                negated: false,
            })
            .add_copy_depending_individual_node_linker(NegLink {
                target: indirect_blocked,
                negated: false,
            });
        ctx.process_context_mut()
            .sat_node_mut(direct_blocked)
            .direct_status_flags
            .add_flags_code(IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT);
        ctx.process_context_mut()
            .sat_node_mut(indirect_blocked)
            .indirect_status_flags
            .add_flags_code(IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT);
        let direct_descriptor = ConceptSaturationDescriptorId::new(713);
        let indirect_descriptor = ConceptSaturationDescriptorId::new(715);

        algo.add_critical_concept_for_dependent_nodes(
            direct_descriptor,
            CCT_VALUE,
            &mut source,
            true,
            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
            &mut ctx,
        );

        assert_eq!(
            queued_descriptor(
                &mut ctx,
                direct_blocked,
                CriticalSaturationConceptQueueType::Value
            ),
            ConceptSaturationDescriptorId::NONE
        );
        assert_eq!(
            queued_descriptor(
                &mut ctx,
                indirect_blocked,
                CriticalSaturationConceptQueueType::Value
            ),
            direct_descriptor
        );

        algo.add_critical_concept_for_dependent_nodes(
            indirect_descriptor,
            CCT_NOMINAL,
            &mut source,
            false,
            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
            &mut ctx,
        );

        assert_eq!(
            queued_descriptor(
                &mut ctx,
                direct_blocked,
                CriticalSaturationConceptQueueType::Nominal
            ),
            indirect_descriptor
        );
        assert_eq!(
            queued_descriptor(
                &mut ctx,
                indirect_blocked,
                CriticalSaturationConceptQueueType::Nominal
            ),
            ConceptSaturationDescriptorId::NONE
        );
    }
}
