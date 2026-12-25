//! `saturation::s03` — Approximate-saturation tableau rules core (port unit #3 of 12).
//!
//! Faithful port of the **non-cardinality** tableau saturation rules of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp`
//! (manifest `03-saturation-calc.md`, "PU-SAT-3"):
//!
//!   * the rule dispatch `applyTableauSaturationRule` (cpp 5718–5740),
//!   * `applyAutomatChooseRule` (5743), `applyANDRule` (5973), `applyNONERule`
//!     (5983), `applyIMPLICATIONRule` (5987), `applyORRule` (6032),
//!     `applyELSERule` (6102), `applyEQCANDRule` (6145), `applyBOTTOMRule` (6150),
//!     `applySELFRule` (6856), `applySOMERule` (6925),
//!   * the disjunct-checking helper `getDisjunctCheckingConcept` (6006),
//!   * the qualified-`∀` automaton transition helpers `addAutomateTransitionOperands`
//!     (6682) and `testAutomateTransitionOperandsAddable` (6703).
//!
//! The cardinality rules (`applyALLRule` / `applyATMOSTRule` / `applyATLEASTRule` /
//! `applyVALUERule` / `applyNOMINALRule`), the datatype rules (`applyDATATYPERule` /
//! `applyNotDATATYPERule` / `applyDATALITERALRule`) and `applyBackwardPropagationConcepts`
//! live in the sibling saturation units (PU-SAT-4 / PU-SAT-5 / PU-SAT-6/7).
//!
//! CONTEXT CONVENTION. The saturation `.h` declares these rule methods as members
//! of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm` that read the
//! SHARED algorithm context via the member `mCalcAlgContext`
//! (`CCalculationAlgorithmContextBase*`). Per the port convention the member is
//! threaded as `calc_alg_context: &mut CalculationAlgorithmContextBase`; the static
//! TBox/RBox is reached through `calc_alg_context.ontology_arenas()` and the
//! per-test sat nodes through `calc_alg_context.process_context().sat_node(id)` /
//! `_mut` / `alloc_sat_node`.
//!
//! KONCLUDE-PORT-NOTE[ownership]: the C++ `CIndividualSaturationProcessNode*&
//! processIndi` out/in-out pointer-reference becomes `&mut SatNodeId`; the
//! `CConceptSaturationProcessLinker* conSatProLinker` payload becomes
//! `ConceptSaturationProcessLinkerId`; `CConcept*` / `CRole*` become
//! `ConceptId` / `RoleId`.
//!
//! KONCLUDE-PORT-NOTE[api]: the W1 concept/role terminology arenas and the W3.5
//! per-test process context ARE wired, so every rule whose body is pure
//! concept/role logic + sibling-method delegation is ported LIVE
//! (`applyNONERule`, `applySOMERule`, `applyELSERule`, `applyBOTTOMRule`,
//! `applyIMPLICATIONRule`, `getDisjunctCheckingConcept`, `addAutomateTransitionOperands`). The remaining
//! rules each open with `conDes = conSatProLinker->getConceptSaturationDescriptor()`
//! and then drive their control flow through the not-yet-ported saturation SATELLITE
//! classes (`CRoleBackwardSaturationPropagationHash`,
//! `CBackwardSaturationPropagation*`, `CSaturationConceptDataItem`, and
//! `CConceptSaturationReferenceLinkingData`). Those bodies keep the faithful
//! signature + a full structural transcription of the C++ and defer with
//! `todo!("W4-DEFER[api]: …")`; logic is documented, never dropped.

#![allow(dead_code)]
#![allow(unused_variables)]

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::model::op::{
    CCALL, CCAND, CCAQALL, CCAQAND, CCAQCHOOCE, CCAQSOME, CCATLEAST, CCATMOST, CCATOM, CCBOTTOM,
    CCBRANCHALL, CCBRANCHAQALL, CCBRANCHAQAND, CCBRANCHIMPL, CCBRANCHTRIG, CCDATALITERAL,
    CCDATATYPE, CCEQ, CCEQCAND, CCFS_AQALL_TYPE, CCFS_AQAND_TYPE, CCIMPL, CCIMPLALL, CCIMPLAQALL,
    CCIMPLAQAND, CCIMPLTRIG, CCNOMINAL, CCOR, CCSELF, CCSOME, CCSUB, CCTOP, CCVALUE,
};
use super::super::model::substrate::Cint64;
use super::super::model::{ConceptId, NegLink, RoleId};
use super::super::process::sat_node::IndividualSaturationProcessNodeStatusFlags;
use super::super::process::stubs::ConceptSaturationProcessLinkerId;
use super::super::process::SatNodeId;
use super::satellites::{
    ConceptSaturationDescriptorId, ImplicationReapplyConceptSaturationDescriptorId,
};

// `CCriticalConceptType` enum tags used by `addCriticalConceptDescriptor`.
// File-local mirror of the (file-private) `CCT_*` copy in `s09.rs` — same C++
// enum values; the canonical owner is the critical-concept unit (PU-SAT-9).
// Konclude's CRITICALSATURATIONCONCEPTQUEUETYPE (.h 68): FORALL=0, ATMOST=1,
// DISJUNCTION=2, EQCANDIDATE=3, VALUE=4, NOMINAL=5. These MUST match s09 —
// the old 4/5 values here silently routed every disjunction critical into the
// always-defer VALUE stub queue (541 lost all its OR criticals to it).
const CCT_DISJUNCTION: Cint64 = 2;
const CCT_EQCANDIDATE: Cint64 = 3;

thread_local! {
    /// `Some(pick_last)` while a disjunct-choice saturation pass runs on this
    /// thread; `None` (always, outside that pass) is Konclude's OR rule.
    pub(in crate::konclude_ht) static OR_CHOICE: std::cell::Cell<Option<bool>> =
        const { std::cell::Cell::new(None) };
    /// Choice pass: every (node, disjunction) a disjunct was chosen for.
    pub(in crate::konclude_ht) static OR_CHOICE_LOG: std::cell::RefCell<Vec<(super::super::process::SatNodeId, super::super::model::ConceptId)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Choice pass: disjunctions that get the other end than the pass picks.
    pub(in crate::konclude_ht) static OR_CHOICE_FLIPPED: std::cell::RefCell<Vec<super::super::model::ConceptId>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Choice pass: pairs (C, E); a node "C and not E" is saturated along,
    /// and a model of it shows that E does not subsume C.
    pub(in crate::konclude_ht) static OR_CHOICE_REFUTE: std::cell::RefCell<Vec<(super::super::model::ConceptId, super::super::model::ConceptId)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Choice pass: the pass stops unfinished above this many nodes.
    pub(in crate::konclude_ht) static OR_CHOICE_NODE_LIMIT: std::cell::Cell<usize> =
        const { std::cell::Cell::new(usize::MAX) };
    /// How often the running choice pass replaced a disjunction.
    pub(in crate::konclude_ht) static OR_CHOICE_FIRED: std::cell::Cell<u64> =
        const { std::cell::Cell::new(0) };
}

impl super::algorithm::SaturationTaskHandleAlgorithm {
    // =======================================================================
    // Rule dispatch (cpp 5718–5740).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyTableauSaturationRule`.
    ///
    /// The per-concept jump-table dispatch: pulls the descriptor's concept,
    /// indexes the polarity-appropriate `mPosJumpFuncVec` / `mNegJumpFuncVec` by
    /// the concept operator code and either invokes the matched rule member or
    /// falls through to `applyELSERule`.
    ///
    /// C++ structure:
    /// ```text
    /// conDes    = conSatProLinker->getConceptSaturationDescriptor()
    /// conNeg    = conDes->getNegation()
    /// concept   = conDes->getConcept()
    /// conOpCode = concept->getOperatorCode()
    /// if !conNeg:  func = mPosJumpFuncVec[conOpCode]; if func (this->*func)(processIndi, conSatProLinker) else applyELSERule(...)
    /// else:        func = mNegJumpFuncVec[conOpCode]; if func (this->*func)(processIndi, conSatProLinker) else applyELSERule(...)
    /// ```
    pub fn apply_tableau_saturation_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        if con_des.is_some() && con_des == calc_alg_context.process_context().sat_lane.marker {
            self.w6_rules += 1;
            self.lane_step(*process_indi, calc_alg_context);
            return;
        }
        let con_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let con_op_code = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operator_code();

        self.w6_rules += 1;
        if self.w4_census {
            if matches!(
                con_op_code,
                10 | 11 | -11 | 12 | 19 | 20 | 24 | 25 | 32 | 33 | 41 | 42 | 47 | 48
            ) {
                self.w4_rule_automaton += 1;
            } else {
                self.w4_rule_other += 1;
            }
        }
        if !con_negation && self.value_singletons.contains(&concept) {
            // KM-BRIDGE: a value singleton merges every node that carries it
            // (u02 `ht_apply_singleton_merges`); saturation has no such merge.
            // A node is a sound summary as long as no merge can happen: one
            // carrier per singleton, standing for one successor. A second
            // carrier, or a carrier counted twice by an at-least restriction
            // (as Konclude treats a nominal, cpp 7020-7026), makes the nodes
            // involved insufficient, and completion decides. Without it,
            // `A ⊑ ≥2 d` over a one-value range of `d` came out satisfiable.
            let node = *process_indi;
            let mut insufficient: Vec<SatNodeId> = calc_alg_context
                .process_context()
                .sat_node(node)
                .get_multiple_cardinality_ancestor_nodes_linker()
                .to_vec();
            let first = *self.singleton_first_carrier.entry(concept).or_insert(node);
            if first != node {
                insufficient.push(first);
                insufficient.push(node);
            }
            self.singleton_carriers.insert(node);
            for target in insufficient {
                self.update_direct_adding_individual_status_flags(
                    target,
                    super::super::process::sat_node::IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            }
        }
        if !con_negation {
            match con_op_code {
                CCDATATYPE => {
                    self.apply_datatype_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCBOTTOM => {
                    self.apply_bottom_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCATOM => self.apply_none_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCTOP | CCAND | CCAQAND | CCIMPLAQAND | CCBRANCHAQAND | CCSUB | CCIMPLTRIG
                | CCBRANCHTRIG | CCEQ => {
                    self.apply_and_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCALL | CCAQALL | CCIMPLALL | CCBRANCHALL | CCBRANCHAQALL | CCIMPLAQALL => {
                    self.apply_all_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCSOME | CCAQSOME => {
                    self.apply_some_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCAQCHOOCE => self.apply_automat_choose_rule(
                    process_indi,
                    con_sat_pro_linker,
                    calc_alg_context,
                ),
                CCOR => self.apply_or_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCIMPL | CCBRANCHIMPL => {
                    self.apply_implication_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCEQCAND => {
                    self.apply_eqcand_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCSELF => self.apply_self_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCATLEAST => {
                    self.apply_atleast_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCATMOST => {
                    self.apply_atmost_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCVALUE => {
                    self.apply_value_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCNOMINAL => {
                    self.apply_nominal_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCDATALITERAL => {
                    self.apply_data_literal_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                _ => self.apply_else_rule(process_indi, con_sat_pro_linker, calc_alg_context),
            }
        } else {
            match con_op_code {
                CCATMOST => {
                    self.apply_atleast_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCATLEAST => {
                    self.apply_atmost_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCOR => self.apply_and_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCALL => self.apply_some_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCSOME => self.apply_all_rule(process_indi, con_sat_pro_linker, calc_alg_context),
                CCAQCHOOCE => self.apply_automat_choose_rule(
                    process_indi,
                    con_sat_pro_linker,
                    calc_alg_context,
                ),
                CCAND | CCEQ => {
                    self.apply_or_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                CCSUB | CCATOM => {
                    self.apply_none_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                // KM extension (not in Konclude, whose ELSE rule sends every
                // node of an ontology with an irreflexive role to
                // completion): `¬∃R.Self` needs no rule on anonymous tree
                // saturation nodes when no non-ABox node can have an `R` self
                // link. ABox representatives keep the ELSE rule (and any ABox
                // node with asserted role links is flagged INSUFFICIENT in
                // `create_role_assertion_link`).
                CCSELF
                    if self.exact_negated_self.contains(&concept)
                        && !calc_alg_context
                            .process_context()
                            .sat_node(*process_indi)
                            .is_abox_individual_representation_node() =>
                {
                    self.apply_none_rule(process_indi, con_sat_pro_linker, calc_alg_context)
                }
                _ => self.apply_else_rule(process_indi, con_sat_pro_linker, calc_alg_context),
            }
        }
    }

    // =======================================================================
    // Automaton-choose rule (cpp 5743–5757).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyAutomatChooseRule`.
    ///
    /// C++ structure:
    /// ```text
    /// STATINC(AUTOMATEINITCOUNT)
    /// conDes      = conSatProLinker->getConceptSaturationDescriptor()
    /// conNegation = conDes->getNegation()
    /// concept     = conDes->getConcept()
    /// for opLink in concept->getOperandList():
    ///   opConcept  = opLink->getData(); opNegation = opLink->isNegated()
    ///   if opNegation == conNegation:
    ///     addConceptFilteredToIndividual(opConcept, false, processIndi, false, mCalcAlgContext)
    /// ```
    pub fn apply_automat_choose_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // STATINC(AUTOMATEINITCOUNT) — profiling stat, elided.
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        let con_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        // KONCLUDE-PORT-NOTE[ownership]: snapshot the operand slice so the read borrow
        // of the terminology arena is released before the `&mut self` leaf calls.
        let operands: Vec<NegLink<ConceptId>> = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_list()
            .to_vec();
        for op_link in operands {
            let op_concept = op_link.target; // getData()
            let op_negation = op_link.negated; // isNegated()
            if op_negation == con_negation {
                // C++: addConceptFilteredToIndividual(opConcept, false, processIndi, false, mCalcAlgContext)
                //   — the choose rule adds the operand with negation `false`; the 4-arg
                //   sibling overload elides the (false) updateCopyDepended flag.
                self.add_concept_filtered_to_individual(
                    op_concept,
                    false,
                    process_indi,
                    calc_alg_context,
                );
            }
        }
    }

    // =======================================================================
    // AND rule (cpp 5973–5980).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyANDRule`.
    ///
    /// C++ structure:
    /// ```text
    /// STATINC(ANDRULEAPPLICATIONCOUNT)
    /// conDes      = conSatProLinker->getConceptSaturationDescriptor()
    /// conNegation = conDes->getNegation()
    /// concept     = conDes->getConcept()
    /// conceptOpLinkerIt = concept->getOperandList()
    /// addConceptsFilteredToIndividual(conceptOpLinkerIt, conNegation, processIndi, false, mCalcAlgContext)
    /// ```
    pub fn apply_and_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // STATINC(ANDRULEAPPLICATIONCOUNT) — profiling stat, elided.
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        let con_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        // KONCLUDE-PORT-NOTE[ownership]: snapshot the operand-linker list before the
        // `&mut self` add so the terminology-arena read borrow is released first.
        // The algorithm owns one reusable buffer: this rule is synchronous and
        // queues newly derived descriptors rather than recursively dispatching
        // them, so no nested AND application can alias the temporary snapshot.
        let mut concept_op_linker = std::mem::take(&mut self.and_operand_buffer);
        concept_op_linker.clear();
        concept_op_linker.extend_from_slice(
            calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list(),
        );
        if let Some(watched_tag) = super::sat_add_trace_tag() {
            if concept_op_linker.iter().any(|operand| {
                calc_alg_context
                    .ontology_arenas()
                    .concept(operand.target)
                    .get_concept_tag()
                    == watched_tag
            }) {
                let reference = calc_alg_context
                    .process_context()
                    .sat_node(*process_indi)
                    .get_saturation_concept_reference_linking();
                let root_tag = if reference.is_some() {
                    let root_concept = calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data(reference)
                        .get_saturation_concept();
                    calc_alg_context
                        .ontology_arenas()
                        .concept(root_concept)
                        .get_concept_tag()
                } else {
                    -1
                };
                eprintln!(
                    "SAT-AND-TAG-TRACE root-tag={} parent-tag={} parent-neg={} watched-tag={}",
                    root_tag,
                    calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_concept_tag(),
                    con_negation,
                    watched_tag,
                );
            }
        }
        self.add_concepts_filtered_to_individual_update_copy(
            &concept_op_linker,
            con_negation,
            process_indi,
            false,
            calc_alg_context,
        );
        concept_op_linker.clear();
        self.and_operand_buffer = concept_op_linker;
    }

    // =======================================================================
    // NONE rule (cpp 5983–5984) — empty body, ported in full.
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyNONERule`.
    ///
    /// The C++ body is intentionally empty (a no-op slot for operators that need
    /// no saturation action).
    pub fn apply_none_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let _ = (process_indi, con_sat_pro_linker, calc_alg_context);
    }

    // =======================================================================
    // IMPLICATION rule (cpp 5987–5995).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyIMPLICATIONRule`.
    ///
    /// C++ structure:
    /// ```text
    /// STATINC(ANDRULEAPPLICATIONCOUNT)
    /// conDes      = conSatProLinker->getConceptSaturationDescriptor()
    /// CImplicationReapplyConceptSaturationDescriptor tmpNewReapplyImpReapplyConSatDes;   // stack temp
    /// implConcept       = conDes->getConcept()
    /// nextTriggerConcept = implConcept->getOperandList()
    /// tmpNewReapplyImpReapplyConSatDes.initImplicationReapllyConceptSaturationDescriptor(implConcept, nextTriggerConcept)
    /// updateImplicationReapplyConceptSaturationDescriptor(&tmpNewReapplyImpReapplyConSatDes, processIndi,
    ///     processIndi->getReapplyConceptSaturationLabelSet(true), mCalcAlgContext)
    /// ```
    pub fn apply_implication_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // STATINC(ANDRULEAPPLICATIONCOUNT) — profiling stat, elided.
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        let impl_concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let label_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(*process_indi, true);
        self.update_implication_reapply_cursor(
            impl_concept,
            0,
            process_indi,
            label_set,
            calc_alg_context,
        );
    }

    // =======================================================================
    // Disjunct-checking helper (cpp 6006–6029) — ported LIVE.
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getDisjunctCheckingConcept`.
    ///
    /// For a `CCAQCHOOCE` (qualified-choose) operand whose own operand list
    /// contains exactly one same-polarity sub-operand, the rule sees through the
    /// choose wrapper and returns that single sub-operand (with the out-flag
    /// `*checkingNegation = false`); otherwise it returns the operand unchanged.
    /// Pure concept-arena logic, ported in full.
    pub fn get_disjunct_checking_concept(
        &mut self,
        op_concept: ConceptId,
        op_con_negation: bool,
        checking_negation: Option<&mut bool>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> ConceptId {
        if calc_alg_context
            .ontology_arenas()
            .concept(op_concept)
            .get_operator_code()
            == CCAQCHOOCE
        {
            let mut replace_count: i64 = 0;
            // KONCLUDE-PORT-NOTE[ownership]: C++ `replaceCheckingConcept = nullptr`.
            let mut replace_checking_concept: ConceptId = ConceptId::NONE;
            // KONCLUDE-PORT-NOTE[ownership]: snapshot the operand slice so the read
            // borrow of the terminology arena does not outlive the loop.
            let op_concept_op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(op_concept)
                .get_operand_list()
                .to_vec();
            for op_op_linker in op_concept_op_linker {
                let op_op_concept = op_op_linker.target; // getData()
                let op_op_negation = op_op_linker.negated; // isNegated()
                if op_op_negation == op_con_negation {
                    replace_checking_concept = op_op_concept;
                    replace_count += 1;
                }
            }

            if replace_count == 1 && replace_checking_concept != ConceptId::NONE {
                if let Some(cn) = checking_negation {
                    *cn = false;
                }
                return replace_checking_concept;
            }
        }
        op_concept
    }

    // =======================================================================
    // OR rule (cpp 6032–6099).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyORRule`.
    ///
    /// The over-approximating disjunction handling: an empty disjunction clashes,
    /// a singleton degenerates to an AND-style add, and a real disjunction marks
    /// the node CRITICAL, records the disjunction in the critical worklist, and —
    /// when the node represents the disjunction concept itself — either seeds the
    /// common-disjunct extraction or wires the dedicated disjunction node up
    /// (copy-dependency linker + already-extracted common-disjunct replay).
    ///
    /// C++ structure:
    /// ```text
    /// conDes = conSatProLinker->getConceptSaturationDescriptor()
    /// conNegation = conDes->getNegation(); concept = conDes->getConcept()
    /// if concept->getOperandCount() == 0:
    ///   updateDirectAddingIndividualStatusFlags(processIndi, INDSATFLAGCLASHED, ...)
    /// elif concept->getOperandCount() == 1:
    ///   STATINC(ANDRULEAPPLICATIONCOUNT)
    ///   addConceptsFilteredToIndividual(concept->getOperandList(), conNegation, processIndi, false, ...)
    /// else:
    ///   updateDirectAddingIndividualStatusFlags(processIndi, INDSATFLAGCRITICAL, ...)
    ///   addCriticalConceptDescriptor(conDes, CCT_DISJUNCTION, processIndi, ...)
    ///   conceptSatItem = processIndi->getSaturationConceptReferenceLinking()
    ///   if conceptSatItem:
    ///     indiConcept = conceptSatItem->getSaturationConcept(); indiConNegation = conceptSatItem->getSaturationNegation()
    ///     if concept == indiConcept && conNegation == indiConNegation:
    ///       initializeExtractDisjunctCommonConcept(processIndi, ...)
    ///     elif indiConcept:
    ///       disjunctionConProData = concept->getConceptData()
    ///       disjConRefLinking = disjunctionConProData->getConceptReferenceLinking()
    ///       if disjConRefLinking:
    ///         disjConceptSatItem = disjConRefLinking->getConceptSaturationReferenceLinkingData(conNegation)
    ///         if disjConceptSatItem:
    ///           disjunctionIndiNode = disjConceptSatItem->getIndividualProcessNodeForConcept()
    ///           separatedMode = processIndi->isSeparated() && !disjunctionIndiNode->isSeparated()
    ///           if !separatedMode: addUninitializedIndividualToProcessingQueue(disjunctionIndiNode, ...)
    ///           taskMemMan = mCalcAlgContext->getUsedProcessTaskMemoryAllocationManager()
    ///           requiresDisjunctionProcessing = true
    ///           copiedIndividualNode = processIndi->getCopyIndividualNode()
    ///           if copiedIndividualNode:
    ///             copiedNodeConSet = copiedIndividualNode->getReapplyConceptSaturationLabelSet(false)
    ///             if copiedNodeConSet->containsConcept(concept, conNegation):
    ///               requiresDisjunctionProcessing = false; ++mDisjunctionInitializedSkippedCount
    ///           if requiresDisjunctionProcessing:
    ///             if !separatedMode:
    ///               depCopyLinker = alloc CXNegLinker<...>(); depCopyLinker->initNegLinker(processIndi, false)
    ///               disjunctionIndiNode->addCopyDependingIndividualNodeLinker(depCopyLinker)
    ///             disjConSet = disjunctionIndiNode->getReapplyConceptSaturationLabelSet(false)
    ///             if disjConSet:
    ///               conSet = processIndi->getReapplyConceptSaturationLabelSet(true)
    ///               for disjConDesIt in disjConSet->getConceptSaturationDescriptionLinker():
    ///                 addConceptToIndividual(disjConDesIt->getConcept(), disjConDesIt->isNegated(), processIndi, conSet, true, ...)
    /// ```
    pub fn apply_or_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        let con_negation = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_negation();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let operand_count = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operand_count();
        if operand_count == 0 {
            // Empty disjunction ⇒ clash.
            if super::sat_clash_trace_enabled() {
                let indi = calc_alg_context
                    .process_context()
                    .sat_node(*process_indi)
                    .get_individual_id();
                eprintln!(
                    "SAT-CLASH s03-empty-or node={:?} indi={} concept={:?}",
                    process_indi, indi, concept
                );
            }
            self.update_direct_adding_individual_status_flags(
                *process_indi,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCLASHED,
                calc_alg_context,
            );
        } else if operand_count == 1 {
            // STATINC(ANDRULEAPPLICATIONCOUNT) — singleton degenerates to AND-add.
            let concept_op_linker: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .to_vec();
            self.add_concepts_filtered_to_individual(
                &concept_op_linker,
                con_negation,
                process_indi,
                calc_alg_context,
            );
        } else {
            // Real disjunction: mark the node CRITICAL + record it on the critical
            // worklist.
            self.update_direct_adding_individual_status_flags(
                *process_indi,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCRITICAL,
                calc_alg_context,
            );
            self.add_critical_concept_descriptor(
                con_des,
                CCT_DISJUNCTION,
                process_indi,
                calc_alg_context,
            );
            let concept_sat_item = calc_alg_context
                .process_context()
                .sat_node(*process_indi)
                .get_saturation_concept_reference_linking();
            if concept_sat_item.is_some()
                && concept_sat_item.index()
                    < calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data_count()
            {
                let (individual_concept, individual_negation) = {
                    let item = calc_alg_context
                        .process_context()
                        .extended_con_ref_linking_data(concept_sat_item);
                    (
                        item.get_saturation_concept(),
                        item.get_saturation_negation(),
                    )
                };
                if concept == individual_concept && con_negation == individual_negation {
                    self.initialize_extract_disjunct_common_concept(process_indi, calc_alg_context);
                } else if individual_concept.is_some() {
                    let mut disjunction_node =
                        Self::s07_concept_reference_node(concept, con_negation, calc_alg_context);
                    if disjunction_node.is_some() {
                        let separated_mode = calc_alg_context
                            .process_context()
                            .sat_node(*process_indi)
                            .is_separated()
                            && !calc_alg_context
                                .process_context()
                                .sat_node(disjunction_node)
                                .is_separated();
                        if !separated_mode {
                            self.add_uninitialized_individual_to_processing_queue(
                                &mut disjunction_node,
                                calc_alg_context,
                            );
                        }

                        let mut requires_disjunction_processing = true;
                        let copied_node = calc_alg_context
                            .process_context()
                            .sat_node(*process_indi)
                            .get_copy_individual_node();
                        if copied_node.is_some() {
                            let copied_label = calc_alg_context
                                .process_context()
                                .sat_node(copied_node)
                                .reapply_con_sat_label_set;
                            if copied_label.is_some()
                                && Self::sat_label_set_contains_concept_get_negation(
                                    copied_label,
                                    concept,
                                    calc_alg_context,
                                ) == Some(con_negation)
                            {
                                requires_disjunction_processing = false;
                                self.disjunction_initialized_skipped_count += 1;
                            }
                        }

                        if requires_disjunction_processing {
                            if !separated_mode {
                                calc_alg_context
                                    .process_context_mut()
                                    .sat_node_mut(disjunction_node)
                                    .add_copy_depending_individual_node_linker(NegLink {
                                        target: *process_indi,
                                        negated: false,
                                    });
                            }
                            let disjunction_label = calc_alg_context
                                .process_context()
                                .sat_node(disjunction_node)
                                .reapply_con_sat_label_set;
                            if disjunction_label.is_some() {
                                let debug_copy =
                                    super::sat_copy_debug_tag().is_some_and(|target_tag| {
                                        calc_alg_context
                                            .ontology_arenas()
                                            .concept(individual_concept)
                                            .get_concept_tag()
                                            == target_tag
                                    });
                                if debug_copy {
                                    let disjunction_reference = calc_alg_context
                                        .process_context()
                                        .sat_node(disjunction_node)
                                        .get_saturation_concept_reference_linking();
                                    let disjunction_tag = if disjunction_reference.is_some() {
                                        let reference_concept = calc_alg_context
                                            .process_context()
                                            .extended_con_ref_linking_data(disjunction_reference)
                                            .get_saturation_concept();
                                        calc_alg_context
                                            .ontology_arenas()
                                            .concept(reference_concept)
                                            .get_concept_tag()
                                    } else {
                                        -1
                                    };
                                    eprintln!(
                                        "SAT-COPY-OR root={} root-tag={} or-tag={} source={} source-tag={} label={}",
                                        process_indi.raw,
                                        calc_alg_context
                                            .ontology_arenas()
                                            .concept(individual_concept)
                                            .get_concept_tag(),
                                        calc_alg_context
                                            .ontology_arenas()
                                            .concept(concept)
                                            .get_concept_tag(),
                                        disjunction_node.raw,
                                        disjunction_tag,
                                        calc_alg_context
                                            .process_context()
                                            .reapply_con_sat_label_set(disjunction_label)
                                            .get_concept_count(),
                                    );
                                }
                                let shared_copy_head = if copied_node.is_some()
                                    && calc_alg_context
                                        .process_context()
                                        .sat_node(disjunction_node)
                                        .get_copy_individual_node()
                                        == copied_node
                                {
                                    let copied_label = calc_alg_context
                                        .process_context()
                                        .sat_node(copied_node)
                                        .reapply_con_sat_label_set;
                                    let target_label = calc_alg_context
                                        .process_context()
                                        .sat_node(*process_indi)
                                        .reapply_con_sat_label_set;
                                    if copied_label.is_some() && target_label.is_some() {
                                        let candidate = calc_alg_context
                                            .process_context()
                                            .reapply_con_sat_label_set(copied_label)
                                            .get_concept_saturation_description_linker();
                                        if candidate.is_some() {
                                            let desc = calc_alg_context
                                                .process_context()
                                                .con_sat_desc(candidate);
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
                                let mut descriptor = calc_alg_context
                                    .process_context()
                                    .reapply_con_sat_label_set(disjunction_label)
                                    .get_concept_saturation_description_linker();
                                while descriptor.is_some() && descriptor != shared_copy_head {
                                    let (adding_concept, adding_negation, next) = {
                                        let value = calc_alg_context
                                            .process_context()
                                            .con_sat_desc(descriptor);
                                        (
                                            value.get_concept(),
                                            value.get_negation(),
                                            value.get_next_concept_desciptor(),
                                        )
                                    };
                                    if debug_copy {
                                        let adding = calc_alg_context
                                            .ontology_arenas()
                                            .concept(adding_concept);
                                        let adding_op = adding.get_operator_code();
                                        if matches!(adding_op, CCSOME | CCAQSOME) {
                                            let fillers = adding
                                                .get_operand_list()
                                                .iter()
                                                .map(|operand| {
                                                    calc_alg_context
                                                        .ontology_arenas()
                                                        .concept(operand.target)
                                                        .get_concept_tag()
                                                        .to_string()
                                                })
                                                .collect::<Vec<_>>()
                                                .join(",");
                                            eprintln!(
                                                "SAT-COPY-SOME concept={} neg={} role={} fillers=[{}]",
                                                adding.get_concept_tag(),
                                                adding_negation,
                                                if adding.get_role().is_some() {
                                                    calc_alg_context
                                                        .ontology_arenas()
                                                        .role(adding.get_role())
                                                        .get_role_tag()
                                                } else {
                                                    -1
                                                },
                                                fillers,
                                            );
                                        }
                                    }
                                    self.add_concept_filtered_to_individual(
                                        adding_concept,
                                        adding_negation,
                                        process_indi,
                                        calc_alg_context,
                                    );
                                    descriptor = next;
                                }
                                // w6: the automaton members of the probe label are not in
                                // the chain walked above. Copy those the target does not
                                // hold yet (a member the target holds was inserted there
                                // and takes its own rule application; the chain walk skips
                                // the shared base part on the same ground). Empty when the
                                // lane is off.
                                let lane_descriptors = calc_alg_context
                                    .process_context()
                                    .sat_label_lane_descriptors(disjunction_label);
                                for lane_descriptor in lane_descriptors {
                                    let adding_concept = calc_alg_context
                                        .process_context()
                                        .con_sat_desc(lane_descriptor)
                                        .get_concept();
                                    let adding_tag = calc_alg_context
                                        .ontology_arenas()
                                        .concept(adding_concept)
                                        .get_concept_tag();
                                    let target_label = calc_alg_context
                                        .process_context()
                                        .sat_node(*process_indi)
                                        .reapply_con_sat_label_set;
                                    if target_label.is_some()
                                        && calc_alg_context
                                            .process_context()
                                            .sat_label_lane_contains(target_label, adding_tag)
                                    {
                                        continue;
                                    }
                                    self.add_concept_filtered_to_individual(
                                        adding_concept,
                                        false,
                                        process_indi,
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

    // =======================================================================
    // ELSE rule (cpp 6102–6105) — ported LIVE (pure sibling delegation).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyELSERule`.
    ///
    /// The catch-all for operators the cheap saturation cannot handle precisely:
    /// flag the node INSUFFICIENT and record that an insufficient node occurred
    /// (so the complete algorithm revisits it).
    pub fn apply_else_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let _ = con_sat_pro_linker;
        // W4-DEFER[api]: the `INDSATFLAGINSUFFICIENT` mask + the sibling status/flag
        // helpers land with the saturation status-flag / loop units (group L / B,
        // PU-SAT-11 / PU-SAT-1); the forwarding calls are the whole logic of this rule.
        self.update_direct_adding_individual_status_flags(
            *process_indi,
            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
            calc_alg_context,
        );
        self.set_insufficient_node_occured(calc_alg_context);
    }

    // =======================================================================
    // EQCAND rule (cpp 6145–6148).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyEQCANDRule`.
    ///
    /// C++ structure:
    /// ```text
    /// conDes = conSatProLinker->getConceptSaturationDescriptor()
    /// addCriticalConceptDescriptor(conDes, CCT_EQCANDIDATE, processIndi, mCalcAlgContext)
    /// ```
    pub fn apply_eqcand_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        self.add_critical_concept_descriptor(
            con_des,
            CCT_EQCANDIDATE,
            process_indi,
            calc_alg_context,
        );
    }

    // =======================================================================
    // BOTTOM rule (cpp 6150–6152) — ported LIVE (pure sibling delegation).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applyBOTTOMRule`.
    ///
    /// `⊥` in the label: flag the node CLASHED.
    pub fn apply_bottom_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let _ = con_sat_pro_linker;
        // W4-DEFER[api]: the `INDSATFLAGCLASHED` mask + the sibling
        // `updateDirectAddingIndividualStatusFlags` land with the saturation
        // status-flag unit (group L, PU-SAT-11); the call is the whole rule.
        if super::sat_clash_trace_enabled() {
            let indi = calc_alg_context
                .process_context()
                .sat_node(*process_indi)
                .get_individual_id();
            eprintln!("SAT-CLASH s03-bottom node={:?} indi={}", process_indi, indi);
        }
        self.update_direct_adding_individual_status_flags(
            *process_indi,
            IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCLASHED,
            calc_alg_context,
        );
    }

    // =======================================================================
    // Automaton transition helpers (cpp 6682–6726) — ported LIVE.
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::addAutomateTransitionOperands`.
    ///
    /// Walks a qualified-`∀` automaton concept: recurse through `CCFS_AQAND_TYPE`
    /// conjuncts, and at a `CCFS_AQALL_TYPE` state whose role matches the
    /// transition role, add each `∀`-operand to the node. Pure concept/role-arena
    /// recursion; the per-operand leaf is the sibling `addConceptFilteredToIndividual`.
    pub fn add_automate_transition_operands(
        &mut self,
        process_indi: &mut SatNodeId,
        automat_concept: ConceptId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let automat_concept_operator = calc_alg_context
            .ontology_arenas()
            .concept(automat_concept)
            .get_concept_operator();
        if automat_concept_operator.has_partial_operator_code_flag(CCFS_AQAND_TYPE) {
            // KONCLUDE-PORT-NOTE[ownership]: snapshot operands before the recursive
            // `&mut` calls so the terminology-arena read borrow is released first.
            let operands: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(automat_concept)
                .get_operand_list()
                .to_vec();
            for op_link in operands {
                let automate_operand_concept = op_link.target;
                self.add_automate_transition_operands(
                    process_indi,
                    automate_operand_concept,
                    role,
                    calc_alg_context,
                );
            }
        } else if automat_concept_operator.has_partial_operator_code_flag(CCFS_AQALL_TYPE) {
            let automate_role = calc_alg_context
                .ontology_arenas()
                .concept(automat_concept)
                .get_role();
            if automate_role == role {
                let operands: Vec<NegLink<ConceptId>> = calc_alg_context
                    .ontology_arenas()
                    .concept(automat_concept)
                    .get_operand_list()
                    .to_vec();
                for op_link in operands {
                    let automate_operand_concept = op_link.target;
                    let automate_operand_concept_negation = op_link.negated;
                    // W4-DEFER[api]: addConceptFilteredToIndividual (4-arg overload) is a
                    // sibling (group K, PU-SAT-11); overload-name reconcile pending.
                    self.add_concept_filtered_to_individual(
                        automate_operand_concept,
                        automate_operand_concept_negation,
                        process_indi,
                        calc_alg_context,
                    );
                }
            }
        }
    }

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::testAutomateTransitionOperandsAddable`.
    ///
    /// The pre-test twin of `addAutomateTransitionOperands`: returns whether any
    /// `∀`-operand of the matching automaton state is still missing from the
    /// node's saturation label.
    ///
    /// C++ structure:
    /// ```text
    /// if operator has CCFS_AQAND_TYPE:
    ///   for op in automatConcept->getOperandList():
    ///     if testAutomateTransitionOperandsAddable(processIndi, op, role, ...): return true
    /// elif operator has CCFS_AQALL_TYPE:
    ///   if automatConcept->getRole() == role:
    ///     conSet = processIndi->getReapplyConceptSaturationLabelSet(false)
    ///     for op in automatConcept->getOperandList() (opNeg = op->isNegated()):
    ///       if !conSet->containsConcept(op, opNeg): return true
    /// return false
    /// ```
    pub fn test_automate_transition_operands_addable(
        &mut self,
        process_indi: &mut SatNodeId,
        automat_concept: ConceptId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let automat_concept_operator = calc_alg_context
            .ontology_arenas()
            .concept(automat_concept)
            .get_concept_operator();
        if automat_concept_operator.has_partial_operator_code_flag(CCFS_AQAND_TYPE) {
            let operands: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .concept(automat_concept)
                .get_operand_list()
                .to_vec();
            for op_link in operands {
                if self.test_automate_transition_operands_addable(
                    process_indi,
                    op_link.target,
                    role,
                    calc_alg_context,
                ) {
                    return true;
                }
            }
        } else if automat_concept_operator.has_partial_operator_code_flag(CCFS_AQALL_TYPE) {
            let automate_role = calc_alg_context
                .ontology_arenas()
                .concept(automat_concept)
                .get_role();
            if automate_role == role {
                let label_set = calc_alg_context
                    .process_context_mut()
                    .sat_node_reapply_concept_saturation_label_set(*process_indi, false);
                let operands: Vec<NegLink<ConceptId>> = calc_alg_context
                    .ontology_arenas()
                    .concept(automat_concept)
                    .get_operand_list()
                    .to_vec();
                for op_link in operands {
                    let operand_tag = calc_alg_context
                        .ontology_arenas()
                        .concept(op_link.target)
                        .get_concept_tag();
                    let mut con_sat_des = ConceptSaturationDescriptorId::NONE;
                    let mut imp_reapply_con_sat_des =
                        ImplicationReapplyConceptSaturationDescriptorId::NONE;
                    let contained = label_set.is_some()
                        && calc_alg_context
                            .process_context()
                            .sat_label_get_concept_saturation_descriptor_by_tag(label_set, operand_tag,
                                &mut con_sat_des,
                                &mut imp_reapply_con_sat_des,
                            )
                        && con_sat_des.is_some()
                        && calc_alg_context
                            .process_context()
                            .con_sat_desc(con_sat_des)
                            .get_negation()
                            == op_link.negated;
                    if !contained {
                        return true;
                    }
                }
            }
        }
        false
    }

    // =======================================================================
    // SELF rule (cpp 6856–6905).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applySELFRule`.
    ///
    /// A `∃R.Self` adds, for every indirect super-role, the role's domain and
    /// range concepts to the node and installs a self-connected backward-propagation
    /// link (replaying any newly applicable backward-propagation concepts).
    ///
    /// C++ structure:
    /// ```text
    /// STATINC(SELFRULEAPPLICATIONCOUNT)
    /// conDes = conSatProLinker->getConceptSaturationDescriptor()
    /// conNegation = conDes->getNegation(); concept = conDes->getConcept(); role = concept->getRole()
    /// taskMemMan = nullptr; backPropHash = nullptr; conSet = nullptr
    /// for superRoleIt in role->getIndirectSuperRoleList():
    ///   superRole = superRoleIt->getData()
    ///   for domainConLinkerIt in superRole->getDomainRangeConceptList(superRoleIt->isNegated()):
    ///     if !conSet: conSet = processIndi->getReapplyConceptSaturationLabelSet(true)
    ///     addConceptFilteredToIndividual(domainConcept, domainConceptNegation, processIndi, conSet, false, ...)
    ///   for rangeConLinkerIt in superRole->getDomainRangeConceptList(!superRoleIt->isNegated()):
    ///     if !conSet: conSet = processIndi->getReapplyConceptSaturationLabelSet(true)
    ///     addConceptFilteredToIndividual(rangeConcept, rangeConceptNegation, processIndi, conSet, false, ...)
    ///   if !taskMemMan: taskMemMan = mCalcAlgContext->getUsedProcessTaskMemoryAllocationManager()
    ///   backPropLink = alloc CBackwardSaturationPropagationLink(); backPropLink->initBackwardPropagationLink(processIndi, superRole)
    ///   if !backPropHash: backPropHash = processIndi->getRoleBackwardPropagationHash(true)
    ///   backPropReapplyDes = backPropHash->addSelfConnectedBackwardPropagationLink(superRole, backPropLink)
    ///   if backPropReapplyDes: applyBackwardPropagationConcepts(processIndi, backPropReapplyDes, mCalcAlgContext)
    /// ```
    pub fn apply_self_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // Ported (docs/HYBRID-CB-HT.md section 20).
        let con_des = calc_alg_context
            .process_context()
            .con_sat_proc_linker(con_sat_pro_linker)
            .get_concept_saturation_descriptor();
        let concept = calc_alg_context
            .process_context()
            .con_sat_desc(con_des)
            .get_concept();
        let role = calc_alg_context.ontology_arenas().concept(concept).get_role();
        let mut con_set = super::satellites::ReapplyConceptSaturationLabelSetId::NONE;
        // KONCLUDE-PORT-NOTE[identity]: reflexive-entry list, as at every
        // other saturation super-role walk (s02 `saturation_indirect_super_roles`).
        let super_roles: Vec<NegLink<RoleId>> =
            Self::saturation_indirect_super_roles(role, calc_alg_context);
        for super_role_link in super_roles {
            let super_role = super_role_link.target;
            // KONCLUDE-PORT-NOTE[exactness]: cpp 6853 has no disjoint-role
            // test here, but a self link on a role with disjoint roles can
            // clash (Disjoint(R,S) with Self on both, or an asymmetric R,
            // i.e. R disjoint from its inverse) and saturation has no rule
            // that would see it. Flag the node INSUFFICIENT exactly as
            // createSuccessorForConcept does for such roles (cpp 7026–7029),
            // which only sends the node to completion.
            if !calc_alg_context
                .ontology_arenas()
                .role(super_role)
                .disjoint_roles
                .is_empty()
            {
                self.update_direct_adding_individual_status_flags(
                    *process_indi,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            }
            let domain_concepts: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .role(super_role)
                .get_domain_range_concept_list(super_role_link.negated)
                .to_vec();
            for domain_link in domain_concepts {
                if con_set.is_none() {
                    con_set = calc_alg_context
                        .process_context_mut()
                        .sat_node_reapply_concept_saturation_label_set(*process_indi, true);
                }
                self.add_concept_filtered_to_individual_label_set(
                    domain_link.target,
                    domain_link.negated,
                    process_indi,
                    con_set,
                    false,
                    calc_alg_context,
                );
            }
            let range_concepts: Vec<NegLink<ConceptId>> = calc_alg_context
                .ontology_arenas()
                .role(super_role)
                .get_domain_range_concept_list(!super_role_link.negated)
                .to_vec();
            for range_link in range_concepts {
                if con_set.is_none() {
                    con_set = calc_alg_context
                        .process_context_mut()
                        .sat_node_reapply_concept_saturation_label_set(*process_indi, true);
                }
                self.add_concept_filtered_to_individual_label_set(
                    range_link.target,
                    range_link.negated,
                    process_indi,
                    con_set,
                    false,
                    calc_alg_context,
                );
            }
            // backPropLink->initBackwardPropagationLink(processIndi, superRole);
            // backPropHash->addSelfConnectedBackwardPropagationLink(superRole, backPropLink)
            let node = *process_indi;
            let back_prop_reapply_des = calc_alg_context
                .process_context_mut()
                .sat_node_add_self_connected_backward_propagation_link(node, super_role, node);
            if back_prop_reapply_des.is_some() {
                self.apply_backward_propagation_concepts(
                    *process_indi,
                    back_prop_reapply_des,
                    calc_alg_context,
                );
            }
            // w6: nothing when no transition waits in a shared set. (When the
            // self link was there before, its operands are in the label.)
            let back_prop_hash = calc_alg_context
                .process_context()
                .sat_node(node)
                .role_back_prop_hash;
            if back_prop_hash.is_some() {
                self.apply_backward_propagation_set(
                    *process_indi,
                    back_prop_hash,
                    super_role,
                    calc_alg_context,
                );
            }
            // KONCLUDE-PORT-NOTE[exactness]: the counterpart of the guard in
            // `apply_atmost_rule` for an at-most restriction that is already
            // in the label: the self edge fills one `super_role`-neighbour
            // slot that no cardinality check counts.
            if Self::sat_node_label_has_atmost_on_role(*process_indi, super_role, calc_alg_context) {
                self.update_direct_adding_individual_status_flags(
                    *process_indi,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    calc_alg_context,
                );
                self.set_insufficient_node_occured(calc_alg_context);
            }
        }
    }

    // =======================================================================
    // SOME rule (cpp 6925–6928) — ported LIVE (pure sibling delegation).
    // =======================================================================

    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::applySOMERule`.
    ///
    /// An existential restriction creates exactly one successor (cardinality 1)
    /// for the concept — the whole body forwards to `createSuccessorForConcept`.
    pub fn apply_some_rule(
        &mut self,
        process_indi: &mut SatNodeId,
        con_sat_pro_linker: ConceptSaturationProcessLinkerId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // W4-DEFER[api]: STATINC(SOMERULEAPPLICATIONCOUNT) — profiling stat, no-op port.
        // `createSuccessorForConcept` is a sibling (group C, PU-SAT-2); the call is
        // the whole rule.
        self.create_successor_for_concept(process_indi, con_sat_pro_linker, 1, calc_alg_context);
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::model::concept::Concept;
    use super::super::super::model::op::{CCAND, CCATOM};
    use super::super::super::model::role::Role;
    use super::super::super::model::Id;
    use super::super::super::process::sat_node::IndividualSaturationProcessNode;
    use super::super::algorithm::SaturationTaskHandleAlgorithm;
    use super::super::satellites::{ConceptSaturationDescriptor, ConceptSaturationProcessLinker};
    use super::*;

    fn concept_process_linker(
        ctx: &mut CalculationAlgorithmContextBase,
        concept: ConceptId,
        negated: bool,
    ) -> ConceptSaturationProcessLinkerId {
        let mut descriptor = ConceptSaturationDescriptor::new();
        descriptor.init_concept_saturation_descriptor(concept, negated);
        let descriptor = ctx.process_context_mut().alloc_con_sat_desc(descriptor);
        let mut linker = ConceptSaturationProcessLinker::new();
        linker.init_concept_saturation_process_linker(descriptor);
        ctx.process_context_mut().alloc_con_sat_proc_linker(linker)
    }

    fn role(ctx: &mut CalculationAlgorithmContextBase, tag: Cint64) -> RoleId {
        let mut role = Role::new();
        role.set_role_tag(tag);
        ctx.ontology_arenas_mut().alloc_role(role)
    }

    #[test]
    fn s03_apply_and_does_not_replay_operands_into_copy_dependents() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(291);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let conjunction = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAND)
                .set_concept_tag(293)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut source = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let dependent = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(source, true);
        let dependent_label = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(dependent, true);
        ctx.process_context_mut()
            .sat_node_mut(source)
            .add_copy_depending_individual_node_linker(NegLink {
                target: dependent,
                negated: false,
            });
        let linker = concept_process_linker(&mut ctx, conjunction, false);

        algo.apply_and_rule(&mut source, linker, &mut ctx);

        assert_eq!(
            SaturationTaskHandleAlgorithm::sat_label_set_contains_concept_get_negation(
                ctx.process_context()
                    .sat_node(source)
                    .reapply_con_sat_label_set,
                operand,
                &ctx,
            ),
            Some(false),
        );
        assert_eq!(
            SaturationTaskHandleAlgorithm::sat_label_set_contains_concept_get_negation(
                dependent_label,
                operand,
                &ctx,
            ),
            None,
        );
    }

    #[test]
    fn s03_apply_implication_rule_executes_single_operand() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let conclusion = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(301);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let implication = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATOM)
                .set_concept_tag(303)
                .add_operand_linker(conclusion, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let linker = concept_process_linker(&mut ctx, implication, false);

        algo.apply_implication_rule(&mut node, linker, &mut ctx);

        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, false);
        let conclusion_tag = ctx.ontology_arenas().concept(conclusion).get_concept_tag();
        let mut conclusion_descriptor = Id::NONE;
        let mut imp_reapply = Id::NONE;
        assert!(ctx
            .process_context()
            .sat_label_get_concept_saturation_descriptor_by_tag(label_set, conclusion_tag,
                &mut conclusion_descriptor,
                &mut imp_reapply,
            ));
        assert!(conclusion_descriptor.is_some());
    }

    #[test]
    fn s03_apply_implication_rule_queues_next_trigger() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let conclusion = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(311);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let trigger = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(313);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let implication = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCATOM)
                .set_concept_tag(315)
                .add_operand_linker(conclusion, false)
                .add_operand_linker(trigger, false)
                .set_operand_count(2);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let linker = concept_process_linker(&mut ctx, implication, false);

        algo.apply_implication_rule(&mut node, linker, &mut ctx);

        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, false);
        let trigger_tag = ctx.ontology_arenas().concept(trigger).get_concept_tag();
        let trigger_data = ctx
            .process_context()
            .reapply_con_sat_label_set(label_set)
            .concept_des_dep_hash
            .get(&trigger_tag)
            .copied()
            .expect("trigger tag should receive an implication reapply entry");
        assert!(trigger_data.con_sat_des.is_none());
        assert!(trigger_data.imp_reapply_con_sat_des.is_some());
    }

    #[test]
    fn s03_tableau_dispatch_positive_bottom_flags_clash() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let bottom = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCBOTTOM).set_concept_tag(321);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let linker = concept_process_linker(&mut ctx, bottom, false);

        algo.apply_tableau_saturation_rule(&mut node, linker, &mut ctx);

        assert!(ctx
            .process_context()
            .sat_node(node)
            .direct_status_flags
            .has_clashed_flag());
    }

    #[test]
    fn s03_tableau_dispatch_unknown_operator_uses_else_rule() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let unknown = {
            let mut concept = Concept::new();
            concept.set_operator_code(999).set_concept_tag(323);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let linker = concept_process_linker(&mut ctx, unknown, false);

        algo.apply_tableau_saturation_rule(&mut node, linker, &mut ctx);

        assert!(ctx
            .process_context()
            .sat_node(node)
            .direct_status_flags
            .has_insufficient_flag());
        assert!(ctx.processing_data_box().is_insufficient_node_occured());
    }

    #[test]
    fn s03_tableau_dispatch_positive_implication_executes_rule() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let conclusion = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(331);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let implication = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCIMPL)
                .set_concept_tag(333)
                .add_operand_linker(conclusion, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        let linker = concept_process_linker(&mut ctx, implication, false);

        algo.apply_tableau_saturation_rule(&mut node, linker, &mut ctx);

        let label_set = ctx
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, false);
        let conclusion_tag = ctx.ontology_arenas().concept(conclusion).get_concept_tag();
        let mut conclusion_descriptor = Id::NONE;
        let mut imp_reapply = Id::NONE;
        assert!(ctx
            .process_context()
            .sat_label_get_concept_saturation_descriptor_by_tag(label_set, conclusion_tag,
                &mut conclusion_descriptor,
                &mut imp_reapply,
            ));
        assert!(conclusion_descriptor.is_some());
    }

    #[test]
    fn s03_test_automate_transition_operands_addable_missing_aqall_operand() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = role(&mut ctx, 401);
        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(403);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let aqall = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAQALL)
                .set_concept_tag(405)
                .set_role(role)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());

        assert!(algo.test_automate_transition_operands_addable(&mut node, aqall, role, &mut ctx));
    }

    #[test]
    fn s03_test_automate_transition_operands_addable_existing_operand_not_addable() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = role(&mut ctx, 411);
        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(413);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let aqall = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAQALL)
                .set_concept_tag(415)
                .set_role(role)
                .add_operand_linker(operand, true)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());
        ctx.process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(node, true);
        algo.add_concept_filtered_to_individual(operand, true, &mut node, &mut ctx);

        assert!(!algo.test_automate_transition_operands_addable(&mut node, aqall, role, &mut ctx));
    }

    #[test]
    fn s03_test_automate_transition_operands_addable_role_mismatch_is_false() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let transition_role = role(&mut ctx, 421);
        let other_role = role(&mut ctx, 423);
        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(425);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let aqall = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAQALL)
                .set_concept_tag(427)
                .set_role(other_role)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());

        assert!(!algo.test_automate_transition_operands_addable(
            &mut node,
            aqall,
            transition_role,
            &mut ctx
        ));
    }

    #[test]
    fn s03_test_automate_transition_operands_addable_recurses_through_aqand() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = role(&mut ctx, 431);
        let operand = {
            let mut concept = Concept::new();
            concept.set_operator_code(CCATOM).set_concept_tag(433);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let aqall = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAQALL)
                .set_concept_tag(435)
                .set_role(role)
                .add_operand_linker(operand, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let aqand = {
            let mut concept = Concept::new();
            concept
                .set_operator_code(CCAQAND)
                .set_concept_tag(437)
                .add_operand_linker(aqall, false)
                .set_operand_count(1);
            ctx.ontology_arenas_mut().alloc_concept(concept)
        };
        let mut node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::default());

        assert!(algo.test_automate_transition_operands_addable(&mut node, aqand, role, &mut ctx));
    }
}
