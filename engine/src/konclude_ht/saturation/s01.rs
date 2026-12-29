//! `saturation::s01` — SAT method-batch unit #1 (Driver + config + lifecycle).
//!
//! Faithful port of the FIRST saturation port unit (PU-SAT-1, groups A + B in
//! `manifest/03-saturation-calc.md`) of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp`:
//!   - ctor jump-table + config defaults     `…::…SaturationTaskHandleAlgorithm` [43-172]
//!   - `readCalculationConfig`               [179-242]
//!   - `createCalculationAlgorithmContext`   [245-250]
//!   - `handleTask` (main saturation loop)   [254-514]
//!   - `hasRemainingExtensionProcessingNodes`            [689-698]
//!   - `hasRemainingMergingCriticalExtensionProcessingNodes` [702-713]
//!   - `continueNominalDelayedIndividualNodeProcessing`  [718-757]
//!   - `completeSaturatedIndividualNodes`    [760-785]
//!   - `hasRemainingProcessingNodes`         [788-793]
//!   - `setDelayedNominalProcessingOccured`  [6910-6912]
//!   - `setInsufficientNodeOccured`          [6915-6917]
//!   - `setProblematicEQCandidateOccured`    [6920-6922]
//!   - `addIndividualToProcessingQueue`      [7119-7125]
//!   - `addUninitializedIndividualToProcessingQueue` [7127-7131]
//!   - `addIndividualToCompletionQueue`      [7135-7141]
//! (The empty C++ `~CCalculationTableauApproximationSaturationTaskHandleAlgorithm`
//! dtor [175-176] maps to Rust `Drop`; no body needed.)
//!
//! CONTEXT CONVENTION — every saturation method takes the SHARED
//! `CCalculationAlgorithmContextBase* calcAlgContext`, so it is threaded as
//! `calc_alg_context: &mut super::super::completion::context::CalculationAlgorithmContextBase`.
//! Ids resolve via its accessors: saturation nodes
//! `calc_alg_context.process_context().sat_node(id)` / `_mut` / `_mut().alloc_sat_node`;
//! the per-test databox `calc_alg_context.processing_data_box_mut()`. Sibling
//! saturation methods are `self.x(...)`.
//!
//! KONCLUDE-PORT-NOTE[ownership]: the C++ loop predicates take an explicit
//! `CProcessingDataBox* processingDataBox` param that is always
//! `calcAlgContext->getUsedProcessingDataBox()` (== the algorithm's
//! `mProcessingDataBox`). In the port the databox is OWNED BY the context, so the
//! redundant param is dropped and the databox is resolved from `calc_alg_context`.
//!
//! KONCLUDE-PORT-NOTE[api]: the `CIndividualSaturationProcessNodeLinker` queue
//! abstraction is COLLAPSED in the port — the databox queues hold `SatNodeId`
//! directly (`process/db5.rs`), so `linker->getData()` / `getProcessingIndividual()`
//! is the taken id itself, and the linker's `isProcessingQueued`/`setProcessingQueued`/
//! `clearProcessingQueued` flag (not yet ported) is a `// W2-DEFER[api]` stub.
//! The Task / Scheduler / processor-communicator / analyser / backend-cache
//! subsystems are not ported (`// W6-DEFER[api]`), exceptions become early returns
//! (`// W3-DEFER[exceptions]`), the rule member-fn-pointer jump tables are opaque
//! (`// W4-DEFER[pointer-alias]`), and `STATINC` is a stats macro no-op
//! (`// W3-DEFER[macro]`). Control flow and order of operations are preserved.

#![allow(
    unused_variables,
    unused_mut,
    unused_assignments,
    dead_code,
    clippy::collapsible_if,
    clippy::collapsible_else_if
)]

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::completion::stubs::{
    CalculationConfigurationExtension, SatisfiableCalculationTask,
};
use super::super::model::substrate::{Cint64, Id, INVALID};
use super::super::model::ConceptId;
use super::super::process::SatNodeId;
use super::stubs::{
    SatisfiableTaskSaturationOccurrenceStatisticsCollector,
    SaturationNodeBackendAssociationCacheHandler,
};

/// Opt-in progress beacon for diagnosing a rule application that does not
/// return to the synchronous driver's budget check. Atomics keep the observer
/// independent of the mutable calculus state; the production path allocates
/// and writes nothing unless `KM_SAT_RULE_WATCH=1` is set.
struct SaturationRuleWatch {
    done: std::sync::atomic::AtomicBool,
    node: std::sync::atomic::AtomicI64,
    concept: std::sync::atomic::AtomicI64,
    operator: std::sync::atomic::AtomicI64,
    negated: std::sync::atomic::AtomicBool,
    applications: std::sync::atomic::AtomicU64,
    phase: std::sync::atomic::AtomicU64,
}

struct SaturationRuleWatchGuard(std::sync::Arc<SaturationRuleWatch>);

impl Drop for SaturationRuleWatchGuard {
    fn drop(&mut self) {
        self.0
            .done
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

impl super::algorithm::SaturationTaskHandleAlgorithm {
    /// Port of
    /// `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::CCalculationTableauApproximationSaturationTaskHandleAlgorithm`
    /// (the ctor, .cpp 43-172).
    ///
    /// KONCLUDE-PORT-NOTE[uninit]: `algorithm.rs::new()` already zero/empty-inits
    /// every field; this faithful ctor starts from it and then applies the two
    /// ctor-injected handles plus the specific (non-default) config-flag / size
    /// constants the C++ ctor assigns. The per-operator rule jump-table population
    /// is deferred (see the `[pointer-alias]` block below).
    pub fn new_with_handlers(
        backend_ass_cace_handler: Id<SaturationNodeBackendAssociationCacheHandler>,
        sat_task_occ_stat_collector: Id<SatisfiableTaskSaturationOccurrenceStatisticsCollector>,
    ) -> Self {
        // mProcessingDataBox = nullptr; mCalcAlgContext = nullptr; (already INVALID)
        let mut algo = Self::new();

        // mBackendAssCaceHandler = backendAssCaceHandler;
        algo.backend_ass_cace_handler = backend_ass_cace_handler;
        // mSatTaskOccStatCollector = satTaskOccStatCollector;
        algo.sat_task_occ_stat_collector = sat_task_occ_stat_collector;

        // mPosJumpFuncVec = &mPosTableauRuleJumpFuncVec[mRuleFuncCount/2];
        // mNegJumpFuncVec = &mNegTableauRuleJumpFuncVec[mRuleFuncCount/2];
        // for (i<mRuleFuncCount) { mPos/NegTableauRuleJumpFuncVec[i] = nullptr; }
        // W4-DEFER[pointer-alias]: `TableauRuleFunction` is a pointer-to-member of
        // the apply*Rule methods; the offset jump-func pointers and the per-operator
        // slot assignments (.cpp 53-108: CCDATATYPE→applyDATATYPERule,
        // CCBOTTOM→applyBOTTOMRule, CCATOM→applyNONERule, CCTOP/CCAND/CCAQAND/
        // CCIMPLAQAND/CCBRANCHAQAND/CCSUB/CCIMPLTRIG/CCBRANCHTRIG/CCEQ→applyANDRule,
        // CCALL/CCAQALL/CCIMPLALL/CCBRANCHALL/CCBRANCHAQALL/CCIMPLAQALL→applyALLRule,
        // CCSOME/CCAQSOME→applySOMERule, CCAQCHOOCE→applyAutomatChooseRule,
        // CCOR→applyORRule, CCIMPL/CCBRANCHIMPL→applyIMPLICATIONRule,
        // CCEQCAND→applyEQCANDRule, CCSELF→applySELFRule, CCATLEAST→applyATLEASTRule,
        // CCATMOST→applyATMOSTRule, CCVALUE→applyVALUERule, CCNOMINAL→applyNOMINALRule,
        // CCDATALITERAL→applyDATALITERALRule; plus the neg-vec entries
        // CCATMOST→applyATLEASTRule, CCATLEAST→applyATMOSTRule, CCOR/CCEQ→applyANDRule,
        // CCALL→applySOMERule, CCSOME→applyALLRule, CCAQCHOOCE→applyAutomatChooseRule,
        // CCAND→applyORRule, CCSUB/CCATOM→applyNONERule) become a dispatch table that
        // lands with the rule units (SAT u03/u04). The slots stay `INVALID` here
        // (already null from `new()`).

        // mLastConfig = nullptr; (already Id::NONE)
        // counters all 0; mDebugTestingSaturationTask = nullptr; (already from new())

        // --- the specific (non-default) config flags / sizes the ctor assigns ---
        algo.conf_implication_adding_skipping = true; // 139
        algo.conf_force_all_concept_insertion = false; // 140
        algo.conf_debugging_write_data = false; // 141
        algo.conf_debugging_write_data_saturation_tasks = false; // 142
        algo.conf_force_all_copy_instead_of_substituition = false; // 143

        algo.conf_add_critical_concepts_to_queues = false; // 145
        algo.conf_directly_critical_to_insufficient = true; // 146
        algo.conf_check_critical_concepts = false; // 147
        algo.conf_all_concepts_extension_processing = false; // 148
        algo.conf_functional_concepts_extension_processing = false; // 149
        algo.conf_concepts_extension_processing = false; // 150

        algo.conf_resolve_operand_concept_size = 100; // 152
        algo.conf_referred_node_many_concept_count = 500; // 153
        algo.conf_many_concept_referred_node_count_process_limit = 2; // 154
        algo.conf_referred_node_concept_count_process_limit = 1500; // 155
        algo.conf_referred_node_unprocessed_count_process_limit = 1; // 156
        algo.conf_referred_node_checking_depth = 5; // 157
        algo.conf_occurrence_statistics_collection = 1; // 158 (true)

        algo.conf_copy_node_from_top_individual_for_many_concepts = true; // 160
        algo.conf_force_many_concept_saturation = 0; // 161 (false)
        algo.wrote_functional_succ_pred_merging_debug_string = false; // 162

        // Disabled: extended at-most mergeability is an unproven heuristic
        // (a45 BLOCKER-1 / OLDER-1); keep only provably complete simple subset
        // merging and mark incomparable at-most merges insufficient.
        algo.conf_detailed_merging_test_for_atmost_critical_testing = false; // 164
        algo.conf_simple_merging_test_for_atmost_critical_testing = true; // 165

        algo.conf_delayed_merging_critical_atmost_concepts = true; // 167
        algo.conf_delayed_merging_critical_atmost_concepts_cardinality_size = 100; // 168

        // mSuccessorConnectedNominalUpdatedCount / mMaximumCardinalityCandidatesUpdatedCount
        // = 0; (already from new())
        algo
    }

    /// Port of `readCalculationConfig` (.cpp 179-242).
    pub fn read_calculation_config(&mut self, sat_calc_task: Id<SatisfiableCalculationTask>) {
        // CCalculationConfigurationExtension* config = satCalcTask->getCalculationConfiguration();
        // W6-DEFER[api]: the Task subsystem (CSatisfiableCalculationTask) is not
        // ported; the configuration pointer is unavailable here.
        let config: Id<CalculationConfigurationExtension> = Id::NONE;
        if config != self.last_config {
            if config.is_some() {
                // W6-DEFER[api]: ontology / structure-summary reads
                //   CConcreteOntology* ontology = satCalcTask->getProcessingDataBox()->getOntology();
                //   COntologyStructureSummary* ontStructureSummary = ontology->getStructureSummary();
                self.conf_force_all_concept_insertion = false; // 185
                self.conf_force_all_copy_instead_of_substituition = false; // 186
                self.conf_implication_adding_skipping = true; // 187
                                                              // W6-DEFER[api]: config->isDebuggingWriteDataActivated() etc.
                self.conf_debugging_write_data = false; // 188 (config getter deferred)
                self.conf_debugging_write_data_saturation_tasks = false; // 189 (deferred)
                                                                         // if (!ontStructureSummary || !ontStructureSummary->hasOnlyELConceptClasses()
                                                                         //     || ontology->getABox()->getIndividualCount() > 0) { ... }
                                                                         // W6-DEFER[api]: structure-summary / ABox individual-count not ported;
                                                                         // reproduce the body (the common non-pure-EL path).
                {
                    self.conf_force_all_concept_insertion = true; // 191
                    self.conf_implication_adding_skipping = false; // 192
                }

                // W6-DEFER[api]: the following are config-getter driven; values deferred.
                self.conf_directly_critical_to_insufficient = true; // 195 isSaturationDirectCriticalToInsufficientActivated()
                self.conf_add_critical_concepts_to_queues = false; // 196 isSaturationCriticalConceptTestingActivated()
                self.conf_check_critical_concepts = false; // 197 isSaturationCriticalConceptTestingActivated()
                self.conf_concepts_extension_processing = false; // 198 isSaturationSuccessorExtensionActivated()
                self.conf_nominal_processing = false; // 199 isNominalSaturationActivated()

                self.conf_referred_node_many_concept_count = 500; // 201
                self.conf_many_concept_referred_node_count_process_limit = 2; // 202
                self.conf_referred_node_concept_count_process_limit = 1500; // 203
                self.conf_referred_node_unprocessed_count_process_limit = 1; // 204
                self.conf_referred_node_checking_depth = 5; // 205

                self.conf_occurrence_statistics_collection = 1; // 207 isOccurrenceStatisticsCollectionActivated()
            } else {
                self.conf_force_all_copy_instead_of_substituition = false; // 210
                self.conf_force_all_concept_insertion = true; // 211
                self.conf_implication_adding_skipping = true; // 212
                self.conf_nominal_processing = true; // 213
                self.conf_debugging_write_data = false; // 214
                self.conf_debugging_write_data_saturation_tasks = false; // 215

                self.conf_directly_critical_to_insufficient = true; // 217
                self.conf_add_critical_concepts_to_queues = false; // 218
                self.conf_check_critical_concepts = false; // 219
                self.conf_concepts_extension_processing = false; // 220

                self.conf_occurrence_statistics_collection = 1; // 222

                self.conf_referred_node_many_concept_count = 500; // 224
                self.conf_many_concept_referred_node_count_process_limit = 2; // 225
                self.conf_referred_node_concept_count_process_limit = 1500; // 226
                self.conf_referred_node_unprocessed_count_process_limit = 1; // 227
                self.conf_referred_node_checking_depth = 5; // 228
            }

            self.conf_all_concepts_extension_processing = self.conf_concepts_extension_processing; // 232
            self.conf_functional_concepts_extension_processing =
                self.conf_concepts_extension_processing; // 233

            self.last_config = config; // 235
                                       // W6-DEFER[api]: mBackendAssCaceHandler->readCalculationConfig(config);
                                       //                mBackendAssCaceHandler->setWorkingOntology(...);
        }

        //mConfForceAllConceptInsertion = true; (commented out in C++)
    }

    /// Port of `createCalculationAlgorithmContext` (.cpp 245-250).
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: the C++ allocates a
    /// `CCalculationAlgorithmContextBase` from the process context's memory pool and
    /// runs `initTaskProcessContext` / `initCalculationAlgorithmContext`. In the port
    /// the context is OWNED by value (per `manifest/00-type-dag.md` §4: one context
    /// per worker thread); this returns a fresh owned context. The two `init*` calls
    /// (which wire `processorContext` / `processContext` / `satCalcTask` into the
    /// context's `mUsed*` cache) are `// W6-DEFER[api]` until the Task / Scheduler /
    /// ProcessContext-from-task plumbing is ported.
    pub fn create_calculation_algorithm_context(
        &mut self,
        processor_context: Cint64,
        process_context: Cint64,
        sat_calc_task: Id<SatisfiableCalculationTask>,
    ) -> CalculationAlgorithmContextBase {
        // CCalculationAlgorithmContextBase* calcAlgContext =
        //   CObjectAllocator<...>::allocateAndConstruct(processContext->getUsedMemoryAllocationManager());
        let calc_alg_context = CalculationAlgorithmContextBase::new();
        // W6-DEFER[api]: calcAlgContext->initTaskProcessContext(processContext, satCalcTask);
        // W6-DEFER[api]: calcAlgContext->initCalculationAlgorithmContext(processorContext);
        calc_alg_context
    }

    /// Port of `handleTask` (.cpp 254-514) — the main saturation loop driver.
    ///
    /// KONCLUDE-PORT-NOTE[api]: `processorContext`/`task` belong to the unported
    /// Scheduler/Task subsystem (`// W6-DEFER[api]`, opaque `Cint64`). The
    /// `dynamic_cast<CSatisfiableCalculationTask*>` and every
    /// `processorCommunicator`/`taskHandleMemMan`/`CBooleanTaskResult`/analyser call
    /// is deferred; the full saturation loop body (the heart of the unit) is ported
    /// faithfully over the locally-owned `calc_alg_context`.
    pub fn handle_task(&mut self, processor_context: Cint64, task: Cint64) -> bool {
        // CTaskHandleMemoryAllocationManager* processorMemoryManager = processorContext->getTaskHandleMemoryAllocationManager();
        // CTaskProcessorCommunicator* processorCommunicator = processorContext->getTaskProcessorCommunicator();
        // CTaskHandleMemoryAllocationManager* taskHandleMemMan = processorContext->getTaskHandleMemoryAllocationManager();
        // taskHandleMemMan->releaseAllMemory();
        // W6-DEFER[api]: processor memory manager + communicator (Scheduler subsystem).

        // CSatisfiableCalculationTask* satCalcTask = dynamic_cast<CSatisfiableCalculationTask*>(task);
        // W6-DEFER[api]: the Task downcast is unavailable; the satisfiable-task path
        // is preserved structurally below.
        let sat_calc_task: Id<SatisfiableCalculationTask> = Id::NONE;
        if sat_calc_task.is_some() {
            // if (!processorCommunicator->verifyContinueTaskProcessing(satCalcTask)) {
            //     if (!satCalcTask->getTaskStatus()->isProcessable()) {
            //         processorCommunicator->communicateTaskComplete(satCalcTask); return false;
            //     } else { return true; /* continue later */ }
            // }
            // W6-DEFER[api]: task-processing verification (Scheduler subsystem).

            self.read_calculation_config(sat_calc_task); // 277

            self.insufficient_all_count = 0; // 280
            self.insufficient_atmost_count = 0; // 281
            self.insufficient_or_count = 0;
            self.insufficient_eqcand_count = 0;
            self.insufficient_value_count = 0;
            self.insufficient_nominal_count = 0;
            self.predecessor_merged_extension_records.clear();
            self.predecessor_merged_extension_dependents.clear();
            self.predecessor_merged_extension_dep_verified_src_count.clear();
            self.resolved_copy_base_snapshot.clear();
            self.w4_bounce_memo.clear();
            self.w4_bounce_pending.clear();
            self.w4_copies.clear();
            self.w4_ext_owner.clear();

            self.cached_completion_graph_loaded = false; // 284
            self.representative_data_loaded = false; // 285
            self.cached_completion_graph_missing = false; // 286
            self.det_cached_cg_indi_vector = Id::NONE; // 287
            self.non_det_cached_cg_indi_vector = Id::NONE; // 288
            self.non_det_consistency_cg = false; // 289
            self.det_consistency_cg = false; // 290

            // CProcessContext* processContext = satCalcTask->getProcessContext(processorContext);
            let process_context: Cint64 = INVALID; // W6-DEFER[api]
                                                   // CCalculationAlgorithmContextBase* calcAlgContext = createCalculationAlgorithmContext(...);
            let mut calc_alg_context = self.create_calculation_algorithm_context(
                processor_context,
                process_context,
                sat_calc_task,
            );
            // mCalcAlgContext = calcAlgContext; mProcessingDataBox = satCalcTask->getProcessingDataBox();
            // W4-DEFER[pointer-alias]: the self back-aliases of the by-value-owned
            // context/databox stay opaque; all resolution goes through calc_alg_context.
            self.calc_alg_context = INVALID;
            self.processing_data_box = INVALID;

            let mut clashed = false; // 297
            let mut satisfiable = false; // 298
            let mut completed = false; // 299
            let mut paused = false; // 300
            let mut error = false; // 301
            let mut error_code: Cint64 = 0; // 302

            // CProcessTagger* processTagger = calcAlgContext->getUsedProcessTagger();
            // CProcessingDataBox* processingDataBox = calcAlgContext->getUsedProcessingDataBox();
            // CNodeSwitchHistory* nodeSwitchHistory = processingDataBox->getNodeSwitchHistory(true);
            // W6-DEFER[api]: process tagger + node-switch history (not ported).

            let mut indi_processed_count: Cint64 = 0; // 310

            // CIndividualSaturationProcessNode* indiProcSatNode = nullptr; (loop-local below)
            // CConceptProcessDescriptor* conProcDes = nullptr;
            let process_rule_to_task_processing_verification_count: Cint64 = 10; // 315
            let mut remain_process_rule_to_task_processing_verification =
                process_rule_to_task_processing_verification_count; // 316
            let mut separated_saturation = false; // 317
            let mut has_first_processed_node_id = false; // 318
            let mut first_processed_node_id: Cint64 = 0; // 319

            let mut lastindi_proc_sat_node: SatNodeId = Id::NONE; // 321

            // W3-DEFER[exceptions]: the C++ wraps the loop in try { … } catch
            // (CCalculationErrorProcessingException / CMemoryAllocationException / …)
            // setting error/errorCode. Sibling-method throws are deferred, so the
            // body runs straight-line and error stays false.
            {
                // STATINC(TASKPROCESSCHANGECOUNT, calcAlgContext); — W3-DEFER[macro]

                self.continue_nominal_delayed_individual_node_processing(&mut calc_alg_context); // 326

                let mut wrote_extension_proc_debug_string = false; // 328

                while self.has_remaining_merging_critical_extension_processing_nodes(
                    &mut calc_alg_context,
                ) {
                    while self.has_remaining_extension_processing_nodes(&mut calc_alg_context) {
                        while self.has_remaining_processing_nodes(&mut calc_alg_context) {
                            while calc_alg_context
                                .processing_data_box()
                                .has_individual_saturation_process_node_linker()
                            {
                                // linker = take…(); indiProcSatNode = linker->getData();
                                let indi_proc_sat_node_linker = calc_alg_context
                                    .processing_data_box_mut()
                                    .take_individual_saturation_process_node_linker();
                                let mut indi_proc_sat_node = calc_alg_context
                                    .process_context()
                                    .indi_sat_process_node_linker(indi_proc_sat_node_linker)
                                    .get_processing_individual();
                                if calc_alg_context
                                    .process_context()
                                    .sat_node(indi_proc_sat_node)
                                    .is_separated()
                                {
                                    separated_saturation = true; // 340
                                }
                                let individual_id = calc_alg_context
                                    .process_context()
                                    .sat_node(indi_proc_sat_node)
                                    .get_individual_id();
                                if !has_first_processed_node_id
                                    || individual_id < first_processed_node_id
                                {
                                    has_first_processed_node_id = true; // 343
                                    first_processed_node_id = individual_id; // 344
                                }

                                lastindi_proc_sat_node = indi_proc_sat_node; // 347
                                                                             // STATINC(INDIVIDUALNODESWITCHCOUNT, calcAlgContext); — W3-DEFER[macro]
                                indi_processed_count += 1; // 349
                                                           // KONCLUCE_..._MODEL_STRING_INSTRUCTION(...) expands to nothing.
                                if self.individual_node_initializing(
                                    &mut indi_proc_sat_node,
                                    &mut calc_alg_context,
                                ) {
                                    let mut concept_saturation_process_linker = calc_alg_context
                                        .process_context_mut()
                                        .sat_node_take_concept_saturation_process_linker(
                                            indi_proc_sat_node,
                                        );
                                    while concept_saturation_process_linker.is_some() {
                                        // STATINC(RULEAPPLICATIONCOUNT, calcAlgContext); — W3-DEFER[macro]
                                        self.apply_tableau_saturation_rule(
                                            &mut indi_proc_sat_node,
                                            concept_saturation_process_linker,
                                            &mut calc_alg_context,
                                        );
                                        self.release_concept_saturation_process_linker(
                                            concept_saturation_process_linker,
                                            &mut calc_alg_context,
                                        );
                                        concept_saturation_process_linker = calc_alg_context
                                            .process_context_mut()
                                            .sat_node_take_concept_saturation_process_linker(
                                                indi_proc_sat_node,
                                            );
                                    }
                                }
                                calc_alg_context
                                    .process_context_mut()
                                    .indi_sat_process_node_linker_mut(indi_proc_sat_node_linker)
                                    .clear_processing_queued();
                                self.individual_node_conclusion(
                                    &mut indi_proc_sat_node,
                                    &mut calc_alg_context,
                                ); // 363
                            }

                            if calc_alg_context
                                .processing_data_box()
                                .has_individual_disjunct_common_concept_extract_process_linker()
                            {
                                let indi_disj_common_con_ext_process_linker = calc_alg_context
                                    .processing_data_box_mut()
                                    .take_individual_disjunct_common_concept_extract_process_linker(
                                    );
                                calc_alg_context
                                    .process_context_mut()
                                    .indi_sat_process_node_linker_mut(
                                        indi_disj_common_con_ext_process_linker,
                                    )
                                    .set_processing_queued(false);
                                let mut indi_proc_sat_node = calc_alg_context
                                    .process_context()
                                    .indi_sat_process_node_linker(
                                        indi_disj_common_con_ext_process_linker,
                                    )
                                    .get_processing_individual();
                                lastindi_proc_sat_node = indi_proc_sat_node; // 375
                                                                             // STATINC(INDIVIDUALNODESWITCHCOUNT, calcAlgContext); — W3-DEFER[macro]
                                indi_processed_count += 1; // 377
                                if self.individual_node_initializing(
                                    &mut indi_proc_sat_node,
                                    &mut calc_alg_context,
                                ) {
                                    self.update_extract_disjunct_common_concept(
                                        &mut indi_proc_sat_node,
                                        &mut calc_alg_context,
                                    ); // 379
                                }
                                self.individual_node_conclusion(
                                    &mut indi_proc_sat_node,
                                    &mut calc_alg_context,
                                ); // 381
                            }
                        }

                        self.process_next_successor_extensions(&mut calc_alg_context);
                        // 396
                    }

                    if self.conf_check_critical_concepts
                        && self.has_next_critical_concepts(&mut calc_alg_context)
                    {
                        while self.has_next_critical_concepts(&mut calc_alg_context) {
                            self.check_next_critical_concepts(&mut calc_alg_context);
                            // 414
                        }
                        self.check_critical_individuals(&mut calc_alg_context); // 416
                    }

                    if calc_alg_context
                        .processing_data_box()
                        .has_saturation_atmost_merging_process_linker()
                    {
                        self.try_atmost_concept_successor_merging(&mut calc_alg_context);
                        // 432
                    }
                }

                self.complete_saturated_individual_nodes(&mut calc_alg_context); // 438

                if self.conf_debugging_write_data && self.conf_debugging_write_data_saturation_tasks
                {
                    self.write_individual_saturation_statistics(&mut calc_alg_context);
                    // 443
                    // QString fileName(...); if (separatedSaturation) { ... }
                    // mEndSaturationDebugIndiModelString = writeGeneratedExtendedDebugIndiModelStringList(...);
                    // W6-DEFER[api]: debug-file writing (group O / DBG unit).
                }
                satisfiable = true; // 450

                //testRelevantConceptRoleRatio(calcAlgContext); (commented out)
            }

            // CBooleanTaskResult* satResult = satCalcTask->getSatisfiableCalculationTaskResult();
            // W6-DEFER[api]: the task result object (Task subsystem).
            if clashed {
                // if (!satResult->hasResult()) { satResult->installResult(false); }
                completed = true; // 474
            }
            if satisfiable {
                // STATINC(ROOTTASKSATISFIABLECOUNT, calcAlgContext); — W3-DEFER[macro]
                // mSatTaskSaturationIndiAnalyser.analyseSatisfiableTask(satCalcTask, mCalcAlgContext);
                // mSatTaskSaturationPreyAnalyser.analyseSatisfiableTask(satCalcTask, mCalcAlgContext);
                // W6-DEFER[api]: the by-value saturation analysers (not ported).
                self.try_associate_individual_nodes_with_backend_cache(
                    sat_calc_task,
                    &mut calc_alg_context,
                ); // 485
                   // satResult->installResult(true);
                completed = true; // 490
            }

            if completed {
                // if (mConfOccurrenceStatisticsCollection && satCalcTask->getOccurrenceStatisticsCollectingAdapter()
                //     || satCalcTask->getSaturationIndividualsAnalysationObserver()) {
                //     mSatTaskOccStatCollector->analyseSatisfiableTask(satCalcTask, calcAlgContext);
                // }
                // W6-DEFER[api]: occurrence-statistics collector (not ported).
            }

            if error {
                // satCalcTask->getTaskStatus()->setError(error, errorCode);
                // processorCommunicator->communicateTaskError(satCalcTask);
                return false; // 502
            }

            if completed {
                // processorCommunicator->communicateTaskComplete(satCalcTask);
                return false; // 507
            }
            return true; // 509
        }

        false // 513
    }

    /// Ctx-threaded driver: the LOOP BODY of `handleTask` (cpp 326–450) run
    /// against a caller-owned context.
    ///
    /// KONCLUDE-PORT-NOTE[driver]: `handle_task` above preserves Konclude's
    /// scheduler shape, but its task-creation preamble is W6-DEFER'd
    /// (`sat_calc_task == Id::NONE`), so its loop body is unreachable. This is the
    /// SAME loop body, faithful statement-for-statement to cpp 326–450, operating
    /// on the context the caller (the bridge's saturation pre-pass, or a future
    /// Task layer) already owns — the exact seam convention the completion layer
    /// uses (`run_completion_on` vs Konclude's satisfiable task handler). Returns
    /// `true` (the C++ `satisfiable = true` tail; a clash never terminates the
    /// saturation loop — clashes are recorded as node status flags, not raised).
    pub fn run_saturation_on(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // KONCLUDE-PORT-NOTE[budget]: port-side safety valve, NOT in the C++ (its
        // scheduler can interrupt tasks; this driver owns the whole loop). On
        // overrun the driver returns `false` BEFORE
        // `complete_saturated_individual_nodes` (see the bail at the bottom): a
        // tripped valve can leave CRITICAL concepts queued but never tested, so no
        // per-node flag is trustworthy — the caller must discard the whole pass.
        // Not on a state whose work tables were freed after an earlier run: its
        // records refer to entries that are gone.
        if calc_alg_context.process_context().saturation_worktables_released() {
            return false;
        }
        let budget = std::time::Duration::from_secs(super::saturation_budget_seconds(calc_alg_context.ontology_arenas().concept_count()));
        if self.w6_mode != 0 && calc_alg_context.process_context().sat_lane.mode == 0 {
            if let Some(family) = super::super::process::context::ProcessContext::sat_lane_family(
                calc_alg_context.ontology_arenas(),
            ) {
                calc_alg_context
                    .process_context_mut()
                    .sat_lane_init(&family, self.w6_effective_mode());
                self.w6_init_steps(&family, calc_alg_context);
            }
        }
        let node_limit = super::s03::OR_CHOICE_NODE_LIMIT.with(|limit| limit.get());
        self.track_critical_concepts = self.or_lookahead
            || super::s03::OR_CHOICE.with(|choice| choice.get()).is_some()
            || !super::s03::OR_CHOICE_REFUTE.with(|pairs| pairs.borrow().is_empty());
        let t0 = std::time::Instant::now();
        macro_rules! in_budget {
            () => {
                t0.elapsed() < budget && calc_alg_context.process_context().sat_node_count() <= node_limit
            };
        }
        let progress = std::env::var_os("KM_BRIDGE_PROGRESS").is_some();
        let census_interval = std::env::var("KM_SAT_STORAGE_CENSUS_INTERVAL")
            .ok()
            .and_then(|value| value.parse::<u64>().ok())
            .unwrap_or(0);
        let mut census_applications = 0u64;
        let mut next_census = census_interval;
        let rss_limit_kib = super::saturation_rss_limit_kib();
        let mut rss_check_applications = 0u64;
        let mut rss_check_extensions = 0u64;
        let mut rss_check_critical = 0u64;
        let check_rss_exceeded = |stage: &str, this: &Self, ctx: &CalculationAlgorithmContextBase| {
            let Some(limit) = rss_limit_kib else {
                return false;
            };
            let Some(rss) = crate::mem::current_rss_kib() else {
                return false;
            };
            if rss >= limit {
                if progress {
                    eprintln!(
                        "BRIDGE-SATURATION-RSS-LIMIT: stage={} rss-kib={} limit-kib={}",
                        stage, rss, limit,
                    );
                }
                let _ = (this, ctx);
                super::note_rss_limit_hit(limit);
                return true;
            }
            false
        };
        let rule_watch = std::env::var_os("KM_SAT_RULE_WATCH").map(|_| {
            let watch = std::sync::Arc::new(SaturationRuleWatch {
                done: std::sync::atomic::AtomicBool::new(false),
                node: std::sync::atomic::AtomicI64::new(INVALID),
                concept: std::sync::atomic::AtomicI64::new(INVALID),
                operator: std::sync::atomic::AtomicI64::new(INVALID),
                negated: std::sync::atomic::AtomicBool::new(false),
                applications: std::sync::atomic::AtomicU64::new(0),
                phase: std::sync::atomic::AtomicU64::new(0),
            });
            let observer = std::sync::Arc::clone(&watch);
            std::thread::spawn(move || {
                let started = std::time::Instant::now();
                while !observer
                    .done
                    .load(std::sync::atomic::Ordering::Relaxed)
                {
                    std::thread::sleep(std::time::Duration::from_secs(5));
                    if observer
                        .done
                        .load(std::sync::atomic::Ordering::Relaxed)
                    {
                        break;
                    }
                    eprintln!(
                        "BRIDGE-SAT-RULE-WATCH elapsed={:.1}s phase={} applications={} node={} concept={} op={} negated={}",
                        started.elapsed().as_secs_f64(),
                        observer.phase.load(std::sync::atomic::Ordering::Relaxed),
                        observer
                            .applications
                            .load(std::sync::atomic::Ordering::Relaxed),
                        observer.node.load(std::sync::atomic::Ordering::Relaxed),
                        observer
                            .concept
                            .load(std::sync::atomic::Ordering::Relaxed),
                        observer
                            .operator
                            .load(std::sync::atomic::Ordering::Relaxed),
                        observer.negated.load(std::sync::atomic::Ordering::Relaxed),
                    );
                }
            });
            SaturationRuleWatchGuard(watch)
        });
        // Numeric phases keep the diagnostic observer allocation-free per step:
        // 1 initialization, 2 rule, 3 conclusion, 4 disjunct extraction,
        // 5 successor extension, 6 critical concept, 7 critical individuals,
        // 8 at-most merge, 9 orphaned queue recovery.
        let watch_phase = |phase| {
            if let Some(watch) = &rule_watch {
                watch.0.phase.store(phase, std::sync::atomic::Ordering::Relaxed);
            }
        };
        let report_timeout = |stage: &str, this: &Self, ctx: &CalculationAlgorithmContextBase| {
            if progress {
                super::super::bridge::automaton_label_census(ctx);
                let pc = ctx.process_context();
                let (main_label_entries, additional_label_entries) =
                    pc.reapply_con_sat_label_entry_counts();
                eprintln!(
                    "BRIDGE-SATURATION-TIMEOUT: stage={} nodes={} rules={} and={} or={} some={} all={} atleast={} atmost={} substituted={} copied={} all-ext-init={} added={{all:{},some:{},impl:{},trigger:{},sub:{},else:{}}}",
                    stage,
                    ctx.process_context().sat_node_count(),
                    this.applied_total_rule_count,
                    this.applied_and_rule_count,
                    this.applied_or_rule_count,
                    this.applied_some_rule_count,
                    this.applied_all_rule_count,
                    this.applied_atleast_rule_count,
                    this.applied_atmost_rule_count,
                    this.substituited_indi_node_count,
                    this.copied_indi_node_count,
                    this.all_succ_ext_initialized_count,
                    this.added_all_concepts,
                    this.added_some_concepts,
                    this.added_impl_concepts,
                    this.added_trigg_concepts,
                    this.added_sub_concepts,
                    this.added_else_concepts,
                );
                this.w4_report(stage, ctx);
                this.w6_report(stage, ctx);
                if this.diagnostic_counters_enabled {
                    eprintln!(
                        "BRIDGE-SATURATION-COUNTERS: concept-adds={} concept-new={} all-rule={} all-back-prop={} successor-create={} direct-status={} indirect-status={} successor-nominal={} max-cardinality={} max-label={}",
                        this.diagnostic_concept_add_attempt_count,
                        this.diagnostic_concept_add_new_count,
                        this.diagnostic_all_rule_count,
                        this.diagnostic_all_back_prop_count,
                        this.diagnostic_successor_create_count,
                        this.direct_updated_status_indi_node_count,
                        this.indirect_updated_status_indi_node_count,
                        this.successor_connected_nominal_updated_count,
                        this.maximum_cardinality_candidates_updated_count,
                        this.diagnostic_max_label_count,
                    );
                    eprintln!(
                        "BRIDGE-SATURATION-ARENAS: sat-nodes={} concept-descriptors={} concept-process-linkers={} label-sets={} label-main-entries={} label-additional-logical-entries={} backward-links={} backward-reapply={} backward-hashes={} implication-reapply={}",
                        pc.sat_node_count(),
                        pc.con_sat_desc_count(),
                        pc.con_sat_proc_linker_count(),
                        pc.reapply_con_sat_label_set_count(),
                        main_label_entries,
                        additional_label_entries,
                        pc.backward_sat_prop_link_count(),
                        pc.backward_sat_prop_reapply_desc_count(),
                        pc.role_backward_sat_prop_hash_count(),
                        pc.imp_reapply_con_sat_desc_count(),
                    );
                    let mut largest_labels = Vec::new();
                    for raw in 0..pc.sat_node_count() {
                        let node_id = SatNodeId::new(raw as Cint64);
                        let node = pc.sat_node(node_id);
                        let label_id = node.reapply_con_sat_label_set;
                        if label_id.is_none() {
                            continue;
                        }
                        let label = pc.reapply_con_sat_label_set(label_id);
                        largest_labels.push((
                            label.get_concept_count(),
                            node_id,
                            node.get_individual_id(),
                            label.concept_des_dep_hash.len(),
                            if label.has_additional_concept_des_dep_hash {
                                label.additional_concept_des_dep_hash.len()
                            } else {
                                0
                            },
                            node.copy_indi_node,
                            node.get_saturation_concept_reference_linking(),
                        ));
                    }
                    largest_labels.sort_unstable_by(|a, b| b.0.cmp(&a.0));
                    for (rank, entry) in largest_labels.iter().take(12).enumerate() {
                        let (count, node, individual, main, additional, copy, reference) = *entry;
                        let (root_concept, root_tag, root_op) = if reference.is_some() {
                            let concept = pc
                                .extended_con_ref_linking_data(reference)
                                .get_saturation_concept();
                            let root = ctx.ontology_arenas().concept(concept);
                            (
                                concept.raw,
                                root.get_concept_tag(),
                                root.get_operator_code(),
                            )
                        } else {
                            (INVALID, INVALID, INVALID)
                        };
                        eprintln!(
                            "BRIDGE-SATURATION-LARGEST-LABEL: rank={} node={} individual={} concepts={} main={} additional={} copy-node={} root-concept={} root-tag={} root-op={}",
                            rank + 1,
                            node.raw,
                            individual,
                            count,
                            main,
                            additional,
                            copy.raw,
                            root_concept,
                            root_tag,
                            root_op,
                        );
                    }
                    // KM_SAT_CONCEPT_CENSUS=N (diagnostic, read-only): how many labels
                    // contain each concept; totals per operator and the N most
                    // frequent concepts with role, operands and tags.
                    if let Some(top_n) = std::env::var("KM_SAT_CONCEPT_CENSUS")
                        .ok()
                        .and_then(|value| value.parse::<usize>().ok())
                    {
                        let arenas = ctx.ontology_arenas();
                        let mut per_concept: crate::fxhash::FxHashMap<(Cint64, bool), u64> =
                            crate::fxhash::FxHashMap::default();
                        let mut per_op: std::collections::BTreeMap<(Cint64, bool), (u64, u64)> =
                            std::collections::BTreeMap::new();
                        let mut per_range_role: std::collections::BTreeMap<Cint64, (u64, u64)> =
                            std::collections::BTreeMap::new();
                        let mut walked_total = 0u64;
                        let mut labels = 0u64;
                        for raw in 0..pc.sat_node_count() {
                            let node_id = SatNodeId::new(raw as Cint64);
                            let node = pc.sat_node(node_id);
                            let label_id = node.reapply_con_sat_label_set;
                            if label_id.is_none() {
                                continue;
                            }
                            labels += 1;
                            let reference = node.get_saturation_concept_reference_linking();
                            let range_role_tag = if reference.is_some() {
                                let range_role = pc
                                    .extended_con_ref_linking_data(reference)
                                    .get_saturation_role_ranges();
                                if range_role.is_some() {
                                    arenas.role(range_role).get_role_tag()
                                } else {
                                    -1
                                }
                            } else {
                                -2
                            };
                            let mut descriptor = pc
                                .reapply_con_sat_label_set(label_id)
                                .get_concept_saturation_description_linker();
                            let mut walked = 0u64;
                            while descriptor.is_some() && walked <= pc.con_sat_desc_count() as u64 {
                                let data = pc.con_sat_desc(descriptor);
                                *per_concept
                                    .entry((data.get_concept().raw as Cint64, data.get_negation()))
                                    .or_insert(0) += 1;
                                descriptor = data.get_next_concept_desciptor();
                                walked += 1;
                            }
                            walked_total += walked;
                            let slot = per_range_role.entry(range_role_tag).or_insert((0, 0));
                            slot.0 += 1;
                            slot.1 += walked;
                        }
                        for (&(concept_raw, negated), &count) in &per_concept {
                            let concept = arenas.concept(ConceptId::new(concept_raw));
                            let slot = per_op
                                .entry((concept.get_operator_code(), negated))
                                .or_insert((0, 0));
                            slot.0 += 1;
                            slot.1 += count;
                        }
                        eprintln!(
                            "BRIDGE-SATURATION-CENSUS: labels={} entries={} distinct-concepts={}",
                            labels,
                            walked_total,
                            per_concept.len(),
                        );
                        for (&(op, negated), &(distinct, entries)) in &per_op {
                            eprintln!(
                                "BRIDGE-SATURATION-CENSUS-OP: op={} negated={} distinct={} entries={}",
                                op, negated, distinct, entries,
                            );
                        }
                        for (&role_tag, &(nodes, entries)) in &per_range_role {
                            eprintln!(
                                "BRIDGE-SATURATION-CENSUS-NODEKIND: range-role-tag={} nodes={} entries={}",
                                role_tag, nodes, entries,
                            );
                        }
                        let mut ranked: Vec<((Cint64, bool), u64)> =
                            per_concept.iter().map(|(&key, &count)| (key, count)).collect();
                        ranked.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
                        for &((concept_raw, negated), count) in ranked.iter().take(top_n) {
                            let concept = arenas.concept(ConceptId::new(concept_raw));
                            let role = concept.get_role();
                            let role_tag = if role.is_some() {
                                arenas.role(role).get_role_tag()
                            } else {
                                -1
                            };
                            let operands: Vec<(Cint64, Cint64, bool)> = concept
                                .get_operand_list()
                                .iter()
                                .take(4)
                                .map(|operand| {
                                    let target = arenas.concept(operand.target);
                                    (target.get_concept_tag(), target.get_operator_code(), operand.negated)
                                })
                                .collect();
                            eprintln!(
                                "BRIDGE-SATURATION-CENSUS-CONCEPT: labels={} concept={} tag={} op={} negated={} role-tag={} parameter={} operands={} first={:?}",
                                count,
                                concept_raw,
                                concept.get_concept_tag(),
                                concept.get_operator_code(),
                                negated,
                                role_tag,
                                concept.get_parameter(),
                                concept.get_operand_count(),
                                operands,
                            );
                        }
                    }
                    if let Some(target_tag) = std::env::var("KM_SAT_COUNTER_LABEL_TAG")
                        .ok()
                        .and_then(|value| value.parse::<Cint64>().ok())
                    {
                        for raw in 0..pc.sat_node_count() {
                            let node_id = SatNodeId::new(raw as Cint64);
                            let node = pc.sat_node(node_id);
                            let reference = node.get_saturation_concept_reference_linking();
                            if reference.is_none() {
                                continue;
                            }
                            let root_concept = pc
                                .extended_con_ref_linking_data(reference)
                                .get_saturation_concept();
                            if ctx
                                .ontology_arenas()
                                .concept(root_concept)
                                .get_concept_tag()
                                != target_tag
                            {
                                continue;
                            }
                            let root = ctx.ontology_arenas().concept(root_concept);
                            let mut root_operand_ops = std::collections::BTreeMap::new();
                            for operand in root.get_operand_list() {
                                let op = ctx
                                    .ontology_arenas()
                                    .concept(operand.target)
                                    .get_operator_code();
                                *root_operand_ops
                                    .entry((op, operand.negated))
                                    .or_insert(0usize) += 1;
                            }
                            let label_id = node.reapply_con_sat_label_set;
                            let mut label_ops = std::collections::BTreeMap::new();
                            let mut sample = Vec::new();
                            let mut descriptor = if label_id.is_some() {
                                pc.reapply_con_sat_label_set(label_id)
                                    .get_concept_saturation_description_linker()
                            } else {
                                super::satellites::ConceptSaturationDescriptorId::NONE
                            };
                            let mut walked = 0usize;
                            while descriptor.is_some() && walked <= pc.con_sat_desc_count() {
                                let data = pc.con_sat_desc(descriptor);
                                let concept = ctx.ontology_arenas().concept(data.get_concept());
                                *label_ops
                                    .entry((concept.get_operator_code(), data.get_negation()))
                                    .or_insert(0usize) += 1;
                                if sample.len() < 32 {
                                    sample.push((
                                        concept.get_concept_tag(),
                                        concept.get_operator_code(),
                                        data.get_negation(),
                                    ));
                                }
                                descriptor = data.get_next_concept_desciptor();
                                walked += 1;
                            }
                            eprintln!(
                                "BRIDGE-SATURATION-TARGET-LABEL: node={} individual={} root-tag={} root-operands={} root-operand-ops={:?} label-concepts={} label-ops={:?} head-sample={:?}",
                                node_id.raw,
                                node.get_individual_id(),
                                target_tag,
                                root.get_operand_count(),
                                root_operand_ops,
                                walked,
                                label_ops,
                                sample,
                            );
                        }
                    }
                }
            }
        };

        self.continue_nominal_delayed_individual_node_processing(calc_alg_context); // 326

        self.prepare_refutation_nodes(calc_alg_context);
        let mut pred_merge_backlink_repairs: usize = 0;
        let mut pred_merge_backlink_rechecked: crate::fxhash::FxHashSet<(
            SatNodeId,
            SatNodeId,
            super::super::model::RoleId,
            Cint64,
        )> = crate::fxhash::FxHashSet::default();
        'fixpoint: loop {
            while in_budget!()
                && self.has_remaining_merging_critical_extension_processing_nodes(calc_alg_context)
            {
                while in_budget!()
                    && self.has_remaining_extension_processing_nodes(calc_alg_context)
                {
                    while in_budget!()
                        && self.has_remaining_processing_nodes(calc_alg_context)
                    {
                        while in_budget!()
                            && calc_alg_context
                                .processing_data_box()
                                .has_individual_saturation_process_node_linker()
                        {
                            let indi_proc_sat_node_linker = calc_alg_context
                                .processing_data_box_mut()
                                .take_individual_saturation_process_node_linker();
                            let mut indi_proc_sat_node = calc_alg_context
                                .process_context()
                                .indi_sat_process_node_linker(indi_proc_sat_node_linker)
                                .get_processing_individual();
                            // (separated-saturation + first-processed-node-id tracking,
                            // cpp 338–349: debug/statistics bookkeeping only.)
                            watch_phase(1);
                            if self.individual_node_initializing(
                                &mut indi_proc_sat_node,
                                calc_alg_context,
                            ) {
                                let mut concept_saturation_process_linker = calc_alg_context
                                    .process_context_mut()
                                    .sat_node_take_concept_saturation_process_linker(
                                        indi_proc_sat_node,
                                    );
                                while concept_saturation_process_linker.is_some() {
                                    // Konclude's task scheduler can interrupt between
                                    // rule applications.  This synchronous driver
                                    // must make the same check inside a large node's
                                    // concept queue; checking only between nodes lets
                                    // one item overrun the whole saturation budget.
                                    rss_check_applications += 1;
                                    if (rss_check_applications & 65_535) == 0 {
                                        self.w6_between_rules(calc_alg_context);
                                    }
                                    if (rss_check_applications & 255) == 0
                                        && !in_budget!()
                                    {
                                        report_timeout("concept-queue", self, calc_alg_context);
                                        return false;
                                    }
                                    if (rss_check_applications & 8_191) == 0
                                        && check_rss_exceeded("concept-queue", self, calc_alg_context)
                                    {
                                        report_timeout("rss-limit", self, calc_alg_context);
                                        return false;
                                    }
                                    if let Some(watch) = &rule_watch {
                                        let con_des = calc_alg_context
                                            .process_context()
                                            .con_sat_proc_linker(concept_saturation_process_linker)
                                            .get_concept_saturation_descriptor();
                                        let descriptor = calc_alg_context
                                            .process_context()
                                            .con_sat_desc(con_des);
                                        let concept = descriptor.get_concept();
                                        watch.0.node.store(
                                            indi_proc_sat_node.raw,
                                            std::sync::atomic::Ordering::Relaxed,
                                        );
                                        watch.0.concept.store(
                                            concept.raw,
                                            std::sync::atomic::Ordering::Relaxed,
                                        );
                                        watch.0.operator.store(
                                            calc_alg_context
                                                .ontology_arenas()
                                                .concept(concept)
                                                .get_operator_code(),
                                            std::sync::atomic::Ordering::Relaxed,
                                        );
                                        watch.0.negated.store(
                                            descriptor.get_negation(),
                                            std::sync::atomic::Ordering::Relaxed,
                                        );
                                        watch
                                            .0
                                            .applications
                                            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                    }
                                    if census_interval > 0 {
                                        census_applications += 1;
                                        if census_applications >= next_census {
                                            let pc = calc_alg_context.process_context();
                                            let (
                                                main_entries,
                                                main_capacity,
                                                layer_references,
                                                unique_vectors,
                                                vector_slots,
                                                unique_chunks,
                                                chunk_entries,
                                                chunk_capacity,
                                            ) = pc.reapply_con_sat_label_physical_storage_counts();
                                            eprintln!(
                                            "BRIDGE-SATURATION-STORAGE: applications={} nodes={} labels={} concept-descriptors={} process-linkers={} backward-links={} backward-reapply={} backward-hashes={} implication-reapply={} main-entries={} main-capacity={} layer-references={} unique-vectors={} vector-slots={} unique-chunks={} chunk-entries={} chunk-capacity={}",
                                            census_applications,
                                            pc.sat_node_count(),
                                            pc.reapply_con_sat_label_set_count(),
                                            pc.con_sat_desc_count(),
                                            pc.con_sat_proc_linker_count(),
                                            pc.backward_sat_prop_link_count(),
                                            pc.backward_sat_prop_reapply_desc_count(),
                                            pc.role_backward_sat_prop_hash_count(),
                                            pc.imp_reapply_con_sat_desc_count(),
                                            main_entries,
                                            main_capacity,
                                            layer_references,
                                            unique_vectors,
                                            vector_slots,
                                            unique_chunks,
                                            chunk_entries,
                                            chunk_capacity,
                                        );
                                            if std::env::var_os("KM_SAT_ARENA_CENSUS").is_some() {
                                                if std::env::var_os(
                                                    "KM_SAT_STATE_FINGERPRINT_CENSUS",
                                                )
                                                .is_some()
                                                {
                                                    let (xor, sum, entries) =
                                                        pc.saturation_label_state_fingerprint();
                                                    eprintln!(
                                                    "BRIDGE-SATURATION-STATE-FINGERPRINT: applications={} xor={:016x} sum={:016x} entries={}",
                                                    census_applications, xor, sum, entries,
                                                );
                                                }
                                                for (name, len, capacity, item_size, bytes) in pc
                                                    .saturation_arena_storage_rows()
                                                    .into_iter()
                                                    .take(12)
                                                {
                                                    eprintln!(
                                                    "BRIDGE-SATURATION-ARENA: applications={} name={} len={} capacity={} item-size={} reserved-bytes={}",
                                                    census_applications,
                                                    name,
                                                    len,
                                                    capacity,
                                                    item_size,
                                                    bytes,
                                                );
                                                }
                                                for (name, len, capacity, entry_size, bytes) in pc
                                                    .saturation_nested_storage_rows()
                                                    .into_iter()
                                                    .take(12)
                                                {
                                                    eprintln!(
                                                    "BRIDGE-SATURATION-NESTED: applications={} name={} len={} capacity={} entry-size={} estimated-bytes={}",
                                                    census_applications,
                                                    name,
                                                    len,
                                                    capacity,
                                                    entry_size,
                                                    bytes,
                                                );
                                                }
                                                if std::env::var_os("KM_SAT_MAP_DEDUP_CENSUS")
                                                    .is_some()
                                                {
                                                    let (interner_signatures, canonical_maps) = pc
                                                    .saturation_successor_concept_map_interner_counts();
                                                    eprintln!(
                                                    "BRIDGE-SATURATION-MAP-INTERN: applications={} signatures={} canonical-maps={}",
                                                    census_applications,
                                                    interner_signatures,
                                                    canonical_maps,
                                                );
                                                    let (
                                                    sampled_maps,
                                                    unique_maps,
                                                    sampled_entries,
                                                    unique_entries,
                                                ) = pc
                                                    .saturation_successor_concept_map_dedup_sample(
                                                        1_000_000,
                                                    );
                                                    eprintln!(
                                                    "BRIDGE-SATURATION-MAP-DEDUP: applications={} sampled-maps={} unique-maps={} sampled-entries={} unique-entries={}",
                                                    census_applications,
                                                    sampled_maps,
                                                    unique_maps,
                                                    sampled_entries,
                                                    unique_entries,
                                                );
                                                }
                                            }
                                            next_census =
                                                next_census.saturating_add(census_interval);
                                        }
                                    }
                                    watch_phase(2);
                                    self.apply_tableau_saturation_rule(
                                        &mut indi_proc_sat_node,
                                        concept_saturation_process_linker,
                                        calc_alg_context,
                                    );
                                    self.release_concept_saturation_process_linker(
                                        concept_saturation_process_linker,
                                        calc_alg_context,
                                    );
                                    concept_saturation_process_linker = calc_alg_context
                                        .process_context_mut()
                                        .sat_node_take_concept_saturation_process_linker(
                                            indi_proc_sat_node,
                                        );
                                }
                            }
                            calc_alg_context
                                .process_context_mut()
                                .indi_sat_process_node_linker_mut(indi_proc_sat_node_linker)
                                .clear_processing_queued();
                            watch_phase(3);
                            self.individual_node_conclusion(
                                &mut indi_proc_sat_node,
                                calc_alg_context,
                            );
                            // 363
                        }

                        if calc_alg_context
                            .processing_data_box()
                            .has_individual_disjunct_common_concept_extract_process_linker()
                        {
                            let indi_disj_common_con_ext_process_linker = calc_alg_context
                                .processing_data_box_mut()
                                .take_individual_disjunct_common_concept_extract_process_linker();
                            calc_alg_context
                                .process_context_mut()
                                .indi_sat_process_node_linker_mut(
                                    indi_disj_common_con_ext_process_linker,
                                )
                                .set_processing_queued(false);
                            let mut indi_proc_sat_node = calc_alg_context
                                .process_context()
                                .indi_sat_process_node_linker(
                                    indi_disj_common_con_ext_process_linker,
                                )
                                .get_processing_individual();
                            watch_phase(1);
                            if self.individual_node_initializing(
                                &mut indi_proc_sat_node,
                                calc_alg_context,
                            ) {
                                watch_phase(4);
                                self.update_extract_disjunct_common_concept(
                                    &mut indi_proc_sat_node,
                                    calc_alg_context,
                                ); // 379
                            }
                            watch_phase(3);
                            self.individual_node_conclusion(
                                &mut indi_proc_sat_node,
                                calc_alg_context,
                            );
                            // 381
                        }
                    }

                    watch_phase(5);
                    if self.w4_census && self.w4_census_interval > 0 {
                        let now = std::time::Instant::now();
                        let due = match self.w4_last_census {
                            Some(last) => {
                                now.duration_since(last).as_secs() >= self.w4_census_interval
                            }
                            None => true,
                        };
                        if due {
                            self.w4_report("interval", calc_alg_context);
                            self.w4_last_census = Some(std::time::Instant::now());
                        }
                    }
                    let w4_ext_started = self.w4_census.then(std::time::Instant::now);
                    rss_check_extensions += 1;
                    if (rss_check_extensions & 255) == 0
                        && check_rss_exceeded("successor-extension", self, calc_alg_context)
                    {
                        report_timeout("rss-limit", self, calc_alg_context);
                        return false;
                    }
                    // Copy-dependent notifications can circulate forever while
                    // neither extension processor reports an update. Bound this
                    // unproductive inner loop independently of the whole-pass
                    // deadline. The allowance scales with the graph so a large
                    // ordinary drain is not treated like a small repeated cycle.
                    let no_update_limit = calc_alg_context.process_context()
                        .sat_node_count().saturating_mul(64).max(4096);
                    if self.process_next_successor_extensions_with_limits_and_rss(
                        calc_alg_context,
                        Some(t0 + budget),
                        Some(no_update_limit),
                        rss_limit_kib,
                    ).is_none() {
                        if check_rss_exceeded("successor-extension-inner", self, calc_alg_context) {
                            report_timeout("rss-limit", self, calc_alg_context);
                        } else {
                            report_timeout("successor-no-update-budget", self, calc_alg_context);
                        }
                        return false;
                    } // 396
                    if let Some(started) = w4_ext_started {
                        self.w4_ns_ext_step += started.elapsed().as_nanos() as u64;
                    }
                }

                if self.conf_check_critical_concepts
                    && self.has_next_critical_concepts(calc_alg_context)
                {
                    // KONCLUDE-PORT-NOTE[budget]: same port-side valve as the outer loops —
                    // an overrun here leaves the remaining critical nodes unchecked and
                    // therefore un-completed (UNKNOWN to every consumer), a sound defer.
                    while in_budget!() && self.has_next_critical_concepts(calc_alg_context)
                    {
                        rss_check_critical += 1;
                        if (rss_check_critical & 4_095) == 0
                            && check_rss_exceeded("critical-concepts", self, calc_alg_context)
                        {
                            report_timeout("rss-limit", self, calc_alg_context);
                            return false;
                        }
                        watch_phase(6);
                        self.check_next_critical_concepts(calc_alg_context); // 414
                    }
                    watch_phase(7);
                    self.check_critical_individuals(calc_alg_context); // 416
                }

                if calc_alg_context
                    .processing_data_box()
                    .has_saturation_atmost_merging_process_linker()
                {
                    watch_phase(8);
                    self.try_atmost_concept_successor_merging(calc_alg_context);
                    // 432
                }
            }

            // The intrusive node queues suppress insertion of their current
            // node. A callback can append node-local work after the global
            // queue has already decided that current is finished, leaving a
            // queued bit or local linker with no global owner. Before declaring
            // a fixpoint, rebuild those ownership links from the authoritative
            // node-local worklists. This adds no rule application and changes
            // no label; it only makes already-created work reachable again.
            watch_phase(9);
            if self.conf_requeue_orphaned_saturation_work
                && in_budget!()
                && self.requeue_orphaned_saturation_work(calc_alg_context)
            {
                continue 'fixpoint;
            }
            // KM extension: decide the disjunctions whose probe nodes are now
            // saturated; a decision adds a concept or a flag and reopens the
            // fixpoint.
            if in_budget!() && self.resolve_or_lookahead(calc_alg_context) {
                self.mark_reopen_for_critical_recheck(calc_alg_context);
                continue 'fixpoint;
            }
            if self.flag_open_or_lookahead_probes(calc_alg_context) {
                self.mark_reopen_for_critical_recheck(calc_alg_context);
                continue 'fixpoint;
            }
            if in_budget!()
                && pred_merge_backlink_repairs < 16
                && !self.predecessor_merged_extension_records.is_empty()
                && self.repair_missing_predecessor_merge_backward_links(
                    &mut pred_merge_backlink_rechecked,
                    calc_alg_context,
                )
            {
                pred_merge_backlink_repairs += 1;
                self.mark_reopen_for_critical_recheck(calc_alg_context);
                continue 'fixpoint;
            }
            if self.critical_recheck_needed && in_budget!() {
                self.critical_recheck_needed = false;
                self.recheck_critical_concepts_after_reopen(calc_alg_context);
                if self.critical_recheck_needed
                    || self.has_remaining_merging_critical_extension_processing_nodes(calc_alg_context)
                    || !self.or_lookahead_pending.is_empty()
                {
                    continue 'fixpoint;
                }
            }
            self.report_refutation_nodes(calc_alg_context);
            break;
        }

        // KONCLUDE-PORT-NOTE[budget]: if the valve tripped, work remains queued —
        // including possibly UNCHECKED critical concepts. Completing nodes now would
        // let a node with a pending (never-tested) critical ∀/⊔/≤ read as
        // SAT-certain in the outcome extraction. Skip completion and report the
        // abort; the caller must discard the whole saturation pass.
        if self.has_remaining_merging_critical_extension_processing_nodes(calc_alg_context) {
            report_timeout("outer-queue", self, calc_alg_context);
            return false; // budget overrun — results unusable
        }
        if !self.or_lookahead_pending.is_empty() {
            // An undecided look-ahead disjunction has no INSUFFICIENT flag
            // yet: the pass is unfinished.
            report_timeout("or-lookahead", self, calc_alg_context);
            return false;
        }
        if self.critical_recheck_needed {
            // Budget expired before the post-reopen critical check verified
            // every node on the final graph: fail closed.
            report_timeout("critical-recheck", self, calc_alg_context);
            return false;
        }

        self.w4_report("fixpoint", calc_alg_context);
        self.w6_report("fixpoint", calc_alg_context);
        self.complete_saturated_individual_nodes(calc_alg_context); // 438
        // Diagnostic only (`KM_SAT_COUNTERS` with `KM_BRIDGE_PROGRESS`): the
        // same counter lines as an aborted pass, labelled `stage=completed`,
        // for comparison with Konclude's `KSATDBG precompute` line.
        if self.diagnostic_counters_enabled {
            report_timeout("completed", self, calc_alg_context);
        }
        true // 450 (satisfiable)
    }

    fn requeue_orphaned_saturation_work(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let node_count = calc_alg_context.process_context().sat_node_count();
        let mut concept_nodes = Vec::new();
        let mut successor_nodes = Vec::new();
        for index in 0..node_count {
            let node = SatNodeId::new(index as Cint64);
            if calc_alg_context
                .process_context()
                .sat_node(node)
                .get_concept_saturation_process_linker()
                .is_some()
            {
                concept_nodes.push(node);
            }
            if Self::successor_extension_has_pending_work(node, calc_alg_context) {
                successor_nodes.push(node);
            }
        }

        for mut node in concept_nodes.iter().copied() {
            calc_alg_context
                .process_context_mut()
                .sat_node_set_individual_saturation_process_node_linker_queued(node, false);
            self.add_individual_to_processing_queue(&mut node, calc_alg_context);
        }
        for mut node in successor_nodes.iter().copied() {
            let succ_extension_data = calc_alg_context
                .process_context_mut()
                .sat_node_ext_successor_extension_data(node, false);
            if succ_extension_data.is_some() {
                calc_alg_context
                    .process_context_mut()
                    .sat_indi_node_succ_ext_data_mut(succ_extension_data)
                    .set_extension_processing_queued(false);
            }
            self.add_successor_extension_to_processing_queue(&mut node, calc_alg_context);
        }

        if (!concept_nodes.is_empty() || !successor_nodes.is_empty())
            && std::env::var_os("KM_BRIDGE_PROGRESS").is_some()
        {
            eprintln!(
                "BRIDGE-SATURATION-ORPHAN-RECOVERY: concept-nodes={} successor-nodes={}",
                concept_nodes.len(),
                successor_nodes.len(),
            );
        }
        !concept_nodes.is_empty() || !successor_nodes.is_empty()
    }

    /// w6: housekeeping between two rule applications. Releases unreferenced
    /// automaton sets once they outnumber the referenced ones, and prints
    /// the fingerprint checkpoints (`KM_SAT_W6_FP`).
    pub(super) fn w6_between_rules(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if self.w6_fp_interval > 0 && self.w6_rules >= self.w6_fp_next {
            while self.w6_fp_next <= self.w6_rules {
                self.w6_fp_next += self.w6_fp_interval;
            }
            self.w6_report("checkpoint", calc_alg_context);
        }
        let lane = &calc_alg_context.process_context().sat_lane;
        if lane.mode != 0
            && lane.sets.live_nodes() > 2 * lane.live_after_collection + (1 << 22)
        {
            calc_alg_context
                .process_context_mut()
                .sat_lane_collect_garbage();
        }
    }

    /// Diagnostic only (`KM_SAT_W6_FP`).
    pub(super) fn w6_report(&self, stage: &str, calc_alg_context: &CalculationAlgorithmContextBase) {
        if self.w6_fp_interval == 0 {
            return;
        }
        let pc = calc_alg_context.process_context();
        if stage != "checkpoint" {
            eprintln!(
                "BRIDGE-SATURATION-W6-BACKPROP: stage={} {}",
                stage,
                pc.w6_backprop_census()
            );
        }
        eprintln!(
            "BRIDGE-SATURATION-W6: stage={} rules={} {} {} descriptors={} reapply-descriptors={} rss-kib={}",
            stage,
            self.w6_rules,
            pc.w6_label_fingerprint(calc_alg_context.ontology_arenas()),
            pc.w6_lane_report(),
            pc.con_sat_desc_count(),
            pc.backward_sat_prop_reapply_desc_count(),
            crate::mem::current_rss_kib().unwrap_or(0),
        );
    }

    /// Diagnostic only (`KM_SAT_W4_CENSUS`).
    pub(super) fn w4_report(&self, stage: &str, calc_alg_context: &CalculationAlgorithmContextBase) {
        if !self.w4_census {
            return;
        }
        let census = calc_alg_context.process_context().w4_saturation_census(
            calc_alg_context.ontology_arenas(),
            &self.w4_copies,
            &self.w4_ext_owner,
        );
        eprintln!(
            "BRIDGE-SATURATION-W4: stage={} rules={} rules-automaton={} rules-other={} bounce={} bounce-offered={} bounce-defers={} bounce-memo={} resolve-calls={} resolve-changed={} resolve-superseded={} resolve-map-entries={} s-ext-step={:.2} s-role-update={:.2} s-resolve={:.2} {}",
            stage,
            self.applied_total_rule_count,
            self.w4_rule_automaton,
            self.w4_rule_other,
            self.w4_bounce,
            self.w4_bounce_offered,
            self.w4_bounce_defers,
            self.w4_bounce_memo.len(),
            self.w4_resolve_calls,
            self.w4_resolve_changed,
            self.w4_resolve_superseded,
            self.w4_resolve_map_entries,
            self.w4_ns_ext_step as f64 / 1e9,
            self.w4_ns_role_update as f64 / 1e9,
            self.w4_ns_resolve as f64 / 1e9,
            census,
        );
        if stage != "interval" {
            eprintln!(
                "BRIDGE-SATURATION-W4-SIM: stage={} {}",
                stage,
                calc_alg_context.process_context().w4_factored_simulation(
                    calc_alg_context.ontology_arenas(),
                    &self.w4_ext_owner,
                ),
            );
        }
    }

    /// Port of `hasRemainingExtensionProcessingNodes` (.cpp 689-698).
    pub fn has_remaining_extension_processing_nodes(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.has_remaining_processing_nodes(calc_alg_context) {
            return true; // 691
        }
        let ext_pro_indi_queue =
            calc_alg_context.saturation_sucessor_extension_individual_node_processing_queue(false); // 693
                                                                                                    // if (extProIndiQueue && !extProIndiQueue->isEmpty()) { return true; }
        if ext_pro_indi_queue.is_some() {
            let not_empty = !calc_alg_context
                .process_context()
                .sat_succ_ext_ind_node_proc_queue(ext_pro_indi_queue)
                .is_empty();
            if not_empty {
                return true; // 695
            }
        }
        false // 697
    }

    /// Port of `hasRemainingMergingCriticalExtensionProcessingNodes` (.cpp 702-713).
    pub fn has_remaining_merging_critical_extension_processing_nodes(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.conf_check_critical_concepts && self.has_next_critical_concepts(calc_alg_context) {
            return true; // 704
        }
        if calc_alg_context
            .processing_data_box()
            .has_saturation_atmost_merging_process_linker()
        {
            return true; // 707
        }
        if self.has_remaining_extension_processing_nodes(calc_alg_context) {
            return true; // 710
        }
        false // 712
    }

    /// Port of `continueNominalDelayedIndividualNodeProcessing` (.cpp 718-757).
    pub fn continue_nominal_delayed_individual_node_processing(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut nominal_delayed_individual_node_processing_continued = false; // 719
        if calc_alg_context
            .processing_data_box()
            .has_nominal_delayed_individual_saturation_process_node_linker()
        {
            if self.is_consistence_data_available(calc_alg_context) {
                while calc_alg_context
                    .processing_data_box()
                    .has_nominal_delayed_individual_saturation_process_node_linker()
                {
                    // linker = take…(); indiProcessNode = linker->getProcessingIndividual();
                    let nominal_delayed_ind_sat_proc_node_linker = calc_alg_context
                        .processing_data_box_mut()
                        .take_nominal_delayed_individual_saturation_process_node_linker();
                    calc_alg_context
                        .process_context_mut()
                        .indi_sat_process_node_linker_mut(nominal_delayed_ind_sat_proc_node_linker)
                        .set_processing_queued(false);
                    let mut indi_process_node = calc_alg_context
                        .process_context()
                        .indi_sat_process_node_linker(nominal_delayed_ind_sat_proc_node_linker)
                        .get_processing_individual();

                    // CCriticalSaturationConceptTypeQueues* criticalConceptQueues =
                    //   indiProcessNode->getCriticalConceptTypeQueues(false);
                    // if (criticalConceptQueues && criticalConceptQueues->hasCriticalSaturationConceptsQueued()) {
                    //   CCriticalIndividualNodeProcessingQueue* q =
                    //     processingDataBox->getSaturationCriticalIndividualNodeProcessingQueue(true);
                    //   q->insertProcessIndiviudal(indiProcessNode);
                    //   criticalConceptQueues->setProcessNodeQueued(true);
                    // }
                    // W2-DEFER[api]: CCriticalSaturationConceptTypeQueues satellite
                    // (`get_critical_concept_type_queues` returns an opaque handle).

                    // CSaturationIndividualNodeNominalHandlingData* nominalHandlingData =
                    //   indiProcessNode->getNominalHandlingData(false);
                    // if (nominalHandlingData && nominalHandlingData->getDelayedNominalConceptSaturationProcessLinker()) {
                    //   while (nominalHandlingData->getDelayedNominalConceptSaturationProcessLinker()) {
                    //     CConceptSaturationProcessLinker* l = nominalHandlingData->takeDelayedNominalConceptSaturationProcessLinker();
                    //     l->clearNext();
                    //     indiProcessNode->addConceptSaturationProcessLinker(l);
                    //   }
                    //   addIndividualToProcessingQueue(indiProcessNode, calcAlgContext);
                    // }
                    // W2-DEFER[api]: CSaturationIndividualNodeNominalHandlingData satellite
                    // (`get_nominal_handling_data` returns an opaque handle); the
                    // re-queueing `addIndividualToProcessingQueue` is part of that block.

                    // indiProcessNode->getIndividualSaturationCompletionNodeLinker(true)->setProcessingQueued(false);
                    calc_alg_context
                        .process_context_mut()
                        .sat_node_set_individual_saturation_completion_node_linker_queued(
                            indi_process_node,
                            false,
                        ); // 747
                    self.add_individual_to_completion_queue(
                        &mut indi_process_node,
                        calc_alg_context,
                    ); // 748
                    nominal_delayed_individual_node_processing_continued = true;
                    // 749
                }

                calc_alg_context
                    .processing_data_box_mut()
                    .set_delayed_nominal_processing_occured(false); // 752
            }
        }
        nominal_delayed_individual_node_processing_continued // 756
    }

    /// Port of `completeSaturatedIndividualNodes` (.cpp 760-785).
    pub fn complete_saturated_individual_nodes(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        self.verify_predecessor_merged_extension_copy_dependents(calc_alg_context);
        let mut completed_individual_count: Cint64 = 0; // 762
        if calc_alg_context
            .processing_data_box()
            .has_individual_saturation_completion_node_linker()
        {
            while calc_alg_context
                .processing_data_box()
                .has_individual_saturation_completion_node_linker()
            {
                // linker = take…(); indiProcessNode = linker->getProcessingIndividual();
                let indi_process_node_linker = calc_alg_context
                    .processing_data_box_mut()
                    .take_individual_saturation_completion_node_linker();
                let indi_process_node = calc_alg_context
                    .process_context()
                    .indi_sat_process_node_linker(indi_process_node_linker)
                    .get_processing_individual(); // 765
                let mut complete_individual = true; // 767
                                                    // if (indiProcessNode->getIndirectStatusFlags()->hasMissedABoxConsistencyFlag())
                                                    // W2-DEFER[api]: the `hasMissedABoxConsistencyFlag` status bit is not
                                                    // yet ported; treated as unset (the common "complete now" path).
                let has_missed_abox_consistency = false;
                if has_missed_abox_consistency {
                    if !self.is_consistence_data_available(calc_alg_context) {
                        complete_individual = false; // 770
                        calc_alg_context
                            .processing_data_box_mut()
                            .add_nominal_delayed_individual_saturation_process_node_linker(
                                indi_process_node_linker,
                            ); // 771
                               // if (indiProcessNode->getReapplyConceptSaturationLabelSet(false)) {
                               //   …->setLastNominalIndependentConceptSaturationDescriptorLinker(
                               //       …->getConceptSaturationDescriptionLinker());
                               // }
                               // W2-DEFER[api]: the label-set last-nominal-independent linker
                               // accessors are not yet ported.
                    }
                }
                if complete_individual {
                    calc_alg_context
                        .processing_data_box_mut()
                        .add_individual_saturation_completed_node_linker(indi_process_node_linker); // 778
                    completed_individual_count += 1; // 779
                    calc_alg_context
                        .process_context_mut()
                        .sat_node_mut(indi_process_node)
                        .set_completed(true); // 780
                    let final_debug = super::sat_final_debug_tag();
                    let reference = calc_alg_context
                        .process_context()
                        .sat_node(indi_process_node)
                        .get_saturation_concept_reference_linking();
                    let reference_concept = if reference.is_some() {
                        calc_alg_context
                            .process_context()
                            .extended_con_ref_linking_data(reference)
                            .get_saturation_concept()
                    } else {
                        ConceptId::NONE
                    };
                    if reference_concept.is_some()
                        && final_debug
                            == Some(
                                calc_alg_context
                                    .ontology_arenas()
                                    .concept(reference_concept)
                                    .get_concept_tag(),
                            )
                    {
                        let label = calc_alg_context
                            .process_context()
                            .sat_node(indi_process_node)
                            .reapply_con_sat_label_set;
                        eprintln!(
                            "SAT-FINAL node={} tag={} label={} flags={:#x}",
                            indi_process_node.raw,
                            calc_alg_context
                                .ontology_arenas()
                                .concept(reference_concept)
                                .get_concept_tag(),
                            if label.is_some() {
                                calc_alg_context
                                    .process_context()
                                    .reapply_con_sat_label_set(label)
                                    .get_concept_count()
                            } else {
                                0
                            },
                            calc_alg_context
                                .process_context()
                                .sat_node(indi_process_node)
                                .indirect_status_flags
                                .get_flags(),
                        );
                        if label.is_some() {
                            let mut descriptor = calc_alg_context
                                .process_context()
                                .reapply_con_sat_label_set(label)
                                .get_concept_saturation_description_linker();
                            while descriptor.is_some() {
                                let (concept, negated, next) = {
                                    let value =
                                        calc_alg_context.process_context().con_sat_desc(descriptor);
                                    (
                                        value.get_concept(),
                                        value.get_negation(),
                                        value.get_next_concept_desciptor(),
                                    )
                                };
                                let concept_ref =
                                    calc_alg_context.ontology_arenas().concept(concept);
                                if !negated
                                    && matches!(
                                        concept_ref.get_operator_code(),
                                        super::super::model::op::CCSOME
                                            | super::super::model::op::CCAQSOME
                                    )
                                {
                                    let fillers = concept_ref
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
                                        "SAT-FINAL-SOME concept={} role={} fillers=[{}]",
                                        concept_ref.get_concept_tag(),
                                        if concept_ref.get_role().is_some() {
                                            calc_alg_context
                                                .ontology_arenas()
                                                .role(concept_ref.get_role())
                                                .get_role_tag()
                                        } else {
                                            -1
                                        },
                                        fillers,
                                    );
                                } else if concept_ref.get_operator_code()
                                    == super::super::model::op::CCAQCHOOCE
                                {
                                    let operands = concept_ref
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
                                        "SAT-FINAL-CHOOSE concept={} neg={} operands=[{}]",
                                        concept_ref.get_concept_tag(),
                                        negated,
                                        operands,
                                    );
                                }
                                descriptor = next;
                            }
                        }
                    }
                }
            }
        }
        completed_individual_count > 0 // 784
    }

    /// Port of `hasRemainingProcessingNodes` (.cpp 788-793).
    pub fn has_remaining_processing_nodes(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let pdb = calc_alg_context.processing_data_box();
        if pdb.has_individual_saturation_process_node_linker()
            || pdb.has_individual_disjunct_common_concept_extract_process_linker()
        {
            return true; // 790
        }
        false // 792
    }

    /// Port of `setDelayedNominalProcessingOccured` (.cpp 6910-6912).
    pub fn set_delayed_nominal_processing_occured(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        calc_alg_context
            .processing_data_box_mut()
            .set_delayed_nominal_processing_occured(true); // 6911
    }

    /// Port of `setInsufficientNodeOccured` (.cpp 6915-6917).
    pub fn set_insufficient_node_occured(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        calc_alg_context
            .processing_data_box_mut()
            .set_insufficient_node_occured(true); // 6916
    }

    /// Port of `setProblematicEQCandidateOccured` (.cpp 6920-6922).
    pub fn set_problematic_eq_candidate_occured(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        calc_alg_context
            .processing_data_box_mut()
            .set_problematic_eq_candidate_occured(true); // 6921
    }

    /// Port of `addIndividualToProcessingQueue` (.cpp 7119-7125).
    pub fn add_individual_to_processing_queue(
        &mut self,
        process_indi: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let process_node_linker = calc_alg_context
            .process_context_mut()
            .sat_node_individual_saturation_process_node_linker(*process_indi, true); // 7120
        if !calc_alg_context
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
                .add_individual_saturation_process_node_linker(process_node_linker);
            // 7123
        }
    }

    /// Port of `addUninitializedIndividualToProcessingQueue` (.cpp 7127-7131).
    pub fn add_uninitialized_individual_to_processing_queue(
        &mut self,
        process_indi: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if !calc_alg_context
            .process_context()
            .sat_node(*process_indi)
            .is_initialized()
        {
            self.add_individual_to_processing_queue(process_indi, calc_alg_context);
            // 7129
        }
    }

    /// Port of `addIndividualToCompletionQueue` (.cpp 7135-7141).
    pub fn add_individual_to_completion_queue(
        &mut self,
        process_indi: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if !calc_alg_context
            .process_context()
            .sat_node_individual_saturation_completion_node_linker_queued(*process_indi)
        {
            // CIndividualSaturationProcessNodeLinker* processNodeLinker =
            //   processIndi->getIndividualSaturationCompletionNodeLinker(true);
            calc_alg_context
                .process_context_mut()
                .sat_node_set_individual_saturation_completion_node_linker_queued(
                    *process_indi,
                    true,
                ); // 7137
            let process_node_linker = calc_alg_context
                .process_context_mut()
                .sat_node_individual_saturation_completion_node_linker(*process_indi, true);
            calc_alg_context
                .processing_data_box_mut()
                .add_individual_saturation_completion_node_linker(process_node_linker);
            // 7139
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::model::role::Role;
    use super::super::super::process::sat_node::IndividualSaturationProcessNode;
    use super::super::algorithm::SaturationTaskHandleAlgorithm;
    use super::super::satellites::{ConceptSaturationProcessLinker, RoleSaturationProcessLinker};
    use super::*;

    #[test]
    fn has_remaining_extension_processing_nodes_reads_successor_extension_queue() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(23));
        let queue = ctx.saturation_sucessor_extension_individual_node_processing_queue(true);

        assert!(!algo.has_remaining_extension_processing_nodes(&mut ctx));

        ctx.process_context_mut()
            .sat_succ_ext_ind_node_proc_queue_mut(queue)
            .insert_process_individual(node, 23);

        assert!(algo.has_remaining_extension_processing_nodes(&mut ctx));
    }

    #[test]
    fn orphaned_concept_work_is_reconnected_to_the_global_queue() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(23));
        let concept_work = ctx
            .process_context_mut()
            .alloc_con_sat_proc_linker(ConceptSaturationProcessLinker::new());
        ctx.process_context_mut()
            .sat_node_mut(node)
            .set_concept_saturation_process_linker(concept_work);

        // Model the lost-owner state: the node-local work exists and the
        // intrusive linker still claims to be queued, but the global queue is
        // empty. Normal insertion would suppress this node indefinitely.
        let node_linker = ctx
            .process_context_mut()
            .sat_node_individual_saturation_process_node_linker(node, true);
        ctx.process_context_mut()
            .indi_sat_process_node_linker_mut(node_linker)
            .set_processing_queued(true);
        assert!(!ctx
            .processing_data_box()
            .has_individual_saturation_process_node_linker());

        assert!(algo.requeue_orphaned_saturation_work(&mut ctx));
        assert!(ctx
            .processing_data_box()
            .has_individual_saturation_process_node_linker());
        assert_eq!(
            ctx.processing_data_box_mut()
                .take_individual_saturation_process_node_linker(),
            node_linker
        );
    }

    #[test]
    fn orphaned_successor_work_is_reconnected_to_the_global_queue() {
        let _test_env = crate::test_env::read();
        let mut algo = SaturationTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let node = ctx
            .process_context_mut()
            .alloc_sat_node(IndividualSaturationProcessNode::new(31));
        let mut role = Role::new();
        role.init_with_tag(7);
        let role = ctx.ontology_arenas_mut().alloc_role(role);
        let succ_ext = ctx
            .process_context_mut()
            .sat_node_ext_successor_extension_data(node, true);
        let all_ext = ctx
            .process_context_mut()
            .sat_successor_extension_all_concepts_extension_data(succ_ext, true);
        let mut role_work = RoleSaturationProcessLinker::new();
        role_work.init_role_process_linker(role);
        let role_work = ctx
            .process_context_mut()
            .alloc_role_sat_proc_linker(role_work);
        ctx.process_context_mut()
            .sat_indi_node_all_concept_ext_data_mut(all_ext)
            .role_process_linker = role_work;
        ctx.process_context_mut()
            .sat_indi_node_succ_ext_data_mut(succ_ext)
            .set_extension_processing_queued(true);

        assert!(!algo.has_remaining_extension_processing_nodes(&mut ctx));
        assert!(algo.requeue_orphaned_saturation_work(&mut ctx));
        assert!(algo.has_remaining_extension_processing_nodes(&mut ctx));
        assert!(ctx
            .process_context()
            .sat_indi_node_succ_ext_data(succ_ext)
            .is_extension_processing_queued());
    }
}
