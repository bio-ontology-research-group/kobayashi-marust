//! `saturation::algorithm` — the approximate-saturation task-handle.
//!
//! Ports the MEMBER FIELDS of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauApproximationSaturationTaskHandleAlgorithm.h`
//! (the `// protected variables` block, lines 467–590). This is the struct
//! definition only (wave W4); the ~195 method bodies (the `apply*Rule` saturation
//! engine, the driver loop, node init, ATMOST cardinality merging, critical-concept
//! detection, extension propagation, cache hand-off) land later as the
//! `SAT u01..u12` batches — see `manifest/03-saturation-calc.md`.
//!
//! KONCLUDE-PORT-NOTE[ownership]: `CCalculationTableauApproximationSaturationTaskHandleAlgorithm`
//! is NOT arena-allocated — one instance lives per worker thread (built by the
//! `CTaskHandleAlgorithmBuilder`). The context back-pointer `mCalcAlgContext` and
//! the databox alias `mProcessingDataBox` become opaque `Cint64`; the
//! ctor-injected backend cache handler + occurrence-statistics collector and the
//! two by-value saturation analysers use `saturation::stubs`; the cached
//! completion-graph vectors reuse `process::stubs`, and the last-config / debug
//! task reuse `completion::stubs`. Method bodies are the `SAT u01..u12` units below.

#![allow(dead_code)]

use crate::fxhash::FxHashMap as HashMap;
use std::sync::OnceLock;

use super::super::completion::stubs::{
    CalculationConfigurationExtension, SatisfiableCalculationTask,
};
use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::ConceptId;
use super::super::process::SatNodeId;
use super::super::process::node_resolution::IndividualProcessNodeVector;
use super::stubs::{
    SatisfiableTaskSaturationIndividualsAnalyser,
    SatisfiableTaskSaturationOccurrenceStatisticsCollector,
    SatisfiableTaskSaturationPreyingAnalyser, SaturationNodeBackendAssociationCacheHandler,
};

/// KONCLUDE-PORT-NOTE[pointer-alias]: `typedef void (...::*TableauRuleFunction)(...)`
/// — a pointer-to-member of the rule-application methods. Until the `apply*Rule`
/// saturation methods are ported (the `SAT u01..u12` batches), a rule slot is an
/// opaque `Cint64` index/handle (`INVALID` == `nullptr`). The jump tables become
/// fixed `[Cint64; N]`.
pub type TableauRuleFunction = Cint64;

/// Number of rule slots in the jump tables (`mRuleFuncCount`).
pub const RULE_FUNC_COUNT: usize = 200;

#[derive(Clone, Copy)]
enum SuccessorIterationOrder {
    Native,
    Ascending,
    Descending,
    Seeded(u64),
}

fn successor_iteration_order() -> SuccessorIterationOrder {
    static ORDER: OnceLock<SuccessorIterationOrder> = OnceLock::new();
    *ORDER.get_or_init(|| {
        let value = std::env::var("KM_SAT_SUCCESSOR_ORDER").unwrap_or_default();
        if value.eq_ignore_ascii_case("native") {
            SuccessorIterationOrder::Native
        } else if value.eq_ignore_ascii_case("descending") {
            SuccessorIterationOrder::Descending
        } else if value.eq_ignore_ascii_case("seeded") {
            let seed = std::env::var("KM_SAT_SUCCESSOR_SEED")
                .ok()
                .and_then(|seed| seed.parse().ok())
                .unwrap_or(0);
            SuccessorIterationOrder::Seeded(seed)
        } else {
            SuccessorIterationOrder::Ascending
        }
    })
}

fn splitmix64(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

/// Stable traversal key for schedule experiments. Each snapshot site receives
/// an independent seed-derived salt, approximating the independently keyed
/// maps in the historical implementation without process-random behaviour.
pub(super) fn successor_iteration_key(site: u64, raw: u64) -> u64 {
    match successor_iteration_order() {
        SuccessorIterationOrder::Native => raw,
        SuccessorIterationOrder::Ascending => raw,
        SuccessorIterationOrder::Descending => !raw,
        SuccessorIterationOrder::Seeded(seed) => {
            let salt = splitmix64(seed ^ site.wrapping_mul(0x9e3779b97f4a7c15));
            splitmix64(raw ^ salt)
        }
    }
}

pub(super) fn preserve_native_successor_iteration() -> bool {
    matches!(successor_iteration_order(), SuccessorIterationOrder::Native)
}

/// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm`.
///
/// The per-thread approximate-saturation engine. This unit ports the member
/// fields only; the method bodies are deferred.
///
/// W4 method-batch: SAT u01..u12  (the ~195 `apply*Rule` / driver / node-init /
/// ATMOST-merging / critical-concept / extension-propagation / cache-handoff
/// methods — see `manifest/03-saturation-calc.md`).
pub struct SaturationTaskHandleAlgorithm {
    // --- context + databox back-refs (.h 469–470) ---
    /// `CCalculationAlgorithmContextBase* mCalcAlgContext`. [ownership] opaque
    /// back-handle (the Layer-7 ctx↔algo cycle).
    pub calc_alg_context: Cint64,
    /// `CProcessingDataBox* mProcessingDataBox`. [ownership] opaque alias of the
    /// context-owned databox.
    pub processing_data_box: Cint64,

    // --- satisfiable-task analysers + collectors + backend cache (.h 472–476) ---
    /// `CSatisfiableTaskSaturationPreyingAnalyser` (by value).
    pub sat_task_saturation_prey_analyser: SatisfiableTaskSaturationPreyingAnalyser,
    /// `CSatisfiableTaskSaturationIndividualsAnalyser` (by value).
    pub sat_task_saturation_indi_analyser: SatisfiableTaskSaturationIndividualsAnalyser,
    /// `CSatisfiableTaskSaturationOccurrenceStatisticsCollector*` (ctor-injected pointer).
    pub sat_task_occ_stat_collector: Id<SatisfiableTaskSaturationOccurrenceStatisticsCollector>,
    /// `CSaturationNodeBackendAssociationCacheHandler*` (ctor-injected pointer).
    pub backend_ass_cace_handler: Id<SaturationNodeBackendAssociationCacheHandler>,

    // --- rule jump tables (.h 479–485) ---
    /// `TableauRuleFunction* mPosJumpFuncVec`. [pointer-alias] opaque (points into
    /// `pos_tableau_rule_jump_func_vec`).
    pub pos_jump_func_vec: Cint64,
    /// `TableauRuleFunction* mNegJumpFuncVec`.
    pub neg_jump_func_vec: Cint64,
    pub pos_tableau_rule_jump_func_vec: [TableauRuleFunction; RULE_FUNC_COUNT],
    pub neg_tableau_rule_jump_func_vec: [TableauRuleFunction; RULE_FUNC_COUNT],

    // --- saturation mode + config flags (.h 488–526) ---
    pub opt_independent_saturation_mode: bool,
    pub conf_implication_adding_skipping: bool,
    pub conf_force_all_concept_insertion: bool,
    pub conf_force_all_copy_instead_of_substituition: bool,
    pub conf_debugging_write_data: bool,
    pub conf_debugging_write_data_saturation_tasks: bool,
    pub wrote_functional_succ_pred_merging_debug_string: bool,
    pub conf_add_critical_concepts_to_queues: bool,
    pub conf_directly_critical_to_insufficient: bool,
    pub conf_check_critical_concepts: bool,
    pub conf_concepts_extension_processing: bool,
    pub conf_all_concepts_extension_processing: bool,
    pub conf_functional_concepts_extension_processing: bool,
    /// Retain/recover successor-extension work appended while its node is the
    /// intrusive queue's current item. Enabled only by a certified route.
    pub conf_requeue_orphaned_saturation_work: bool,
    pub conf_nominal_processing: bool,
    pub conf_copy_node_from_top_individual_for_many_concepts: bool,
    pub conf_simple_merging_test_for_atmost_critical_testing: bool,
    pub conf_detailed_merging_test_for_atmost_critical_testing: bool,
    pub conf_delayed_merging_critical_atmost_concepts: bool,
    pub conf_delayed_merging_critical_atmost_concepts_cardinality_size: Cint64,
    pub conf_resolve_operand_concept_size: Cint64,
    pub conf_force_many_concept_saturation: Cint64,
    pub conf_referred_node_many_concept_count: Cint64,
    pub conf_many_concept_referred_node_count_process_limit: Cint64,
    pub conf_referred_node_concept_count_process_limit: Cint64,
    pub conf_referred_node_unprocessed_count_process_limit: Cint64,
    pub conf_referred_node_checking_depth: Cint64,
    pub conf_occurrence_statistics_collection: Cint64,

    // --- last config (.h 528) ---
    pub last_config: Id<CalculationConfigurationExtension>,

    // --- cached completion-graph state (.h 532–540) ---
    pub cached_completion_graph_missing: bool,
    pub cached_completion_graph_loaded: bool,
    pub det_cached_cg_indi_vector: Id<IndividualProcessNodeVector>,
    pub non_det_cached_cg_indi_vector: Id<IndividualProcessNodeVector>,
    pub non_det_consistency_cg: bool,
    pub det_consistency_cg: bool,
    pub representative_data_loaded: bool,
    pub representative_data_available: bool,
    /// Immutable bridge-local equivalent of the non-deterministic prefix of
    /// the cached consistency completion graph's nominal labels. The generic
    /// consistency-task handles above remain fail-closed; the native ABox
    /// orchestrator installs this plain snapshot before saturation.
    pub native_consistency_nominal_nondeterministic_prefix:
        Option<HashMap<Cint64, Vec<(ConceptId, bool)>>>,

    // --- applied-rule counters (debugging, .h 545–551) ---
    pub applied_all_rule_count: Cint64,
    pub applied_some_rule_count: Cint64,
    pub applied_and_rule_count: Cint64,
    pub applied_or_rule_count: Cint64,
    pub applied_atleast_rule_count: Cint64,
    pub applied_atmost_rule_count: Cint64,
    pub applied_total_rule_count: Cint64,

    // --- added-concept counters (.h 553–558) ---
    pub added_all_concepts: Cint64,
    pub added_some_concepts: Cint64,
    pub added_impl_concepts: Cint64,
    pub added_trigg_concepts: Cint64,
    pub added_sub_concepts: Cint64,
    pub added_else_concepts: Cint64,

    // --- node-substitution / copy counters (.h 560–561) ---
    pub substituited_indi_node_count: Cint64,
    pub copied_indi_node_count: Cint64,

    // --- status-update counters (.h 563–564) ---
    pub direct_updated_status_indi_node_count: Cint64,
    pub indirect_updated_status_indi_node_count: Cint64,

    // --- nominal / cardinality update counters (.h 566–567) ---
    pub successor_connected_nominal_updated_count: Cint64,
    pub maximum_cardinality_candidates_updated_count: Cint64,

    // --- ALL-successor-ext + disjunction-skip counters (.h 569, 572) ---
    pub all_succ_ext_initialized_count: Cint64,
    pub disjunction_initialized_skipped_count: Cint64,

    // --- debug model strings (.h 575–584) ---
    pub debug_indi_model_string_list: Vec<String>,
    pub debug_indi_model_string: String,
    pub rule_begin_debug_indi_model_string: String,
    pub rule_end_debug_indi_model_string: String,
    pub end_saturation_debug_indi_model_string: String,
    /// `CSatisfiableCalculationTask* mDebugTestingSaturationTask`.
    pub debug_testing_saturation_task: Id<SatisfiableCalculationTask>,
    pub debug_test_saturation_debug_indi_model_string: String,

    /// KM allocation scratch: AND-family rules snapshot ontology operands
    /// before mutating the process context. Reusing one worker-local buffer
    /// avoids one heap allocation for each of tens of millions of saturation
    /// applications while preserving the exact operand sequence.
    pub and_operand_buffer: Vec<NegLink<ConceptId>>,

    // --- insufficiency counters (.h 588–589) ---
    pub insufficient_atmost_count: Cint64,
    pub insufficient_all_count: Cint64,
    // KM diagnostic counters (no C++ analogue): per-type critical-deferral
    // tallies surfaced through the KM_SAT_DEBUG stats line.
    pub insufficient_or_count: Cint64,
    pub insufficient_eqcand_count: Cint64,
    pub insufficient_value_count: Cint64,
    pub insufficient_nominal_count: Cint64,

    // --- opt-in KM/Konclude saturation comparison counters ---
    // These mirror the temporary `KSATDBG` counters used in the reference
    // Konclude build.  Keeping the gate on the algorithm object avoids an
    // environment lookup (and all counter writes) in the production hot path.
    pub diagnostic_counters_enabled: bool,
    pub diagnostic_concept_add_attempt_count: Cint64,
    pub diagnostic_concept_add_new_count: Cint64,
    pub diagnostic_all_rule_count: Cint64,
    pub diagnostic_all_back_prop_count: Cint64,
    pub diagnostic_successor_create_count: Cint64,
    pub diagnostic_max_label_count: Cint64,
    // --- w6: automaton lane (see `ProcessContext::sat_lane_init`) ---
    /// `KM_SAT_W6`: 0 off, 1 shared storage of the automaton part of labels,
    /// 2 also the transitions waiting per node and role, 3 whole sets move
    /// along role edges (`w6_lane`).
    pub w6_mode: u8,
    /// Rule applications of this algorithm object (all operators).
    pub w6_rules: u64,
    /// `KM_SAT_W6_FP=<n>`: print the logical label fingerprint every n rule
    /// applications and at the fixpoint (0 = never).
    pub w6_fp_interval: u64,
    pub w6_fp_next: u64,
    // --- w4: role-chain automaton state propagation (opt-in, see s06) ---
    /// `KM_SAT_W4_BOUNCE`: add the there-and-back image of pushed universal
    /// operands to the pushing node before its successors are resolved.
    pub w4_bounce: bool,
    /// `KM_SAT_W4_CENSUS`: diagnostic counters and node census.
    pub w4_census: bool,
    /// (operand concept, negation, creation role) -> concepts that come back.
    pub w4_bounce_memo: crate::fxhash::FxHashMap<(Cint64, bool, Cint64), std::sync::Arc<[(ConceptId, bool)]>>,
    pub w4_bounce_pending: Vec<(ConceptId, bool)>,
    pub w4_bounce_offered: u64,
    pub w4_bounce_defers: u64,
    pub w4_resolve_calls: u64,
    pub w4_resolve_changed: u64,
    pub w4_resolve_superseded: u64,
    pub w4_resolve_map_entries: u64,
    pub w4_ns_role_update: u64,
    pub w4_ns_resolve: u64,
    pub w4_ns_ext_step: u64,
    pub w4_rule_automaton: u64,
    pub w4_rule_other: u64,
    /// extension data id -> owning node (census only).
    pub w4_ext_owner: crate::fxhash::FxHashMap<Cint64, SatNodeId>,
    pub w4_last_census: Option<std::time::Instant>,
    pub w4_census_interval: u64,
    pub w4_copies: crate::fxhash::FxHashSet<Cint64>,
    /// KM-BRIDGE: the value singleton concepts (`v(y1) ∧ v(y2) → y1 = y2`)
    /// the completion merges at fixpoint (u02 `ht_apply_singleton_merges`).
    /// Saturation has no such merge, so a node where one could happen (a
    /// second carrier, or a carrier counted twice) is insufficient (s03, s02).
    pub value_singletons: crate::fxhash::FxHashSet<ConceptId>,
    /// Irreflexivity concepts `¬∃R.Self` for which saturation is exact
    /// without a rule: no saturation node can carry an `R` self link
    /// (bridge `saturation_exact_negated_self`). Others take the ELSE rule.
    pub exact_negated_self: crate::fxhash::FxHashSet<ConceptId>,
    /// Roles whose existential successors need no INSUFFICIENT flag for the
    /// disjoint roles above them: the edge to the fresh successor can never
    /// carry two disjoint roles (bridge `saturation_exact_disjoint_roles`).
    pub exact_disjoint_roles: crate::fxhash::FxHashSet<super::super::model::RoleId>,
    /// KM extension (s09 `has_two_flip_disjuncts`): flippable class names `d`
    /// with the names `S` of their told axioms `d ⊑ S` (bridge
    /// `flippable_disjuncts`). A disjunction counts as satisfied on a node
    /// where two of its positive disjuncts are such names, with every `S` in
    /// the label and neither `d` nor `¬d` there. Empty switches it off.
    pub flippable_disjuncts: crate::fxhash::FxHashMap<super::super::model::ConceptId, Vec<super::super::model::ConceptId>>,
    /// KM extension (s09 `resolve_or_lookahead`): refute the disjuncts of an
    /// unresolved disjunction on scratch copies of the node.
    pub or_lookahead: bool,
    /// The most probe nodes a pass creates; later disjunctions get the
    /// ordinary treatment.
    pub or_lookahead_limit: u64,
    /// Unresolved disjunctions waiting for their probe nodes: the node, the
    /// disjunction's descriptor, and one probe node per disjunct.
    pub or_lookahead_pending: Vec<(
        super::super::process::SatNodeId,
        super::super::process::stubs::ConceptSaturationDescriptorId,
        Vec<(super::super::model::NegLink<ConceptId>, super::super::process::SatNodeId)>,
    )>,
    pub or_lookahead_probe_nodes: crate::fxhash::FxHashSet<super::super::process::SatNodeId>,
    /// Probes of probes: they get no probes of their own.
    pub or_lookahead_deep_probes: crate::fxhash::FxHashSet<super::super::process::SatNodeId>,
    /// Whether look-ahead or a disjunct-choice pass is active, so the fixpoint
    /// may reopen after `check_critical_concepts_for_node` and late copies may
    /// inherit already-tested critical concepts.
    pub track_critical_concepts: bool,
    /// Records `(origin_anc, inv_role, inv_creation_role, succ_node, req_count)`
    /// for genuinely new predecessor-merge extension links installed on
    /// `origin_anc`, where `inv_role` is the triggering role on `origin_anc` and
    /// `inv_creation_role` is the newly installed extension role. Verified in a
    /// single bounded post-fixpoint pass so any copy/merge/ancestor dependent
    /// lacking a provably complete single-witness cover is marked insufficient.
    pub predecessor_merged_extension_records: Vec<(
        super::super::process::SatNodeId,
        super::super::model::RoleId,
        super::super::model::RoleId,
        super::super::process::SatNodeId,
        Cint64,
    )>,
    /// Additional dependents `(src -> [dep, ...])` created by `s06` functional
    /// merging or `s08` ancestor exemption when `src` carries a predecessor-merge
    /// extension link; checked in `verify_predecessor_merged_extension_copy_dependents`.
    pub predecessor_merged_extension_dependents:
        crate::fxhash::FxHashMap<super::super::process::SatNodeId, Vec<super::super::process::SatNodeId>>,
    /// Exact monotonicity certificates `(src, dep) -> (c_src, head_src)` for
    /// `predecessor_merged_extension_dependents`. An entry is recorded ONLY when,
    /// at registration time, `dep` has an allocated label set,
    /// `is_individual_node_label_merging_subset(src, dep, true)` holds (asserted
    /// under `cfg(debug_assertions)`), and `src` has `concept_count == c_src`
    /// with prepend-only descriptor chain head `head_src`. Because saturation
    /// label sets are strictly append-only, DP-3 skips the full subset scan when
    /// `(count_now, head_now) == (c_src, head_src)` or scans only the newly
    /// prepended prefix ahead of `head_src` (cross-checked against the full scan
    /// under `cfg(debug_assertions)`).
    pub predecessor_merged_extension_dep_verified_src_count: crate::fxhash::FxHashMap<
        (super::super::process::SatNodeId, super::super::process::SatNodeId),
        (Cint64, super::satellites::ConceptSaturationDescriptorId),
    >,
    /// Exact copy-origin snapshots `resolved_node -> (copy_base, copy_base_count)`
    /// recorded immediately after `initialize_individual_node_by_coping` copies
    /// `copy_base`'s label set verbatim into `resolved_node`. Because both label
    /// sets are append-only, `sat_node_label_count(copy_base) == copy_base_count`
    /// guarantees `L(copy_base) <= L(resolved_node)` in O(1).
    pub resolved_copy_base_snapshot: crate::fxhash::FxHashMap<
        super::super::process::SatNodeId,
        (super::super::process::SatNodeId, Cint64),
    >,
    /// Summary flags of critical concept classes observed during this pass, so
    /// post-reopen end-of-fixpoint re-verification skips untouched classes and
    /// nodes in O(1) without per-node allocation.
    pub has_critical_atmost: bool,
    pub has_critical_data_atmost: bool,
    pub has_critical_zero_atmost: bool,
    pub has_critical_forall: bool,
    pub has_critical_data_forall: bool,
    pub has_critical_eqcand: bool,
    pub has_critical_value_nominal: bool,
    pub critical_atmost_roles: crate::fxhash::FxHashSet<super::super::model::RoleId>,
    pub critical_forall_roles: crate::fxhash::FxHashSet<super::super::model::RoleId>,
    /// `sat_node_count()` immediately before the first look-ahead,
    /// disjunct-choice, or refutation reopen. Nodes at or above this index may
    /// be late copies that inherited critical concepts without queuing them.
    pub reopen_node_watermark: Option<usize>,
    /// `sat_succ_data_count()` immediately before the first reopen. Any role
    /// bucket whose `last_successor_link_data` index is at or above this
    /// watermark gained a new or extended successor during reopen even if
    /// `collect_linked_successor_nodes` already cleared `linked_stale`.
    pub reopen_succ_data_watermark: Option<usize>,
    /// Look-ahead, disjunct choice, or refutation node creation mutated the
    /// saturation graph since the last end-of-fixpoint critical recheck.
    pub critical_recheck_needed: bool,
    /// (probes created, disjunctions decided by refutation, nodes clashed)
    pub or_lookahead_stats: (u64, u64, u64),
    /// Concepts added because every surviving probe had them.
    pub or_lookahead_common: u64,
    /// Switch the common-consequence step off (KM_BRIDGE_SAT_NO_OR_COMMON).
    pub or_lookahead_no_common: bool,
    /// Disjunct-choice pass: do not cut probes and satisfied copies loose.
    /// Cutting is experimental (KM_BRIDGE_SAT_OR_PROBE_MODELS=1): a node cut
    /// loose no longer gets the flags of its source.
    pub or_choice_keep_copies: bool,
    /// Refutation pass: the nodes "C and not E", and the disjunctions a
    /// look-ahead was already started for at the end of the fixpoint.
    pub refutation_todo: crate::fxhash::FxHashMap<super::super::process::SatNodeId, Vec<(super::super::model::ConceptId, super::super::model::ConceptId)>>,
    pub refutation_nodes: Vec<super::super::process::SatNodeId>,
    pub refutation_asked: crate::fxhash::FxHashSet<(super::super::process::SatNodeId, super::satellites::ConceptSaturationDescriptorId)>,
    /// Disjunct-choice pass: copies whose own look-ahead was already started.
    pub or_choice_copy_asked: crate::fxhash::FxHashSet<(super::super::process::SatNodeId, super::satellites::ConceptSaturationDescriptorId)>,
    /// KM-BRIDGE: the first node that received each value singleton, and every
    /// node that received one (s03, s02).
    pub singleton_first_carrier: crate::fxhash::FxHashMap<ConceptId, SatNodeId>,
    pub singleton_carriers: crate::fxhash::FxHashSet<SatNodeId>,
}

impl SaturationTaskHandleAlgorithm {
    /// Port of `CCalculationTableauApproximationSaturationTaskHandleAlgorithm`
    /// construction.
    ///
    /// KONCLUDE-PORT-NOTE[uninit]: the C++ ctor sets the rule jump-table and takes
    /// the two ctor-injected handles (`backendAssCaceHandler`, `satTaskOccStatCollector`);
    /// the remaining fields are seeded by `readCalculationConfig` /
    /// `createCalculationAlgorithmContext`. The port mirrors that: every handle
    /// starts `INVALID`/`Id::NONE`, counters `0`, flags `false`, collections empty.
    /// The two ctor-injected handles are `Id::NONE` here; `new_with_handlers`
    /// installs them when the calling factory is ported.
    pub fn new() -> Self {
        SaturationTaskHandleAlgorithm {
            calc_alg_context: INVALID,
            processing_data_box: INVALID,

            sat_task_saturation_prey_analyser: Default::default(),
            sat_task_saturation_indi_analyser: Default::default(),
            sat_task_occ_stat_collector: Id::NONE,
            backend_ass_cace_handler: Id::NONE,

            pos_jump_func_vec: INVALID,
            neg_jump_func_vec: INVALID,
            pos_tableau_rule_jump_func_vec: [INVALID; RULE_FUNC_COUNT],
            neg_tableau_rule_jump_func_vec: [INVALID; RULE_FUNC_COUNT],

            opt_independent_saturation_mode: false,
            conf_implication_adding_skipping: false,
            conf_force_all_concept_insertion: false,
            conf_force_all_copy_instead_of_substituition: false,
            conf_debugging_write_data: false,
            conf_debugging_write_data_saturation_tasks: false,
            wrote_functional_succ_pred_merging_debug_string: false,
            conf_add_critical_concepts_to_queues: false,
            conf_directly_critical_to_insufficient: false,
            conf_check_critical_concepts: false,
            conf_concepts_extension_processing: false,
            conf_all_concepts_extension_processing: false,
            conf_functional_concepts_extension_processing: false,
            conf_requeue_orphaned_saturation_work: std::env::var_os(
                "KM_HT_REQUEUE_ORPHANED_SATURATION_WORK",
            )
            .is_some(),
            conf_nominal_processing: false,
            conf_copy_node_from_top_individual_for_many_concepts: false,
            conf_simple_merging_test_for_atmost_critical_testing: false,
            conf_detailed_merging_test_for_atmost_critical_testing: false,
            conf_delayed_merging_critical_atmost_concepts: false,
            conf_delayed_merging_critical_atmost_concepts_cardinality_size: 0,
            conf_resolve_operand_concept_size: 0,
            conf_force_many_concept_saturation: 0,
            conf_referred_node_many_concept_count: 0,
            conf_many_concept_referred_node_count_process_limit: 0,
            conf_referred_node_concept_count_process_limit: 0,
            conf_referred_node_unprocessed_count_process_limit: 0,
            conf_referred_node_checking_depth: 0,
            conf_occurrence_statistics_collection: 0,

            last_config: Id::NONE,

            cached_completion_graph_missing: false,
            cached_completion_graph_loaded: false,
            det_cached_cg_indi_vector: Id::NONE,
            non_det_cached_cg_indi_vector: Id::NONE,
            non_det_consistency_cg: false,
            det_consistency_cg: false,
            representative_data_loaded: false,
            representative_data_available: false,
            native_consistency_nominal_nondeterministic_prefix: None,

            applied_all_rule_count: 0,
            applied_some_rule_count: 0,
            applied_and_rule_count: 0,
            applied_or_rule_count: 0,
            applied_atleast_rule_count: 0,
            applied_atmost_rule_count: 0,
            applied_total_rule_count: 0,

            added_all_concepts: 0,
            added_some_concepts: 0,
            added_impl_concepts: 0,
            added_trigg_concepts: 0,
            added_sub_concepts: 0,
            added_else_concepts: 0,

            substituited_indi_node_count: 0,
            copied_indi_node_count: 0,

            direct_updated_status_indi_node_count: 0,
            indirect_updated_status_indi_node_count: 0,

            successor_connected_nominal_updated_count: 0,
            maximum_cardinality_candidates_updated_count: 0,

            all_succ_ext_initialized_count: 0,
            disjunction_initialized_skipped_count: 0,

            debug_indi_model_string_list: Vec::new(),
            debug_indi_model_string: String::new(),
            rule_begin_debug_indi_model_string: String::new(),
            rule_end_debug_indi_model_string: String::new(),
            end_saturation_debug_indi_model_string: String::new(),
            debug_testing_saturation_task: Id::NONE,
            debug_test_saturation_debug_indi_model_string: String::new(),
            and_operand_buffer: Vec::new(),

            insufficient_atmost_count: 0,
            insufficient_all_count: 0,
            insufficient_or_count: 0,
            insufficient_eqcand_count: 0,
            insufficient_value_count: 0,
            insufficient_nominal_count: 0,

            diagnostic_counters_enabled: std::env::var_os("KM_SAT_COUNTERS").is_some(),
            diagnostic_concept_add_attempt_count: 0,
            diagnostic_concept_add_new_count: 0,
            diagnostic_all_rule_count: 0,
            diagnostic_all_back_prop_count: 0,
            diagnostic_successor_create_count: 0,
            diagnostic_max_label_count: 0,
            w6_mode: std::env::var("KM_SAT_W6")
                .ok()
                .and_then(|value| value.parse::<u8>().ok())
                .unwrap_or(0),
            w6_rules: 0,
            w6_fp_interval: std::env::var("KM_SAT_W6_FP")
                .ok()
                .and_then(|value| value.parse::<u64>().ok())
                .unwrap_or(0),
            w6_fp_next: std::env::var("KM_SAT_W6_FP")
                .ok()
                .and_then(|value| value.parse::<u64>().ok())
                .unwrap_or(0),
            w4_bounce: std::env::var_os("KM_SAT_W4_BOUNCE").is_some(),
            w4_census: std::env::var_os("KM_SAT_W4_CENSUS").is_some(),
            w4_bounce_memo: Default::default(),
            w4_bounce_pending: Vec::new(),
            w4_bounce_offered: 0,
            w4_bounce_defers: 0,
            w4_resolve_calls: 0,
            w4_resolve_changed: 0,
            w4_resolve_superseded: 0,
            w4_resolve_map_entries: 0,
            w4_ns_role_update: 0,
            w4_ns_resolve: 0,
            w4_ns_ext_step: 0,
            w4_rule_automaton: 0,
            w4_rule_other: 0,
            w4_ext_owner: Default::default(),
            w4_last_census: None,
            w4_census_interval: std::env::var("KM_SAT_W4_CENSUS")
                .ok()
                .and_then(|value| value.parse::<u64>().ok())
                .unwrap_or(0),
            w4_copies: Default::default(),
            value_singletons: Default::default(),
            exact_negated_self: Default::default(),
            exact_disjoint_roles: Default::default(),
            flippable_disjuncts: Default::default(),
            or_lookahead: false,
            or_lookahead_limit: u64::MAX,
            or_lookahead_pending: Vec::new(),
            or_lookahead_probe_nodes: Default::default(),
            or_lookahead_deep_probes: Default::default(),
            track_critical_concepts: false,
            predecessor_merged_extension_records: Vec::new(),
            predecessor_merged_extension_dependents: Default::default(),
            predecessor_merged_extension_dep_verified_src_count: Default::default(),
            resolved_copy_base_snapshot: Default::default(),
            has_critical_atmost: false,
            has_critical_data_atmost: false,
            has_critical_zero_atmost: false,
            has_critical_forall: false,
            has_critical_data_forall: false,
            has_critical_eqcand: false,
            has_critical_value_nominal: false,
            critical_atmost_roles: Default::default(),
            critical_forall_roles: Default::default(),
            reopen_node_watermark: None,
            reopen_succ_data_watermark: None,
            critical_recheck_needed: false,
            or_lookahead_stats: (0, 0, 0),
            or_lookahead_common: 0,
            or_lookahead_no_common: std::env::var_os("KM_BRIDGE_SAT_NO_OR_COMMON").is_some(),
            or_choice_keep_copies: std::env::var_os("KM_BRIDGE_SAT_OR_PROBE_MODELS").is_none(),
            or_choice_copy_asked: Default::default(),
            refutation_todo: Default::default(),
            refutation_nodes: Vec::new(),
            refutation_asked: Default::default(),
            singleton_first_carrier: Default::default(),
            singleton_carriers: Default::default(),
        }
    }

    // ----------------------------------------------------------------------
    // Simple accessors. Every stateful method (the driver loop `handleTask`,
    // the apply*Rule saturation engine, node init, ATMOST cardinality merging,
    // critical-concept detection, extension propagation, cache hand-off) is
    // deferred to the W4 method-batch units (see manifest/03-saturation-calc.md).
    //
    // W4 method-batch: SAT u01..u12
    // ----------------------------------------------------------------------

    /// Port of `getAppliedANDRuleCount`.
    pub fn applied_and_rule_count(&self) -> Cint64 {
        self.applied_and_rule_count
    }
    /// Port of `getAppliedORRuleCount`.
    pub fn applied_or_rule_count(&self) -> Cint64 {
        self.applied_or_rule_count
    }
    /// Port of `getAppliedSOMERuleCount`.
    pub fn applied_some_rule_count(&self) -> Cint64 {
        self.applied_some_rule_count
    }
    /// Port of `getAppliedATLEASTRuleCount`.
    pub fn applied_atleast_rule_count(&self) -> Cint64 {
        self.applied_atleast_rule_count
    }
    /// Port of `getAppliedALLRuleCount`.
    pub fn applied_all_rule_count(&self) -> Cint64 {
        self.applied_all_rule_count
    }
    /// Port of `getAppliedATMOSTRuleCount`.
    pub fn applied_atmost_rule_count(&self) -> Cint64 {
        self.applied_atmost_rule_count
    }
    /// Port of `getAppliedTotalRuleCount`.
    pub fn applied_total_rule_count(&self) -> Cint64 {
        self.applied_total_rule_count
    }
}

impl Default for SaturationTaskHandleAlgorithm {
    fn default() -> Self {
        Self::new()
    }
}
