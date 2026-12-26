//! `completion::u02` — port unit #2 of the completion task-handle algorithm
//! (Core processing loop / driver family).
//!
//! Ports three methods of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`:
//!   - `continueIndividualProcessing`   (.cpp 2074–2094)
//!   - `takeNextProcessIndividual`      (.cpp 2190–2790)
//!   - `analyzeCompletionGraphStatistics` (.cpp 2794–2825)
//!
//! KONCLUDE-PORT-NOTE[ownership]: C++ threads the per-thread
//! `CCalculationAlgorithmContextBase*` through every method; the port passes it as
//! an explicit `&CalculationAlgorithmContextBase` / `&mut CalculationAlgorithmContextBase`
//! parameter (it owns the single `ProcessingDataBox`). `CIndividualProcessNode*`
//! becomes a `NodeId` (arena index). Individual nodes are resolved through the
//! not-yet-ported `getLocalizedIndividual`/node-arena subsystem, so the node-flag
//! and label-set reads below are `W3-DEFER[api]` stubs while the control flow is
//! kept verbatim.

#![allow(dead_code, unused_variables, unused_mut)]

use super::super::model::substrate::{Cint64, Id, NegLink};
use super::super::model::ConceptId;
use super::super::process::node::IndividualProcessNode;
use super::super::process::queues::{ConceptProcessingQueue, ConceptProcessingQueueId};
use super::super::process::{ClashDescId, ConDescId, LabelSetId, NodeId, TrackPointId};
use super::algorithm::{BranchKind, IndiNodeQueueType, DETERMINISTIC_PROCESS_PRIORITY};
use super::clash::CalcSignal;
use super::context::CalculationAlgorithmContextBase;

#[derive(Default)]
pub(super) struct SingletonLabelCache {
    scans: usize, pub(super) hits: usize, misses: usize, invalidations: usize,
    epoch: u64,
    /// Sorted singleton tags the cached entry lists were filtered to.
    filter_tags: Vec<Cint64>,
    labels: crate::fxhash::FxHashMap<usize, (
        Vec<(*const super::super::process::satellites::ReapplyConceptLabelSet, u64)>,
        Vec<(Cint64, ConDescId)>,
        Vec<usize>,
    )>,
}

/// Snapshot of the single-carrier singleton state at a retained consistency
/// leaf. Every singleton concept has at most one live carrier in
/// `0..node_count`. As long as the arenas below `node_count`,
/// `label_set_count`, and `con_desc_count` have no journaled mutations above
/// `base_epoch_depth` / `base_spine_depth`, only nodes allocated at or above
/// `node_count` need to be scanned for new singleton carriers.
pub struct RetainedSingletonBase {
    pub node_count: usize,
    pub label_set_count: usize,
    pub con_desc_count: usize,
    pub base_epoch_depth: usize,
    pub base_spine_depth: usize,
    pub first_carrier_by_tag: crate::fxhash::FxHashMap<Cint64, (NodeId, TrackPointId)>,
    pub all_singleton_tags: crate::fxhash::FxHashSet<Cint64>,
    pub membership: Option<(Cint64, Vec<u64>)>,
}

impl super::algorithm::CompletionTaskHandleAlgorithm {
    fn take_next_backend_reuse_expansion_individual(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        let q = calc_alg_context.get_backend_individual_reuse_expansion_queue(false);
        if q.is_some()
            && !calc_alg_context
                .process_context()
                .indi_unsorted_proc_queue(q)
                .is_empty()
        {
            let q = calc_alg_context.get_backend_individual_reuse_expansion_queue(true);
            let indi_proc_node = calc_alg_context
                .process_context_mut()
                .indi_unsorted_proc_queue_mut(q)
                .take_next_process_individual_node();
            self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_BackendExpansionReuse;
            return indi_proc_node;
        }
        NodeId::NONE
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::continueIndividualProcessing`.
    pub fn continue_individual_processing(
        &self,
        indi_proc_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // bool purgedIndiBlocked = indiProcNode->hasIndirectBlockedProcessingRestrictionFlags()
        //                          || indiProcNode->hasPurgedBlockedProcessingRestrictionFlags();
        let purged_indi_blocked = {
            let node = calc_alg_context.process_context().node(indi_proc_node);
            node.has_indirect_blocked_processing_restriction_flags()
                || node.has_purged_blocked_processing_restriction_flags()
        };
        if purged_indi_blocked {
            return false;
        }

        // CConceptProcessingQueue* conProQue = indiProcNode->getConceptProcessingQueue(false);
        let con_pro_que: ConceptProcessingQueueId = calc_alg_context
            .process_context_mut()
            .node_concept_processing_queue(indi_proc_node, false);

        // if (conProQue && !conProQue->isEmpty()) {
        if con_pro_que.is_some()
            && !calc_alg_context
                .process_context()
                .concept_proc_queue(con_pro_que)
                .is_empty()
        {
            // CConceptProcessPriority conProPri;
            // if (conProQue->getNextConceptProcessPriority(&conProPri)) {
            if let Some(con_pro_pri) = ConceptProcessingQueue::get_next_concept_process_priority(
                con_pro_que,
                calc_alg_context.process_context_mut(),
            ) {
                // double priority = conProPri.getPriority();
                let priority: f64 = con_pro_pri.get_priority();
                if priority < self.min_concept_processing_priority_level {
                    return false;
                }
            }
            return true;
        }
        false
    }

    /// W8: a thin standalone drive entry the selftest harness (and any non-Task
    /// caller) can invoke WITHOUT the still-`W3-DEFER` Task / scheduler adapter that
    /// `handle_task` acquires (`handle_task` short-circuits on
    /// `sat_calc_task == Id::NONE`). It performs `handle_task`'s inner main loop
    /// directly on a constructed context (cpp 1112-1236):
    ///
    /// ```text
    /// indi = takeNextProcessIndividual(ctx)
    /// while indi && !clash:
    ///   if individualNodeInitializing(indi, ctx):
    ///     cont = continueIndividualProcessing(indi, ctx)
    ///     while cont && !clash:
    ///       q = indi.getConceptProcessingQueue(true)
    ///       cpd = q.takeNextConceptDescriptorProcess()
    ///       cont = tableauRuleProcessing(indi, cpd, ctx)   // → tableauRuleChoice → apply_*_rule
    ///       if cont: cont = continueIndividualProcessing(indi, ctx)
    ///       else:    addConceptToProcessingQueue(cpd, q, indi, ctx)   // reinsert
    ///     individualNodeConclusion(indi, ctx)
    ///   indi = takeNextProcessIndividual(ctx)
    /// ```
    ///
    /// A raised clash/stop signal (the `clash.rs` stand-in for the C++
    /// `throw CCalculationClashProcessingException`, which `handle_task` catches)
    /// ends the drive early. Returns `true` if the completion graph is CONSISTENT
    /// (no clash raised), `false` if a clash/stop fired — exactly the verdict
    /// `handle_task`'s catch reads off the pending signal.
    ///
    /// The seeded root node must already be ON one of the individual processing
    /// queues (e.g. the immediately-processing queue) so `take_next_process_individual`
    /// returns it; that is the `buildCompletionGraph` seed the caller performs.
    pub fn run_completion_on(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // The outer search loop. `run_saturation_loop` drives the deterministic
        // completion until it either reaches a fixpoint (no pending signal ⇒
        // CONSISTENT) or a rule raises a clash/stop. On a clash with an open
        // disjunction branch point, `try_backtrack_or_branch` restores to the topmost
        // branch with a remaining alternative, clears the clash, and adds the next
        // disjunct; the loop then re-drives. When no open branch remains the clash is
        // genuine ⇒ INCONSISTENT. (Konclude does this with per-alternative task forks +
        // `clashedBacktracking`; see the `OrBranchPoint` KONCLUDE-PORT-NOTE.)
        let progress = super::bridge_progress_enabled();
        // KM_BRIDGE_MAX_DRIVES: per-call drive cap — on overrun raise a STOP
        // (an UNKNOWN verdict; callers defer). A single pathological search
        // must never wedge a classify run.
        let max_drives: u64 = super::bridge_max_drives();
        let mut drives: u64 = 0;
        let mut refused_blocks: (Vec<(Cint64, Cint64)>, u32) = (Vec::new(), 0);
        self.nodes_with_refused_block.clear();
        self.ddb_root_cancelled = false;
        self.empty_alternative_witness_stop = false;
        // cpp 783: `mOptBackendExpansionReuse =
        //     satCalcTask->getProcessingDataBox()->isBackendIndividualLateReuseExpansionActivated();`
        // The bridge has no CTask spine, so the per-task derivation happens at the
        // drive entry instead. Re-deriving (rather than latching) matters because one
        // `CompletionTaskHandleAlgorithm` is reused across probes: a probe whose fresh
        // databox never saw a reusable association must not inherit the arming from
        // the previous one. `get_up_to_date_individual_by_id` (u36) sets both the
        // databox flag and this option when it first queues an individual, exactly as
        // cpp 22766-22770 does.
        self.opt_backend_expansion_reuse = calc_alg_context
            .processing_data_box()
            .is_backend_individual_late_reuse_expansion_activated();
        loop {
            if drives >= max_drives {
                calc_alg_context.raise_stop(false);
                return false;
            }
            // u29 withheld a root cancellation that a driver-run operand
            // probe may justify (`stop_on_unknown_empty_alternative_witness`):
            // STOP here, at the same drive boundary as the deadline below, so
            // the driver can probe the operands and rerun the job. A STOP is
            // an UNKNOWN verdict.
            if self.empty_alternative_witness_stop {
                self.empty_alternative_witness_stop = false;
                calc_alg_context.raise_stop(false);
                return false;
            }
            // Per-probe wall-clock deadline (see `drive_deadline`): a STOP is
            // an UNKNOWN verdict — the caller DEFERS; never fold into (un)sat.
            if let Some(deadline) = self.drive_deadline {
                if std::time::Instant::now() >= deadline {
                    calc_alg_context.raise_stop(false);
                    return false;
                }
            }
            let task_slice_paused = self.run_saturation_loop(calc_alg_context);
            // Konclude publishes both completion-cache handlers whenever
            // `handleTask` returns, including a scheduler pause and a clashing
            // branch. The bridge drives the task without the CTask scheduler,
            // so `run_saturation_loop` exposes the same 80-rule task boundary
            // and we commit before either resuming or handling the branch
            // result.
            self.commit_cache_messages(calc_alg_context);
            if task_slice_paused {
                continue;
            }
            drives += 1;
            if progress && drives % 4096 == 0 {
                eprintln!(
                    "PROGRESS drives={drives} backtracks={} nodes={} inserts={} bp_depth={} ddb_jumps={} ddb_pops={} ddb_fallbacks={} ddb_marks={} ddb_line_fails={}",
                    self.or_backtrack_count,
                    calc_alg_context.process_context().node_count(),
                    self.stat_con_des_insertion_count,
                    self.or_branch_stack.len(),
                    self.ddb_jump_count,
                    self.ddb_jump_pop_total,
                    self.ddb_fallback_count,
                    self.ddb_mark_count,
                    self.ddb_line_init_fail_count,
                );
                eprintln!(
                    "PROGRESS-DDB already_marked={} refuted_discards={}",
                    self.ddb_already_marked_count, self.ddb_refuted_discard_count
                );
            }
            if !calc_alg_context.has_pending_signal()
                && !self.defer_or_branching
                && self.ht_refuse_invalid_blocks(&mut refused_blocks, calc_alg_context)
                && !calc_alg_context.has_pending_signal()
            {
                continue;
            }
            // Another branch, or the end of this search.
            refused_blocks = (Vec::new(), 0);
            if !calc_alg_context.has_pending_signal() {
                // fixpoint reached, no clash ⇒ consistent / complete.
                if self.conf_cache_oriented_or_ordering {
                    let successful_disjuncts: Vec<(ConceptId, ConceptId, bool)> = self
                        .or_branch_stack
                        .iter()
                        .filter_map(|branch| branch.current_disjunct_learning_key())
                        .collect();
                    for key in successful_disjuncts {
                        let statistics = self.or_branch_learning_stats.entry(key).or_default();
                        statistics.expanded += 1;
                        statistics.satisfiable += 1;
                    }
                }
                if super::automat_closure_audit_enabled() {
                    self.ht_automat_closure_audit(calc_alg_context);
                }
                if super::graph_dump_enabled() {
                    self.ht_graph_dump("fixpoint", calc_alg_context);
                }
                if super::super::bridge::ht_cert_dir().is_some() {
                    let replay = std::sync::Arc::clone(&self.native_nominal_backend_replay);
                    super::super::bridge::ht_cert_write_fixpoint(calc_alg_context, &replay);
                }
                #[cfg(debug_assertions)]
                if !self.defer_or_branching && !self.completeness_poisoned {
                    self.debug_assert_native_backend_no_phantom_nominals(calc_alg_context);
                    self.debug_assert_fixpoint_queue_and_self_invariants(calc_alg_context);
                    if !self.native_nominal_backend_replay.is_empty() {
                        self.debug_assert_native_backend_fixpoint_invariants(calc_alg_context);
                    }
                }
                return true;
            }
            match calc_alg_context.pending_signal() {
                CalcSignal::Clash(clash) => {
                    if super::bridge_search_log_enabled() {
                        let mut parts: Vec<String> = Vec::new();
                        let mut it = clash;
                        let mut n = 0;
                        while it.is_some() && n < 3 {
                            let cd = calc_alg_context.process_context().clash_desc(it);
                            if let super::super::process::descriptor::ClashDescriptorKind::Concept {
                                concept_descriptor,
                                individual_node,
                            } = cd.kind
                            {
                                if concept_descriptor.is_some() {
                                    let pc = calc_alg_context.process_context();
                                    let des = pc.con_desc(concept_descriptor);
                                    let tag = calc_alg_context
                                        .ontology_arenas()
                                        .concept(des.get_concept())
                                        .get_concept_tag();
                                    let nid = if individual_node.is_some() {
                                        pc.node(individual_node).individual_node_id()
                                    } else {
                                        -1
                                    };
                                    parts.push(format!(
                                        "{}{}@n{}",
                                        if des.is_negated() { "¬" } else { "" },
                                        tag,
                                        nid
                                    ));
                                }
                            }
                            it = cd.next;
                            n += 1;
                        }
                        let m = format!("clash {}", parts.join(" "));
                        self.ht_search_log(&m);
                    }
                    if self.conf_dependency_backjumping && self.unrestored_advance_count == 0 {
                        // Dependency-directed backjumping: run the ported
                        // `clashedBacktracking` (u29) — it walks the clash's
                        // dependency closure and marks the responsible
                        // non-deterministic track points clashed (propagating
                        // through decisions whose every sibling is clashed).
                        //
                        // LEFTOVER POISONING GUARD: once ANY advance skipped
                        // its snapshot restore (`unrestored_advance_count`),
                        // labels can carry a failed alternative's leftovers
                        // whose descriptors reference STALE alternative track
                        // points. The u29 ANALYSIS itself — not just the stack
                        // walk — is then unsound: a later clash's dependency
                        // closure can carry BOTH alternatives of one decision
                        // (the leftover's tp plus the live alternative's tp),
                        // the all-siblings-refuted propagation reads that as a
                        // fully refuted decision, and the collected closure
                        // degenerates to root-level facts ⇒ wrong ROOT-CANCEL
                        // (measured: ore_ont_12653 ddmin 5-axiom oracle,
                        // AlternativePath ⊑ PathOfLength2 — alt-1's disjunct
                        // survived an unrestored advance after the alternative
                        // created successor nodes; alt-2's ⊥-chain then held
                        // connections to tp#54 AND tp#55 of the same Or).
                        // Konclude cannot reach this state (branch tasks fork
                        // the complete graph), so the faithful in-process
                        // continuation is the validated plain chronological
                        // backtracking. COW epochs (`KM_HT_COW`) restore
                        // completely and never trip this guard.
                        self.clashed_backtracking(clash, calc_alg_context);
                        if self.ddb_root_cancelled {
                            // The clash traced to branching level 0: independent
                            // of every open alternative ⇒ INCONSISTENT.
                            self.ht_dump_final_clash(clash, "ddb-root-cancel", calc_alg_context);
                            #[cfg(debug_assertions)]
                            self.debug_assert_native_backend_no_phantom_nominals(calc_alg_context);
                            return false;
                        }
                        if self.try_backtrack_or_branch_ddb(clash, calc_alg_context) {
                            continue;
                        }
                        self.ht_dump_final_clash(clash, "ddb-exhausted", calc_alg_context);
                        #[cfg(debug_assertions)]
                        self.debug_assert_native_backend_no_phantom_nominals(calc_alg_context);
                        return false;
                    }
                    if self.try_backtrack_or_branch(calc_alg_context) {
                        // advanced to the next alternative (signal cleared); re-drive.
                        continue;
                    }
                    // no open branch point with a remaining alternative ⇒ the clash is
                    // unrecoverable: the completion graph is INCONSISTENT.
                    self.ht_dump_final_clash(clash, "chrono-exhausted", calc_alg_context);
                    #[cfg(debug_assertions)]
                    self.debug_assert_native_backend_no_phantom_nominals(calc_alg_context);
                    return false;
                }
                // a stop is the C++ `CCalculationStopProcessingException` (task forked
                // / completed elsewhere); not consistent on this drive.
                CalcSignal::Stop { .. } => return false,
                CalcSignal::Continue => return true,
            }
        }
    }

    /// The in-process disjunction backtrack. Pops branch points whose alternatives
    /// are all exhausted, then — if any open branch remains — restores to the topmost
    /// one, clears the pending clash, advances to its next unexplored disjunct, adds
    /// it to the individual, and re-seeds the node onto the immediately-processing
    /// queue so the drive picks it up again. Returns true if it advanced a branch,
    /// false if no branch with a remaining alternative exists (the clash is genuine).
    ///
    /// KONCLUDE-PORT-NOTE[branching]: this is a CHRONOLOGICAL backtrack — it relies on
    /// the failed alternative having committed no graph mutation that needs undoing,
    /// which holds when the disjunct clashes at insert-time (`A` added while `¬A`
    /// present: the polarity clash fires in `insert_concept_get_clash_resolved`
    /// BEFORE the concept enters the label set, so the set is unchanged). The faithful
    /// dependency-directed backjump (`clashedBacktracking`, u29) with full arena /
    /// databox watermark restore (the Arena `truncate_to` + db1 save/restore) is the
    /// documented gap — it needs the unported Unit 28/30 tracking-line records.
    /// Discard the topmost branch point: pop its stack entry, close its
    /// branch epoch (in-process COW — the complete-state rollback), restore
    /// the used branch tree node.
    /// Epoch/branch-stack alignment check (KM_BRIDGE_SEARCH_LOG active):
    /// the number of open branch epochs must equal the number of open
    /// branch points that OWN an epoch — a mismatch means some path pushed
    /// or popped an epoch without its branch point (the roll-back-too-far
    /// corruption).
    fn ht_check_epoch_alignment(
        &mut self,
        wher: &str,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        if !super::bridge_search_log_enabled() {
            return;
        }
        let owned = self
            .or_branch_stack
            .iter()
            .filter(|bp| bp.own_epoch)
            .count();
        let epochs = calc_alg_context.databox_epoch_stack.len();
        if owned != epochs {
            eprintln!(
                "SL EPOCH-MISALIGN at {wher}: owned_bps={owned} epochs={epochs} depth={}",
                self.or_branch_stack.len()
            );
        }
    }

    /// KM_BRIDGE_SEARCH_LOG=<N>: print the first N search events
    /// (advance/discard with bp kind + alternative index + node) — diff a
    /// failing mode's log against a passing mode's to find the first
    /// divergence (the COW-restore hunt).
    pub(super) fn ht_search_log(&mut self, msg: &str) {
        let limit = super::bridge_search_log_limit();
        if self.search_log_count < limit {
            self.search_log_count += 1;
            eprintln!("SL {}", msg);
        }
    }

    /// KM_BRIDGE_DDB_TRACE=<N>: print the first N backtrack decisions of
    /// the DDB walk with a compact branch-stack picture (diagnostic only).
    fn ht_ddb_trace(
        &self,
        what: &str,
        target: Option<usize>,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        static COUNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let limit = super::bridge_ddb_trace_limit().unwrap_or(0).max(0) as u64;
        if limit == 0 || COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed) >= limit {
            return;
        }
        let pc = calc_alg_context.process_context();
        let mut parts: Vec<String> = Vec::new();
        for (i, bp) in self.or_branch_stack.iter().enumerate().rev().take(14) {
            let kind = match &bp.kind {
                BranchKind::Disjunction => "or",
                BranchKind::AtMostMerge(_) => "mg",
                BranchKind::AtMostQualify { .. } => "ch",
                BranchKind::BackendExpansionReuse(_) => "re",
            };
            let marks: String = bp
                .alt_track_points
                .iter()
                .map(|&tp| {
                    if tp.is_none() {
                        '?'
                    } else if pc.track_point(tp).is_clashed_or_irelevant_branch() {
                        'x'
                    } else {
                        '.'
                    }
                })
                .collect();
            let tag = if bp.branching_concept.is_some() {
                calc_alg_context
                    .ontology_arenas()
                    .concept(bp.branching_concept)
                    .get_concept_tag()
            } else {
                -1
            };
            parts.push(format!(
                "{i}:{kind}n{}c{}[{}/{} cur{} {marks}]",
                bp.node.index(),
                tag,
                bp.next_alt,
                bp.alternatives_len(),
                bp.current_track_alternative(),
            ));
        }
        eprintln!(
            "DDBT {what} target={target:?} depth={} {}",
            self.or_branch_stack.len(),
            parts.join(" ")
        );
    }

    /// A leaf job's clash that the analysis attributes to no open job
    /// decision (docs/HYBRID-CB-HT.md section 24). The leaf accepts an
    /// unsatisfiable job verdict only as a root cancellation (section 16), so
    /// the chronological fallback can end in nothing but a rejected verdict
    /// or a model found after enumerating job decisions the clash does not
    /// depend on; the job's fallback alternative (the unchanged job on the
    /// unchanged base) answers instead. Ending the job here changes no
    /// verdict: the caller reports an unsatisfiable outcome without root
    /// cancellation, which the leaf rejects. Konclude's class tasks do not
    /// enumerate their own decisions against a contradicted cached model
    /// either; they reactivate the cached individuals (section 16).
    fn ht_leaf_job_ends_on_unattributed_clash(&mut self) -> bool {
        if !self.leaf_job_unattributed_clash_ends_job || self.ddb_root_cancelled {
            return false;
        }
        self.leaf_job_unattributed_clash_count += 1;
        true
    }

    fn discard_topmost_or_branch(
        &mut self,
        clashed_alternative: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let bp = self
            .or_branch_stack
            .pop()
            .expect("caller checked non-empty");
        if self.conf_cache_oriented_or_ordering && matches!(&bp.kind, BranchKind::Disjunction) {
            if let Some(key) = bp.current_disjunct_learning_key() {
                let statistics = self.or_branch_learning_stats.entry(key).or_default();
                statistics.expanded += 1;
                if clashed_alternative {
                    statistics.clashed += 1;
                }
            }
        }
        {
            let kind = match &bp.kind {
                BranchKind::Disjunction => "or",
                BranchKind::AtMostMerge(_) => "merge",
                BranchKind::AtMostQualify { .. } => "choose",
                BranchKind::BackendExpansionReuse(_) => "reuse",
            };
            let m = format!(
                "discard {} node={} next_alt={}/{} depth={}",
                kind,
                bp.node.index(),
                bp.next_alt,
                bp.alternatives_len(),
                self.or_branch_stack.len()
            );
            self.ht_search_log(&m);
        }
        if bp.own_epoch {
            calc_alg_context.pop_branch_epoch();
            self.native_rule_last_det_scan_inserts = u64::MAX;
            self.native_rule_last_det_scan_edges = usize::MAX;
        } else {
            // No COW: nodes created since the push belong to REFUTED
            // alternatives and linger in the arena as phantoms — record the
            // interval so the singleton scan skips them.
            let now = calc_alg_context.process_context().node_count();
            if now > bp.node_count_at_push && !self.singleton_concepts.is_empty() {
                self.phantom_node_intervals
                    .push((bp.node_count_at_push, now));
            }
        }
        calc_alg_context.base.used_branch_tree_node = bp.parent_used_branch_node;
        self.pending_singleton_concepts.clear();
        self.or_backtrack_count += 1;
        self.ht_check_epoch_alignment("discard", calc_alg_context);
    }

    fn try_backtrack_or_branch(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // discard branch points whose every alternative has already clashed.
        while let Some(bp) = self.or_branch_stack.last() {
            if bp.next_alt < bp.alternatives_len() {
                break;
            }
            self.discard_topmost_or_branch(true, calc_alg_context);
        }
        if self.or_branch_stack.is_empty() {
            return false;
        }
        self.advance_topmost_or_branch(calc_alg_context);
        true
    }

    /// The dependency-directed backtrack (`conf_dependency_backjumping`): the
    /// caller has already run `clashedBacktracking` (u29), which marked every
    /// non-deterministic track point the clash depends on as clashed
    /// (`is_clashed_or_irelevant_branch`), propagating through decisions whose
    /// every sibling alternative is clashed. The stack walk then:
    ///
    /// - POPS a branch point whose current alternative's track point is NOT
    ///   marked — the clash does not depend on that choice, so the clash
    ///   recurs under every one of its alternatives; enumerating them is
    ///   futile (the backjump — this is what collapses 541's 2^56 space).
    ///   Sound because the tracked-clash line analyses the DEEPEST branching
    ///   level first (`getBranchingLevelTag() == mBranchingLevel` bucketing):
    ///   an unmarked branch point above the analysis stop is not in the
    ///   clash's dependency closure.
    /// - ADVANCES the topmost marked branch point with a remaining
    ///   alternative.
    /// - DISCARDS a CLOSED decision (EVERY alternative's track point marked, so
    ///   every alternative carries its own stored refutation — Konclude's
    ///   `hasOtherOpenedDependencyTrackingPoints() == false`) together with the
    ///   subtree stacked above it, then re-runs.
    /// - FALLS BACK to the chronological backtrack when the topmost marked
    ///   branch point has no alternative left but is NOT closed (some
    ///   alternative was advanced past without being refuted). Discarding on
    ///   that positional test is the unsound `conf_ddb_refuted_discard` escape
    ///   (default OFF, diagnostic; see the soundness note at its branch).
    ///
    /// SAFETY NET: when the analysis marked NO branch point that still has a
    /// remaining alternative (e.g. it stopped early on a track point already
    /// marked by an earlier clash epoch — possible because the in-process
    /// label-snapshot restore cannot undo multi-node leakage the way
    /// Konclude's per-task copy-on-write does), the walk does NOT declare
    /// inconsistency: it falls back to the chronological backtrack. DDB is
    /// therefore purely a pruner — a wrong UNSAT verdict cannot come from the
    /// marking, only from exhausting alternatives (modulo the pop-unmarked
    /// skip, which is justified per-clash by the level-ordering argument).
    pub(super) fn try_backtrack_or_branch_ddb(
        &mut self,
        clash: super::super::process::ClashDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // Leftover guard: once ANY advance skipped its snapshot restore the
        // labels may carry branch-dependent leftovers whose descriptors
        // reference STALE track points — a clash involving them does not
        // satisfy the level-ordering argument, so the pop-unmarked skip could
        // discard live alternatives (measured: ore_ont_12653 under DDB grew 4
        // spurious subsumptions). Chronological fallback owns the search then;
        // the root-level cancellation stays in force (leftovers cannot appear
        // in a branching-level-0 closure — their tags are > 0).
        if self.unrestored_advance_count > 0 {
            return self.try_backtrack_or_branch(calc_alg_context);
        }
        // KM_HT_DDB_NO_SKIP (diagnostic): keep the u29 marking + root-cancel
        // machinery but never let marks drive the stack walk — pure
        // chronological backtracking. Splits the wrong-UNSAT blame between
        // the mark-driven discard/advance (spurious becomes budget-STOP) and
        // the cancel propagation itself (spurious persists).
        if super::ht_ddb_no_skip_enabled() {
            return self.try_backtrack_or_branch(calc_alg_context);
        }
        // Scan (no mutation) from the top for the first branch point whose
        // CURRENT alternative the analysis marked clashed. Two cases:
        // - it still has an unexplored alternative → backjump and ADVANCE it;
        // - it has no alternative left → DISCARD through it when the decision is
        //   CLOSED (all alternatives marked); otherwise chronological fallback.
        //   Discarding on mere positional exhaustion would also cure the
        //   measured thrash (ore_ont_12653 PathOfLength3: already_marked ==
        //   fallbacks == ~100% of 2.9M backtracks against one exhausted
        //   mid-stack mark) but is UNSOUND in KM — see the soundness note at
        //   that branch; it needs the default-OFF `conf_ddb_refuted_discard`.
        let mut target: Option<(usize, bool)> = None;
        for i in (0..self.or_branch_stack.len()).rev() {
            let bp = &self.or_branch_stack[i];
            let cur_tp = bp
                .alt_track_points
                .get(bp.current_track_alternative())
                .copied()
                .unwrap_or(TrackPointId::NONE);
            let refuted = cur_tp.is_some()
                && calc_alg_context
                    .process_context()
                    .track_point(cur_tp)
                    .is_clashed_or_irelevant_branch();
            if refuted {
                target = Some((i, bp.next_alt < bp.alternatives_len()));
                break;
            }
        }
        let Some((target, has_remaining)) = target else {
            // No marked branch point — do NOT trust the analysis for an UNSAT
            // verdict; chronological fallback.
            if self.ht_leaf_job_ends_on_unattributed_clash() {
                return false;
            }
            self.ddb_fallback_count += 1;
            self.ht_ddb_trace("fallback-nomark", None, calc_alg_context);
            self.ht_dump_final_clash(clash, "fallback-nomark", calc_alg_context);
            return self.try_backtrack_or_branch(calc_alg_context);
        };
        if !has_remaining {
            // THE SAFE ESCAPE — a CLOSED decision, not a positionally exhausted
            // one. Every alternative of the target has its OWN track point
            // marked `is_clashed_or_irelevant_branch()`, i.e. every alternative
            // was individually refuted by a clash analysis that stored its cause
            // (u29 `set_clashes(..., true)`, cpp 7228). That is exactly
            // Konclude's `hasOtherOpenedDependencyTrackingPoints() == false`
            // (CNonDeterministicDependencyNode.cpp 186–196) evaluated on the
            // search stack, so the decision is refuted under the CURRENT outer
            // context — no assignment extending it, at this decision or at any
            // branch point stacked above it, can succeed. Discard the decision
            // with that subtree and re-run the walk on what is left.
            //
            // What makes this justified where the positional test below is not:
            // it never infers a refutation from `next_alt`. Marks on a
            // stack-resident decision are all w.r.t. the current outer context
            // (advancing an outer branch point discards every inner branch point,
            // and the disjunction is re-processed into FRESH track points), and
            // the analysis that sets them is already gated on
            // `unrestored_advance_count == 0` above. It is also strictly weaker
            // than the backjump leg further down, which discards branch points
            // that still HAVE untried alternatives on the level-ordering
            // argument.
            //
            // No new verdict channel: if the discard empties the branch stack the
            // caller reports UNSAT, which is precisely "every alternative of the
            // outermost decision carries a stored refutation" — Konclude's
            // closed-root case, and the same conclusion the chronological
            // fallback reaches by popping the same exhausted stack.
            let fully_refuted = {
                let bp = &self.or_branch_stack[target];
                let alternatives = bp.alternatives_len();
                alternatives > 0
                    && bp.alt_track_points.len() >= alternatives
                    && bp.alt_track_points[..alternatives].iter().all(|&tp| {
                        tp.is_some()
                            && calc_alg_context
                                .process_context()
                                .track_point(tp)
                                .is_clashed_or_irelevant_branch()
                    })
            };
            if fully_refuted {
                self.ddb_closed_decision_discard_count += 1;
                while self.or_branch_stack.len() > target {
                    let clashed_alternative = self.or_branch_stack.len() == target + 1;
                    self.discard_topmost_or_branch(clashed_alternative, calc_alg_context);
                }
                if self.or_branch_stack.is_empty() {
                    return false;
                }
                // Bounded recursion: each level discarded at least one branch
                // point, so the depth is at most the branch-stack length.
                return self.try_backtrack_or_branch_ddb(clash, calc_alg_context);
            }
            // REFUTED AND EXHAUSTED. Discarding the decision together with the
            // branch points stacked above it would collapse the stale-mark
            // thrash (ore_ont_12653 PathOfLength3 read-off: 120 s / 2.9 M
            // backtracks → 10.5 s; ore_ont_9540's sole failing subject has the
            // same fingerprint — 4.01 M backtracks / 2.90 M drives pinned to a
            // 23–26 branch-depth band over a 390–399-node graph, against
            // Konclude's 919 nondeterministic forks). It stays DEFAULT OFF
            // because the assumption it needs is FALSE in KM:
            //
            //   "an alternative was advanced past only because the current
            //    context refuted it"
            //
            // The chronological fallback (`try_backtrack_or_branch`, taken on
            // every analysis that finds no usable mark — measured at ~100 % of
            // the 12653 backtracks) advances the TOPMOST branch point for a
            // clash that need not depend on it, and the `pop unmarked` leg
            // below abandons branch points with untried alternatives. So
            // `next_alt == alternatives_len()` is a position, NOT a refutation
            // record for every alternative, and the subtree above a
            // position-exhausted decision may still contain models. Konclude is
            // entitled to the same escape only because it HAS the records: each
            // sibling carries its own stored clash set
            // (`setClashes(...,true)`, cpp 7228), `cancellationTask(branchAccTask)`
            // (cpp 7088) kills the refuted branch's accumulating task so its
            // queued siblings are never scheduled, and the
            // `!hasOtherOpenedDependencyTrackingPoints` arm (cpp 7287–7333)
            // closes the dependency node only after collecting those sets. The
            // safe KM equivalent is therefore a CLOSURE-JUSTIFIED jump (see the
            // u29 witness test and `ddb_root_cancel_withheld_count`), not this
            // positional discard. Measured cost of shipping it anyway: 12
            // spurious `PathOfLength3 ⊑ X` on ore_ont_12653.
            //
            // `conf_ddb_refuted_discard` (`KM_HT_DDB_REFUTED_DISCARD`, off
            // unless that env var is set) keeps the escape reachable for the
            // diagnosis and for its selftest. There is
            // deliberately no inverse switch — changing nothing gives the safe
            // path.
            if self.conf_ddb_refuted_discard {
                self.ddb_refuted_discard_count += 1;
                while self.or_branch_stack.len() > target {
                    let clashed_alternative = self.or_branch_stack.len() == target + 1;
                    self.discard_topmost_or_branch(clashed_alternative, calc_alg_context);
                }
                if self.or_branch_stack.is_empty() {
                    return false;
                }
                // Bounded recursion: each level discarded at least one branch
                // point, so the depth is at most the branch-stack length.
                return self.try_backtrack_or_branch_ddb(clash, calc_alg_context);
            }
            // DEFAULT: chronological fallback (sound; thrashy on stale marks).
            self.ddb_fallback_count += 1;
            self.ht_ddb_trace("fallback-notclosed", Some(target), calc_alg_context);
            return self.try_backtrack_or_branch(calc_alg_context);
        };
        self.ddb_jump_count += 1;
        self.ht_ddb_trace("jump", Some(target), calc_alg_context);
        self.ddb_jump_pop_total += (self.or_branch_stack.len() - 1 - target) as u64;
        // KM_BRIDGE_DUMP_CLASH: record every branch point this backjump is
        // about to discard while it STILL has unexplored alternatives (task
        // #12). Sound backjumping needs the driving clash to be independent
        // of those choices; the discarded-with-remaining branch point whose
        // choice the (wrong) verdict-deciding closure should have depended on
        // fingers the rule path that under-tracked its premises.
        if super::bridge_dump_clash_enabled() && self.ddb_discard_dump_lines < 4000 {
            let clash_line = {
                let pc = calc_alg_context.process_context();
                let onto = calc_alg_context.ontology_arenas();
                let mut parts: Vec<String> = Vec::new();
                let mut it = clash;
                let mut n = 0;
                while it.is_some() && n < 3 {
                    let cd = pc.clash_desc(it);
                    if let super::super::process::descriptor::ClashDescriptorKind::Concept {
                        concept_descriptor,
                        individual_node,
                    } = cd.kind
                    {
                        if concept_descriptor.is_some() {
                            let des = pc.con_desc(concept_descriptor);
                            let tag = onto.concept(des.get_concept()).get_concept_tag();
                            let nid = if individual_node.is_some() {
                                pc.node(individual_node).individual_node_id()
                            } else {
                                -1
                            };
                            parts.push(format!(
                                "{}{}@n{}",
                                if des.is_negated() { "¬" } else { "" },
                                tag,
                                nid
                            ));
                        }
                    }
                    it = cd.next;
                    n += 1;
                }
                parts.join(" ")
            };
            let mut printed_live = false;
            for i in (target + 1)..self.or_branch_stack.len() {
                if self.ddb_discard_dump_lines >= 4000 {
                    break;
                }
                let (has_remaining, cur_tp, kind, node, next_alt, alts) = {
                    let bp = &self.or_branch_stack[i];
                    (
                        bp.next_alt < bp.alternatives_len(),
                        bp.alt_track_points
                            .get(bp.current_track_alternative())
                            .copied()
                            .unwrap_or(TrackPointId::NONE),
                        match &bp.kind {
                            BranchKind::Disjunction => "or",
                            BranchKind::AtMostMerge(_) => "merge",
                            BranchKind::AtMostQualify { .. } => "choose",
                            BranchKind::BackendExpansionReuse(_) => "reuse",
                        },
                        bp.node.index(),
                        bp.next_alt,
                        bp.alternatives_len(),
                    )
                };
                if !has_remaining {
                    continue;
                }
                let marked = cur_tp.is_some()
                    && calc_alg_context
                        .process_context()
                        .track_point(cur_tp)
                        .is_clashed_or_irelevant_branch();
                self.ddb_discard_dump_lines += 1;
                printed_live = true;
                eprintln!(
                    "DDB-DISCARD-LIVE walk#{} bp[{}/{}→{}] {} node={} alt={}/{} cur_tp={:?} marked={} clash: {}",
                    self.ddb_jump_count,
                    i,
                    self.or_branch_stack.len(),
                    target,
                    kind,
                    node,
                    next_alt,
                    alts,
                    cur_tp,
                    marked,
                    clash_line
                );
            }
            // For the first few live-discarding walks additionally dump the
            // driving clash's dependency chains: if the discarded decisions'
            // cur_tp indices are unreachable from the clash, the rule that
            // derived the clashing concept lost the taint.
            if printed_live
                && self.ddb_walk_chain_dumps < 6
                && super::bridge_dump_dep_chain_enabled()
            {
                self.ddb_walk_chain_dumps += 1;
                eprintln!("DEP-CHAIN for walk#{}:", self.ddb_jump_count);
                self.ht_dump_dep_chains(clash, calc_alg_context);
            }
        }
        // The backjump: discard everything above the target. Unmarked branch
        // points there are not in the clash's dependency closure (the tracked
        // line analyses the deepest branching level first), so the clash
        // recurs under every one of their alternatives; marked-but-exhausted
        // ones were propagated through by u29 when their last sibling clashed.
        while self.or_branch_stack.len() > target + 1 {
            self.discard_topmost_or_branch(false, calc_alg_context);
        }
        self.advance_topmost_or_branch(calc_alg_context);
        true
    }

    /// Shared advance: clear the pending clash, restore the topmost branch
    /// point's snapshots, re-seed its node, and add its next unexplored
    /// alternative (under the alternative's own non-deterministic track point
    /// when DDB minted them, else under the disjunction's track point).
    fn advance_topmost_or_branch(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.or_backtrack_count += 1;
        if self.conf_cache_oriented_or_ordering {
            if let Some(branch) = self.or_branch_stack.last() {
                if let Some(key) = branch.current_disjunct_learning_key() {
                    let statistics = self.or_branch_learning_stats.entry(key).or_default();
                    statistics.expanded += 1;
                    statistics.clashed += 1;
                }
            }
        }
        {
            let m = self
                .or_branch_stack
                .last()
                .map(|bp| {
                    let kind = match &bp.kind {
                        BranchKind::Disjunction => "or",
                        BranchKind::AtMostMerge(_) => "merge",
                        BranchKind::AtMostQualify { .. } => "choose",
                        BranchKind::BackendExpansionReuse(_) => "reuse",
                    };
                    format!(
                        "advance {} node={} to_alt={}/{} depth={}",
                        kind,
                        bp.node.index(),
                        bp.next_alt,
                        bp.alternatives_len(),
                        self.or_branch_stack.len()
                    )
                })
                .unwrap_or_default();
            self.ht_search_log(&m);
        }

        // In-process COW: close the FAILED alternative's epoch (complete
        // graph rollback to the pre-alternative state) and open a fresh one
        // for the next alternative — the in-process equivalent of killing the
        // clashed branch task and starting its sibling from the parent's
        // copy-on-write databox. Keyed on the branch point's OWN epoch flag:
        // at-most merge branch points carry an epoch even when the global COW
        // mode is off (a merge is not undoable by the label snapshot).
        let topmost_own_epoch = self
            .or_branch_stack
            .last()
            .map(|bp| bp.own_epoch)
            .unwrap_or(false);
        if topmost_own_epoch {
            calc_alg_context.pop_branch_epoch();
            calc_alg_context.push_branch_epoch();
            self.native_rule_last_det_scan_inserts = u64::MAX;
            self.native_rule_last_det_scan_edges = usize::MAX;
        } else if !self.singleton_concepts.is_empty() {
            // No COW: the FAILED alternative's created nodes linger as
            // phantoms (see `phantom_node_intervals`) — record them before
            // the next alternative starts appending.
            let at_push = self
                .or_branch_stack
                .last()
                .map(|bp| bp.node_count_at_push)
                .unwrap_or(usize::MAX);
            let now = calc_alg_context.process_context().node_count();
            if now > at_push {
                self.phantom_node_intervals.push((at_push, now));
            }
        }

        // the clash is being recovered from — clear it (the C++ catch consumes the
        // exception, then `clashedBacktracking` re-drives the chosen branch).
        calc_alg_context.clear_pending_signal();
        // The clash aborted the processing of the then-current node. Konclude
        // runs the next alternative as a fresh task whose context has no
        // current node; the in-process restore rolls the graph back but not
        // this pointer. A stale current node makes
        // `add_individual_to_processing_queue_based_on_processing_concepts`
        // treat that node as "being processed" and skip queueing it, so
        // concepts the next alternative adds to it (e.g. through a merge) were
        // never processed and the drive ended on an incomplete graph
        // (fuzz case 1002: a merged root's `some t.A6` never expanded).
        calc_alg_context.base.set_current_individual_node(NodeId::NONE);
        self.pending_singleton_concepts.clear();

        self.ht_check_epoch_alignment("advance", calc_alg_context);
        // KM_BRIDGE_SEARCH_LOG: post-restore label of the advanced node — the
        // per-event state diff for the COW-restore hunt (memory cont-12).
        if super::bridge_search_log_enabled() {
            if let Some(bp) = self.or_branch_stack.last() {
                let node = bp.node;
                let pc = calc_alg_context.process_context();
                let ls = pc.node(node).use_reapply_con_label_set;
                let mut tags: Vec<String> = Vec::new();
                if ls.is_some() {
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
                    tags = v
                        .into_iter()
                        .map(|(t, n)| format!("{}{}", if n { "-" } else { "" }, t))
                        .collect();
                }
                let m = format!("  label node={} [{}]", node.index(), tags.join(","));
                self.ht_search_log(&m);
            }
        }

        // At-most merge branch point: the next alternative MERGES a different
        // successor pair (`mergeMergingIndividualNodesPairwise` sibling task).
        // The epoch pop above restored the exact push-time state, so the pair's
        // node ids are valid again.
        if matches!(
            self.or_branch_stack.last().map(|bp| &bp.kind),
            Some(BranchKind::AtMostMerge(_))
        ) {
            self.advance_atmost_merge_alternative(calc_alg_context);
            return;
        }
        // Choose branch point: the second alternative qualifies the successor
        // POSITIVELY (the `qualNeg = false` sibling task).
        if matches!(
            self.or_branch_stack.last().map(|bp| &bp.kind),
            Some(BranchKind::AtMostQualify { .. })
        ) {
            self.advance_atmost_qualify_alternative(calc_alg_context);
            return;
        }
        // Backend-expansion reuse branch point: the second alternative DISCARDS the
        // recorded model and lets the ordinary expansion run
        // (`prepareBackendIndividualPrioritizedReuseExpansion`'s `i == 1` task). The
        // epoch pop above already rolled back every merge / concept / link /
        // distinction the replayed model installed, together with the reuse
        // dependency track point on the node's backend-sync data.
        if matches!(
            self.or_branch_stack.last().map(|bp| &bp.kind),
            Some(BranchKind::BackendExpansionReuse(_))
        ) {
            self.advance_backend_expansion_reuse_alternative(calc_alg_context);
            return;
        }

        // advance the topmost open branch to its next unexplored alternative.
        let (node, target, op_negated, dep_track_point, node_count_at_push, sem_branch) = {
            let bp = self.or_branch_stack.last_mut().expect("checked non-empty");
            let alternative = bp.alternative_order[bp.next_alt];
            let link = bp.disjuncts[alternative];
            let alt_tp = bp.alt_track_points.get(alternative).copied();
            // Semantic branching (`executeORBranching` non-pos operands): the
            // new alternative also asserts the NEGATION of every previously
            // refuted alternative (`addOpNegated = !posOperand ^ isNegated ^
            // negate`), so a sibling subtree cannot re-explore a failed
            // disjunct. Sound: alternative `i` is only advanced past when the
            // context refuted it. Konclude default: atomic-only
            // (`AtomicSemanticBranching`, no extra rule work).
            let sem_branch: Vec<NegLink<ConceptId>> =
                if self.conf_semantic_branching || self.conf_atomic_semantic_branching {
                    bp.disjuncts[..alternative]
                        .iter()
                        .map(|l| NegLink {
                            target: l.target,
                            negated: !(l.negated ^ bp.negate),
                        })
                        .collect()
                } else {
                    Vec::new()
                };
            bp.current_alt = alternative;
            bp.next_alt += 1;
            (
                bp.node,
                link.target,
                link.negated ^ bp.negate,
                alt_tp
                    .filter(|tp| tp.is_some())
                    .unwrap_or(bp.dep_track_point),
                bp.node_count_at_push,
                sem_branch,
            )
        };
        // DDB: the new alternative's branch node becomes the used branch tree
        // node (nested disjunctions under it nest one branching level deeper).
        if dep_track_point.is_some()
            && self
                .or_branch_stack
                .last()
                .map(|bp| !bp.alt_track_points.is_empty())
                .unwrap_or(false)
        {
            calc_alg_context.base.used_branch_tree_node = calc_alg_context
                .process_context()
                .track_point(dep_track_point)
                .get_branch_node();
        }

        // SOUND-BACKTRACK: restore `node`'s label set to the pre-disjunction
        // snapshot, undoing the just-failed alternative's derivations, so the next
        // alternative is tried on the clean state. Guarded on `node_count`: if the
        // failed alternative created a successor node, the single-node snapshot
        // cannot restore the graph (that needs the full task-fork restore), so we
        // leave the chronological behaviour unchanged for that case (no regression).
        // Under in-process COW the epoch rollback already restored the
        // complete state — the single-node snapshot is redundant (and empty).
        let restored = topmost_own_epoch
            || calc_alg_context.process_context().node_count() == node_count_at_push;
        if !restored {
            self.unrestored_advance_count += 1;
            // PLAIN-MODE COMPLETENESS POISON — the precise trigger: an
            // UNRESTORED advance tombstones the failed alternative's created
            // nodes as PHANTOMS, including successors a DETERMINISTIC ∃
            // created while the branch merely happened to be open (measured
            // on ore_ont_9635, ddmin to 4 axioms: the r-successor carrying
            // `∀r⁻.D` was phantomized by an unrelated TOP-EM's advance; the
            // per-pass requeue skips phantoms and the ∃ is not requeued —
            // successor-creating ops cannot be, see
            // `requeue_all_node_labels` — so the domain consequence D(root)
            // was silently lost and the probe found a spurious model that
            // even violates the ∃ obligation). RESTORED advances stay
            // trustworthy: no phantoms arise and cross-node losses re-derive
            // through the per-pass requeue of live nodes. The flag poisons
            // SAT/read-off verdicts only (drivers DEFER); a clash (UNSAT)
            // remains sound — losing derivations can only lose clashes.
            self.completeness_poisoned = true;
        }
        if !topmost_own_epoch && restored {
            let (label_snapshot, queue_snapshot) = {
                let bp = self.or_branch_stack.last().expect("checked non-empty");
                (
                    bp.node_label_snapshot.clone(),
                    bp.node_queue_snapshot.clone(),
                )
            };
            let ls_id = calc_alg_context
                .process_context_mut()
                .node_reapply_concept_label_set(node);
            *calc_alg_context.process_context_mut().label_set_mut(ls_id) = label_snapshot;
            // Restore the coupled processing-queue snapshot (see `OrBranchPoint`):
            // trigger descriptors consumed by the failed alternative re-appear, so
            // reapply registrations wiped by the label restore are re-derived.
            let q_id = calc_alg_context
                .process_context_mut()
                .node_concept_processing_queue(node, true);
            *calc_alg_context
                .process_context_mut()
                .concept_proc_queue_mut(q_id) = queue_snapshot;
        }

        // re-seed the node onto the immediately-processing queue so
        // `take_next_process_individual` (Probe 2) returns it on the next drive.
        let iq = calc_alg_context.get_individual_immediately_processing_queue(true);
        calc_alg_context
            .process_context_mut()
            .indi_unsorted_proc_queue_mut(iq)
            .insert_indiviudal_process_node(node);

        // addConceptToIndividual(nextOperand, opNegated, node, depTrackPoint, …) — the
        // `executeORBranching` per-alternative add. May itself raise a clash (the
        // alternative also contradicts the label set), which the outer loop catches
        // and backtracks again.
        // The alternative's own adds are SAME-node by definition — mark the
        // node current for the cross-node bookkeeping.
        calc_alg_context.base.current_indi_node = node;
        let mut node_m: NodeId = node;
        let _target: ConceptId = target;
        self.add_concept_to_individual(
            target,
            op_negated,
            &mut node_m,
            dep_track_point,
            true,
            true,
            calc_alg_context,
        );
        // Semantic-branching additions (under the SAME alternative track
        // point, exactly `executeORBranching`'s addingConceptLinker). Stop on
        // a raised clash — the outer loop backtracks again.
        //
        // ONLY when the snapshot restore actually executed: Konclude adds
        // these in a FORKED task (pre-branch state by construction). When the
        // failed alternative created successor nodes the single-node snapshot
        // cannot restore the graph and the label keeps the failed
        // alternative's derivations — adding ¬d_i on top of leftover d_i
        // derivations manufactures false clashes (measured: 12653 collapsed
        // to unsat-everything, spurious=120). Without the restore, skip the
        // negations entirely (the plain chronological add is the validated
        // behaviour there).
        if restored {
            for l in sem_branch {
                if calc_alg_context.has_pending_signal() {
                    break;
                }
                if self.conf_semantic_branching
                    || self.is_concept_addition_atomaric(l.target, l.negated, calc_alg_context)
                {
                    let mut n = node_m;
                    self.add_concept_to_individual(
                        l.target,
                        l.negated,
                        &mut n,
                        dep_track_point,
                        true,
                        true,
                        calc_alg_context,
                    );
                }
            }
        }

        // Unsat-cache probe after this alternative's disjunct (+ semantic
        // negations) land — the same cpp 16908 branched-disjunct probe the
        // OR push runs for the first alternative (u03). Pending-gated:
        // `raise_clash` overwrites the signal.
        if !calc_alg_context.has_pending_signal() {
            self.test_individual_node_unsatisfiable_cached(node_m, calc_alg_context);
        }
    }

    /// Advance the topmost (at-most merge) branch point to its next merge-pair
    /// alternative: perform the pair's merge under the alternative's track
    /// point, relocate the counted parent's links, re-seed the parent, and
    /// re-check the at-most bound (which may push a nested merge branch point
    /// or raise the genuine at-most clash). The caller has already rolled the
    /// epoch back to the push-time state and cleared the pending signal.
    ///
    /// This is the in-process realisation of one sibling
    /// `createMergeBranchingTask` of `mergeMergingIndividualNodesPairwise`
    /// (cpp 15044–15093); the bound RE-CHECK stands in for Konclude's
    /// reapplication-driven re-fire of the at-most concept (cpp 15001–15005).
    fn advance_atmost_merge_alternative(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let (
            parent,
            into,
            from,
            alt_tp,
            dep_track_point,
            role,
            concept_linker,
            negate,
            cardinality,
            con_des,
            rest,
            nn_decision,
            candidate,
            refuted,
        ) = {
            let bp = self
                .or_branch_stack
                .last_mut()
                .expect("caller checked topmost");
            let BranchKind::AtMostMerge(m) = &bp.kind else {
                unreachable!("caller checked kind")
            };
            let (into, from) = m.pairs[bp.next_alt];
            let candidate = m.candidate;
            // The partners of the alternatives before this one.
            let refuted: Vec<NodeId> = if candidate.is_some() {
                m.pairs[..bp.next_alt]
                    .iter()
                    .map(|&(a, b)| if a == candidate { b } else { a })
                    .collect()
            } else {
                Vec::new()
            };
            let alt_tp = bp
                .alt_track_points
                .get(bp.next_alt)
                .copied()
                .filter(|tp| tp.is_some());
            bp.next_alt += 1;
            (
                m.parent,
                into,
                from,
                alt_tp,
                bp.dep_track_point,
                m.role,
                m.concept_linker.clone(),
                m.negate,
                m.cardinality,
                m.con_des,
                m.rest,
                m.nn_decision,
                candidate,
                refuted,
            )
        };
        // DDB: the alternative's branch node becomes the used branch tree node
        // (decisions nested under this merge nest one branching level deeper).
        let add_tp = if let Some(tp) = alt_tp {
            calc_alg_context.base.used_branch_tree_node = calc_alg_context
                .process_context()
                .track_point(tp)
                .get_branch_node();
            tp
        } else {
            dep_track_point
        };
        if super::bridge_watch_merge_enabled() {
            eprintln!(
                "ATMOST-MERGE-ALT parent=n{} merge n{} -> n{}",
                parent.index(),
                from.index(),
                into.index()
            );
        }
        if nn_decision {
            self.ht_nn_set_base_track_point(parent, con_des, negate, add_tp, calc_alg_context);
        }
        for partner in refuted {
            let (mut source, mut destination) = (candidate, partner);
            self.create_individuals_distinct_pair(&mut source, &mut destination, add_tp, calc_alg_context);
        }
        if into.is_none() && candidate.is_some() {
            // The candidate merges with none of its partners: the
            // inequalities above are the whole alternative.
        } else if into.is_none() {
            // The NN-rule's new-representative alternative
            // (docs/HYBRID-CB-HT.md section 24).
            self.ht_nn_make_representative(parent, from, role, &concept_linker, con_des, negate, add_tp, calc_alg_context);
        } else {
            self.merge_individual_node_into(into, from, add_tp, calc_alg_context);
            if !calc_alg_context.has_pending_signal() {
                self.ht_relocate_incoming_links(parent, from, into, add_tp, calc_alg_context);
            }
        }
        // re-seed the counted parent so the drive picks it up again.
        let iq = calc_alg_context.get_individual_immediately_processing_queue(true);
        calc_alg_context
            .process_context_mut()
            .indi_unsorted_proc_queue_mut(iq)
            .insert_indiviudal_process_node(parent);
        // bound re-check on the merged graph (the reapplication re-fire).
        // With a branching-merging rest, resume from its candidate lists
        // (the epoch pop before this advance journal-restored the rest to
        // its push-time state); without one, the legacy full re-gather.
        if !calc_alg_context.has_pending_signal() {
            let mut parent_m = parent;
            if rest.is_some() {
                self.ht_atmost_qualify_merge_rest(
                    &mut parent_m,
                    role,
                    &concept_linker,
                    negate,
                    cardinality,
                    dep_track_point,
                    con_des,
                    rest,
                    calc_alg_context,
                );
            } else {
                self.ht_apply_atmost_merge(
                    &mut parent_m,
                    role,
                    &concept_linker,
                    negate,
                    cardinality,
                    dep_track_point,
                    con_des,
                    calc_alg_context,
                );
            }
            self.ht_rearm_atmost_reapplication(parent_m, role, con_des, rest, dep_track_point, calc_alg_context);
        }
    }

    /// Re-install the at-most rule's reapplication (cpp 15001-15005,
    /// `installReapplication`) at the start of a later alternative of one of
    /// its branch points. `apply_atmost_rule` installs it after the merge
    /// call, i.e. inside the epoch of the first alternative; the epoch pop
    /// before an advance removes it. Konclude's branch children copy the
    /// parent's data box only when they start, after the parent has
    /// installed it, so every alternative sees it. Without it a link that a
    /// later alternative installs at the counted parent never re-fires the
    /// bound (docs/HYBRID-CB-HT.md section 18.3).
    fn ht_rearm_atmost_reapplication(
        &mut self,
        parent: NodeId,
        role: super::super::model::RoleId,
        con_des: super::super::process::ConDescId,
        rest: super::super::process::RestrictionSpecId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if calc_alg_context.has_pending_signal() || parent.is_none() || con_des.is_none() {
            return;
        }
        if super::atmost_rearm_disabled() {
            return;
        }
        // A registration that predates the branch's epoch survived the pop;
        // a second copy would only repeat every bound re-check.
        let restriction = if rest.is_some() { rest.raw } else { super::super::model::substrate::INVALID };
        if calc_alg_context.process_context().node_role_static_reapply_contains(
            parent,
            role,
            con_des,
            restriction,
        ) {
            return;
        }
        if rest.is_some() {
            self.add_concept_to_reapply_queue_role_restricted_static(
                con_des,
                role,
                parent,
                rest.raw,
                dep_track_point,
                calc_alg_context,
            );
        } else {
            self.add_concept_to_reapply_queue_role(
                con_des,
                role,
                parent,
                true,
                dep_track_point,
                calc_alg_context,
            );
        }
    }

    /// Advance the topmost (backend-expansion-reuse) branch point to its second
    /// alternative: DISCARD the recorded backend model and let the ordinary
    /// expansion run (`prepareBackendIndividualPrioritizedReuseExpansion`'s
    /// `i == 1` forked task, cpp 24977-24990). The caller has already rolled the
    /// epoch back — undoing the replayed merges / concepts / links / distinctions
    /// AND the reuse dependency track point on the backend-sync data — and cleared
    /// the pending signal.
    fn advance_backend_expansion_reuse_alternative(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let indi_node = {
            let bp = self
                .or_branch_stack
                .last_mut()
                .expect("caller checked topmost");
            let BranchKind::BackendExpansionReuse(reuse) = &bp.kind else {
                unreachable!("caller checked kind")
            };
            let indi_node = reuse.indi_node;
            let alt_tp = bp
                .alt_track_points
                .get(bp.next_alt)
                .copied()
                .filter(|tp| tp.is_some());
            bp.next_alt += 1;
            if let Some(tp) = alt_tp {
                calc_alg_context.base.used_branch_tree_node = calc_alg_context
                    .process_context()
                    .track_point(tp)
                    .get_branch_node();
            }
            indi_node
        };
        self.enter_backend_expansion_reuse_discard_alternative(indi_node, calc_alg_context);
    }

    /// Advance the topmost (choose) branch point to its second alternative:
    /// qualify the successor POSITIVELY (each operand added with its own
    /// polarity — Konclude's `addConceptsToIndividual(conceptOpLinkerIt, false,
    /// …)` in the `qualNeg = false` sibling of `qualifyMergingIndividualNodes`,
    /// cpp 15787), re-seed successor + parent, and re-fire the at-most bound
    /// check (the successor is now a merge candidate). The caller has already
    /// rolled the epoch back and cleared the pending signal.
    fn advance_atmost_qualify_alternative(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let (
            succ,
            alt_tp,
            dep_track_point,
            parent,
            role,
            concept_linker,
            negate,
            cardinality,
            con_des,
            rest,
        ) = {
            let bp = self
                .or_branch_stack
                .last_mut()
                .expect("caller checked topmost");
            let BranchKind::AtMostQualify { succ, atmost } = &bp.kind else {
                unreachable!("caller checked kind")
            };
            let alt_tp = bp
                .alt_track_points
                .get(bp.next_alt)
                .copied()
                .filter(|tp| tp.is_some());
            bp.next_alt += 1;
            (
                *succ,
                alt_tp,
                bp.dep_track_point,
                atmost.parent,
                atmost.role,
                atmost.concept_linker.clone(),
                atmost.negate,
                atmost.cardinality,
                atmost.con_des,
                atmost.rest,
            )
        };
        let add_tp = if let Some(tp) = alt_tp {
            calc_alg_context.base.used_branch_tree_node = calc_alg_context
                .process_context()
                .track_point(tp)
                .get_branch_node();
            tp
        } else {
            dep_track_point
        };
        if super::bridge_watch_merge_enabled() {
            eprintln!(
                "ATMOST-QUALIFY-ALT parent=n{} succ=n{} qualNeg=false",
                parent.index(),
                succ.index()
            );
        }
        // qualify positively: each operand with its OWN polarity (qualNeg=false).
        for nl in &concept_linker {
            if calc_alg_context.has_pending_signal() {
                break;
            }
            let mut s = succ;
            self.add_concept_to_individual(
                nl.target,
                nl.negated,
                &mut s,
                add_tp,
                true,
                true,
                calc_alg_context,
            );
        }
        // re-seed the qualified successor and the counted parent.
        let iq = calc_alg_context.get_individual_immediately_processing_queue(true);
        calc_alg_context
            .process_context_mut()
            .indi_unsorted_proc_queue_mut(iq)
            .insert_indiviudal_process_node(succ);
        let iq2 = calc_alg_context.get_individual_immediately_processing_queue(true);
        calc_alg_context
            .process_context_mut()
            .indi_unsorted_proc_queue_mut(iq2)
            .insert_indiviudal_process_node(parent);
        // the at-most re-fire (the successor now counts).
        if !calc_alg_context.has_pending_signal() {
            let mut parent_m = parent;
            if rest.is_some() {
                // the positively-qualified successor is now a COUNTED merge
                // candidate: move it into the rest's candidate list before the
                // re-check (Konclude cpp 15774–15780, the `!qualNeg` fork's
                // moved candidate). The epoch pop before this advance restored
                // the rest to its push-time state, where the successor had
                // just been cut from the both-qualify list.
                if let Some(&(qlink, _)) = self
                    .ht_role_successor_links(parent, role, calc_alg_context)
                    .iter()
                    .find(|&&(_, n)| n == succ)
                {
                    let linker = {
                        let mut l = super::super::process::stubs::BranchingMergingIndividualNodeCandidateLinker::new();
                        l.init_branching_merging_individual_node_candidate(succ, qlink);
                        calc_alg_context
                            .process_context_mut()
                            .alloc_branching_merging_candidate_linker(l)
                    };
                    self.ht_with_atmost_rest(rest, calc_alg_context, |_alg, r, ctx| {
                        r.add_merging_candidate_node_linker(linker, ctx.process_context_mut());
                    });
                }
                self.ht_atmost_qualify_merge_rest(
                    &mut parent_m,
                    role,
                    &concept_linker,
                    negate,
                    cardinality,
                    dep_track_point,
                    con_des,
                    rest,
                    calc_alg_context,
                );
            } else {
                self.ht_apply_atmost_merge(
                    &mut parent_m,
                    role,
                    &concept_linker,
                    negate,
                    cardinality,
                    dep_track_point,
                    con_des,
                    calc_alg_context,
                );
            }
            self.ht_rearm_atmost_reapplication(parent_m, role, con_des, rest, dep_track_point, calc_alg_context);
        }
    }

    /// Re-queue every live node's PROPAGATION-class label concepts for
    /// reprocessing — the plain-mode COMPLETENESS REPAIR the probe drivers
    /// run once per re-drive pass. The single-node advance restore cannot
    /// undo/replay consequences that CROSSED nodes during a failed
    /// alternative: a consumed ∀/∀⁻/role-trigger application never re-fires
    /// on its own in the sibling world, so a deterministic consequence can
    /// silently go missing and a later clash-free fixpoint is NOT a model
    /// (measured on ore_ont_9635, ddmin to 4 axioms: the domain consequence
    /// `D(root)` arrived via the successor-create reapply cascade while the
    /// unrelated TOP-EM `Q_7∨Q_8` was open; the D/¬D clash chronologically
    /// advanced that innocent decision and the probe found a spurious
    /// model — an incomplete classification). Re-queuing at every PASS (not
    /// every advance — measured prohibitive: heavy-backtracking suite tests
    /// went from ms to minutes) makes the drivers' insertion-stable fixpoint
    /// break certify closure under the cross-node propagation rules.
    ///
    /// ONLY label-IDEMPOTENT operator classes are requeued: `CCALL` (∀
    /// re-application over edges — re-adds are `contained`) and the
    /// unfolding class `CCIMPL`/`CCSUB`/`CCAND`/TOP (label-containment
    /// checked). Successor-GENERATING concepts (`CCSOME`/`CCATLEAST`) are
    /// EXCLUDED — a fresh process descriptor loses the processed state, so
    /// requeuing them re-creates successors every pass (measured: node
    /// blowup wedged the build host). Their consequences need no repair:
    /// created successors are never rolled back by the single-node restore.
    /// `CCOR`/`CCATMOST` are excluded likewise (branch/merge points — the
    /// existing branch discipline owns them; nodes keep their chosen
    /// disjuncts). Skips phantom nodes, merged-away nodes, and nodes
    /// without a materialised label. Konclude needs none of this — task
    /// forks restore the complete graph.
    pub(crate) fn requeue_all_node_labels(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        use super::super::model::op;
        use super::super::process::descriptor::{ConceptProcessDescriptor, ConceptProcessPriority};
        let mut work: Vec<(NodeId, Vec<ConDescId>)> = Vec::new();
        {
            let ctx = calc_alg_context.process_context();
            let onto = calc_alg_context.ontology_arenas();
            let n = ctx.node_count();
            for i in 0..n {
                if self
                    .phantom_node_intervals
                    .iter()
                    .any(|&(a, b)| i >= a && i < b)
                {
                    continue;
                }
                let node_id: NodeId = Id::new(i as Cint64);
                let nd = ctx.node(node_id);
                if nd.has_merged_into_individual_node_id() {
                    continue;
                }
                let label = nd.reapply_con_label_set;
                if label.is_none() {
                    continue;
                }
                let entries: Vec<ConDescId> = ctx
                    .label_set(label)
                    .concept_des_dep_map
                    .values()
                    .filter(|d| {
                        if d.concept_descriptor.is_none() {
                            return false;
                        }
                        let cd = ctx.con_desc(d.concept_descriptor);
                        let oc = onto.concept(cd.get_concept()).get_operator_code();
                        let neg = cd.is_negated();
                        // idempotent propagation/unfold classes only; a
                        // NEGATED CCSOME is a ∀ (and vice versa) — classify
                        // by the EFFECTIVE rule.
                        match oc {
                            op::CCALL => !neg,
                            op::CCSOME => neg,
                            op::CCIMPL | op::CCSUB => true,
                            op::CCAND => !neg,
                            op::CCOR => neg,
                            _ => false,
                        }
                    })
                    .map(|d| d.concept_descriptor)
                    .collect();
                if !entries.is_empty() {
                    work.push((node_id, entries));
                }
            }
        }
        if work.is_empty() {
            return;
        }
        let iq = calc_alg_context.get_individual_immediately_processing_queue(true);
        for (m, entries) in work {
            let queue = calc_alg_context
                .process_context_mut()
                .node_concept_processing_queue(m, true);
            for cd in entries {
                let tp = calc_alg_context
                    .process_context()
                    .con_desc(cd)
                    .dep_track_point;
                let mut cpd_val = ConceptProcessDescriptor::new();
                cpd_val.concept_des = cd;
                cpd_val.priority =
                    ConceptProcessPriority::new(DETERMINISTIC_PROCESS_PRIORITY as f64);
                cpd_val.dep_track_point = tp;
                let cpd = calc_alg_context
                    .process_context_mut()
                    .alloc_con_proc_desc(cpd_val);
                ConceptProcessingQueue::insert_concept_process_descriptor(
                    queue,
                    cpd,
                    calc_alg_context.process_context_mut(),
                );
            }
            calc_alg_context
                .process_context_mut()
                .indi_unsorted_proc_queue_mut(iq)
                .insert_indiviudal_process_node(m);
        }
    }

    /// The deterministic completion main loop (`handleTask` inner loop, cpp
    /// 1112-1236), factored out of [`Self::run_completion_on`] so the outer search
    /// loop can re-enter it after a disjunction backtrack. Drives until the
    /// completion graph is saturated OR a rule raises a pending clash/stop signal
    /// (which it leaves set for the caller to inspect); it does not itself decide
    /// the verdict. Returns `true` only when the synchronous bridge has reached
    /// Konclude's 80-rule scheduler verification boundary and requeued the current
    /// individual for the next task slice.
    fn run_saturation_loop(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context.has_pending_signal() {
            return false;
        }
        // KONCLUDE-PORT-NOTE[W16-successor-drain]: hard iteration cap — a safety net so a
        // regression that generates successors without a terminating guard (blocking is a
        // later wave) cannot HANG the build host. Set far above any real test workload; in
        // normal operation it is never reached. On overrun we raise a stop (the drive ends
        // "not consistent" rather than silently claiming consistency).
        // `KM_HT_MAX_DRIVE_ITERATIONS` raises the cap for measurement; an
        // overrun still stops the drive, so the value never changes an answer.
        let max_drive_iterations: u64 = super::max_drive_iterations();
        let progress = super::bridge_progress_enabled();
        let mut drive_iters: u64 = 0;
        // CCalculationTableauCompletionTaskHandleAlgorithm.cpp 1117-1118.
        // The C++ task scheduler tests for a yield after this many applied
        // rules. KPSet classification keeps several tests in flight, so these
        // yields are also the cache-publication boundary. The bridge has no
        // CTask owner and therefore resumes the requeued node synchronously.
        self.process_rule_to_task_processing_verification_count = super::task_slice_rules();
        self.remain_process_rule_to_task_processing_verification =
            self.process_rule_to_task_processing_verification_count;
        let cache_task_slicing = calc_alg_context
            .base
            .used_sat_exp_cache_handler_state
            .is_some()
            || calc_alg_context
                .base
                .used_sat_node_exp_cache_handler_state
                .is_some();
        macro_rules! drive_progress {
            () => {
                if progress && drive_iters % 1_000_000 == 0 {
                    eprintln!(
                        "PROGRESS-SAT iters={drive_iters} nodes={} inserts={}",
                        calc_alg_context.process_context().node_count(),
                        self.stat_con_des_insertion_count,
                    );
                }
            };
        }
        let mut indi_proc_node: NodeId = self.take_next_process_individual(calc_alg_context);
        if calc_alg_context.has_pending_signal() {
            return false;
        }
        while indi_proc_node.is_some() {
            // The currently processed individual — rule firings during this
            // iteration that insert into a DIFFERENT node are cross-node
            // writes (see `record_cross_branch_write`).
            calc_alg_context.base.current_indi_node = indi_proc_node;
            drive_iters += 1;
            drive_progress!();
            // Per-probe wall-clock deadline also applies WITHIN a drive: a
            // single saturation drive can run millions of rule firings (and
            // under COW journaling, tens of GB) before returning to the outer
            // drive loop's check.
            if drive_iters % 4096 == 0 {
                if let Some(deadline) = self.drive_deadline {
                    if std::time::Instant::now() >= deadline {
                        calc_alg_context.raise_stop(false);
                        return false;
                    }
                }
            }
            if drive_iters > max_drive_iterations {
                calc_alg_context.raise_stop(false);
                return false;
            }
            let initialized = self.individual_node_initializing(indi_proc_node, calc_alg_context);
            if progress && drive_iters % 1_000_000 == 0 {
                let queue = calc_alg_context.process_context_mut().node_concept_processing_queue(indi_proc_node, false);
                let next = if queue.is_some() { ConceptProcessingQueue::get_next_concept_process_priority(queue, calc_alg_context.process_context_mut()).map(|p| p.get_priority()) } else { None };
                eprintln!("PROGRESS-SAT-QUEUE node_index={} present={} next={next:?}", indi_proc_node.index(), queue.is_some());
                let node = calc_alg_context.process_context().node(indi_proc_node);
                eprintln!("PROGRESS-SAT-NODE id={} queue={:?} initialized={} priority={} flags={}",
                    node.individual_node_id(), self.indi_node_from_queue_type, initialized,
                    self.min_concept_processing_priority_level, node.processing_restriction_flags());
            }
            if calc_alg_context.has_pending_signal() {
                return false;
            }
            if !initialized {
                // No `individual_node_conclusion` follows, so nothing puts the
                // node back into a queue. While it is still recorded as the
                // node in processing, `add_individual_to_processing_queue`
                // relies on that and drops the request.
                calc_alg_context
                    .base
                    .set_current_individual_node(NodeId::NONE);
            }
            if initialized {
                let mut continue_processing_individual =
                    self.continue_individual_processing(indi_proc_node, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return false;
                }
                while continue_processing_individual {
                    drive_iters += 1;
                    drive_progress!();
                    if drive_iters > max_drive_iterations {
                        calc_alg_context.raise_stop(false);
                        return false;
                    }
                    // CConceptProcessingQueue* conProcQueue = indiProcNode->getConceptProcessingQueue(true);
                    let con_proc_queue: ConceptProcessingQueueId = calc_alg_context
                        .process_context_mut()
                        .node_concept_processing_queue(indi_proc_node, true);
                    // conProcDes = conProcQueue->takeNextConceptDescriptorProcess();
                    let con_proc_des = ConceptProcessingQueue::take_next_concept_descriptor_process(
                        con_proc_queue,
                        calc_alg_context.process_context_mut(),
                    );

                    self.current_rec_proc_depth = 0;
                    self.applied_total_rule_count += 1;

                    // tableauRuleProcessing → tableauRuleChoice → apply_*_rule engine.
                    continue_processing_individual = self.tableau_rule_processing(
                        indi_proc_node,
                        con_proc_des,
                        calc_alg_context,
                    );
                    // The clash/stop a rule may raise unwinds HERE (the C++ throw from
                    // inside tableauRuleProcessing), before the reinsert/continue branch.
                    if calc_alg_context.has_pending_signal() {
                        return false;
                    }

                    if continue_processing_individual {
                        continue_processing_individual =
                            self.continue_individual_processing(indi_proc_node, calc_alg_context);
                        if calc_alg_context.has_pending_signal() {
                            return false;
                        }
                    } else {
                        self.add_concept_to_processing_queue_reinsert(
                            con_proc_des,
                            con_proc_queue,
                            indi_proc_node,
                            calc_alg_context,
                        );
                        if calc_alg_context.has_pending_signal() {
                            return false;
                        }
                    }

                    self.remain_process_rule_to_task_processing_verification -= 1;
                    if cache_task_slicing
                        && self.remain_process_rule_to_task_processing_verification <= 0
                    {
                        // Exact state transition from the C++ scheduler-pause
                        // branch (cpp 1245-1250): clear the current node and put
                        // it back on the processing queue before `handleTask`
                        // returns and publishes its pending cache messages.
                        calc_alg_context
                            .base
                            .set_current_individual_node(NodeId::NONE);
                        let requeued = self
                            .add_individual_to_processing_queue(indi_proc_node, calc_alg_context);
                        if calc_alg_context.has_pending_signal() {
                            return false;
                        }
                        // The queue refuses some nodes, for example an individual
                        // whose recorded links are still blocked. A pause here
                        // would lose the concepts that this node has not yet
                        // processed. Then go on, and pause after a later rule.
                        if requeued || !continue_processing_individual {
                            return true;
                        }
                        calc_alg_context
                            .base
                            .set_current_individual_node(indi_proc_node);
                    }
                }

                self.individual_node_conclusion(indi_proc_node, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return false;
                }
            }
            // Eagerly merge duplicate carriers of any value-singleton concept
            // inserted during the node's processing. Because value-singleton
            // carriers are ineligible for blocking (`PRF_VALUESINGLETONINDINODE`),
            // deferring their merges until queue emptiness would let a GCI
            // (`⊤ ⊑ DataHasValue` or `⊤ ⊑ ≥2` on a finite range) unfold an
            // unbounded chain of copies of the same data value.
            if !self.pending_singleton_concepts.is_empty() {
                calc_alg_context.base.current_indi_node = Id::NONE;
                self.ht_apply_pending_singleton_merges(calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return false;
                }
            }

            indi_proc_node = self.take_next_process_individual(calc_alg_context);
            if calc_alg_context.has_pending_signal() {
                return false;
            }
            // KM-BRIDGE singleton-concept merge & native DL-safe rules: at
            // candidate fixpoint (no next individual) run value-identity
            // merges and lazy DL-safe rule firing until neither produces new
            // work (or a clash/stop is raised). Looping while `indi_proc_node`
            // remains `NONE` ensures chained role-head rules whose edges carry
            // no TBox concept trigger still reach full fixpoint.
            while indi_proc_node.is_none() {
                let mut fired_any = false;
                if !self.singleton_concepts.is_empty() {
                    // Merges union labels ACROSS nodes — no single "current"
                    // individual; every write into a branch-holding node must
                    // count as cross-node.
                    calc_alg_context.base.current_indi_node = Id::NONE;
                    let merged = self.ht_apply_singleton_merges(calc_alg_context);
                    if calc_alg_context.has_pending_signal() {
                        return false;
                    }
                    if merged {
                        fired_any = true;
                        indi_proc_node = self.take_next_process_individual(calc_alg_context);
                        if calc_alg_context.has_pending_signal() {
                            return false;
                        }
                        if indi_proc_node.is_some() {
                            break;
                        }
                    }
                }
                if !self.native_dl_safe_rules.is_empty() {
                    let cur_inserts = self.stat_con_des_insertion_count as u64;
                    let cur_edges = calc_alg_context.process_context().edges().len();
                    let already_clean = self.or_branch_stack.is_empty()
                        && cur_inserts == self.native_rule_last_det_scan_inserts
                        && cur_edges == self.native_rule_last_det_scan_edges
                        && !self.native_rule_last_scan_had_undecided_diff;
                    if !already_clean {
                        calc_alg_context.base.current_indi_node = Id::NONE;
                        let fired = self.ht_apply_native_dl_safe_rules(true, calc_alg_context);
                        if calc_alg_context.has_pending_signal() {
                            return false;
                        }
                        if fired {
                            fired_any = true;
                            indi_proc_node = self.take_next_process_individual(calc_alg_context);
                            if calc_alg_context.has_pending_signal() {
                                return false;
                            }
                            if indi_proc_node.is_some() {
                                break;
                            }
                        }
                    }
                }
                if !fired_any {
                    break;
                }
            }
        }
        false
    }

    /// KM_BRIDGE_DUMP_CLASH: print the FINAL (verdict-deciding) clash's
    /// descriptor chain — concept tags, polarity, node ids — the ground truth
    /// for spurious-unsat hunts (which concepts on which nodes actually
    /// contradicted, and via which backtrack outcome).
    fn ht_dump_final_clash(
        &mut self,
        clash: super::super::process::ClashDescId,
        how: &str,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if !super::bridge_dump_clash_enabled()
            || self.ddb_analysis_dumps >= super::bridge_dump_clash_limit()
        {
            return;
        }
        self.ddb_analysis_dumps += 1;
        let ctx = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let mut it = clash;
        let mut parts: Vec<String> = Vec::new();
        let mut n = 0;
        let onto_concepts = onto.concept_count() as usize;
        while it.is_some() && n < 16 {
            if it.index() >= ctx.clash_desc_count() {
                parts.push(format!("clash(rolled-back:{:?})", it));
                break;
            }
            let cd = ctx.clash_desc(it);
            match cd.kind {
                super::super::process::descriptor::ClashDescriptorKind::Concept {
                    concept_descriptor,
                    individual_node,
                } => {
                    if concept_descriptor.is_some()
                        && concept_descriptor.index() < ctx.con_desc_count()
                    {
                        let des = ctx.con_desc(concept_descriptor);
                        let con = des.get_concept();
                        let tag = if con.is_some() && con.index() < onto_concepts {
                            onto.concept(con).get_concept_tag()
                        } else {
                            -1
                        };
                        let node_id = if individual_node.is_some()
                            && individual_node.index() < ctx.node_count()
                        {
                            ctx.node(individual_node).individual_node_id()
                        } else {
                            -1
                        };
                        // provenance: the descriptor's own dependency track
                        // point and its branch node's branching level — a
                        // level-0 tp on a branch-dependent concept is the
                        // wrong-root-cancel smoking gun.
                        let des_tp = des.get_dependency_track_point();
                        let lvl = if des_tp.is_some()
                            && des_tp.index() < ctx.track_point_count()
                        {
                            let bn = ctx.track_point(des_tp).get_branch_node();
                            if bn.is_some() && bn.index() < ctx.branch_node_count() {
                                ctx.branch_node(bn).get_branching_level()
                            } else {
                                -1
                            }
                        } else {
                            -2
                        };
                        parts.push(format!(
                            "{}{}@n{}[tp={:?} lvl={}]",
                            if des.is_negated() { "¬" } else { "" },
                            tag,
                            node_id,
                            des_tp,
                            lvl
                        ));
                    } else if concept_descriptor.is_some() {
                        parts.push(format!("concept(rolled-back:{:?})", concept_descriptor));
                    } else {
                        parts.push("concept(NONE)".into());
                    }
                }
                _ => parts.push(format!("{:?}-kind", cd.dep_track_point)),
            }
            it = cd.next;
            n += 1;
        }
        eprintln!(
            "FINAL-CLASH[{how}] backtracks={} bp_depth={}: {}",
            self.or_backtrack_count,
            self.or_branch_stack.len(),
            parts.join(" ")
        );
        // KM_BRIDGE_DUMP_DEP_CHAIN: additionally walk each clash descriptor's
        // dependency graph (tp → dep node → prev/additional tps) so a taint
        // loss (a branch-dependent derivation whose chain bottoms out at tag 0
        // without passing a non-deterministic node) is visible directly.
        if super::bridge_dump_dep_chain_enabled() {
            self.ht_dump_dep_chains(clash, calc_alg_context);
        }
    }

    /// KM_BRIDGE_DUMP_DEP_CHAIN body: walk each clash descriptor's dependency
    /// graph (tp → dep node → prev/additional tps). Shared by the final-clash
    /// dump and the per-walk DDB-DISCARD-LIVE dump — for a walk that discards
    /// live branch points, the chain shows whether the discarded decisions'
    /// non-deterministic track points are reachable from the clash at all
    /// (absent ⇒ the rule that derived the clashing concept lost the taint).
    fn ht_dump_dep_chains(
        &mut self,
        clash: super::super::process::ClashDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let ctx = calc_alg_context.process_context();
        let mut it2 = clash;
        let mut n2 = 0;
        while it2.is_some() && n2 < 4 {
            if it2.index() >= ctx.clash_desc_count() {
                eprintln!("DEP-CHAIN[{n2}] (rolled-back:{:?})", it2);
                break;
            }
            let (des_tp, kind_str) = {
                let cd = ctx.clash_desc(it2);
                match cd.kind {
                    super::super::process::descriptor::ClashDescriptorKind::Concept {
                        concept_descriptor,
                        ..
                    } if concept_descriptor.is_some()
                        && concept_descriptor.index() < ctx.con_desc_count() =>
                    {
                        (
                            ctx.con_desc(concept_descriptor)
                                .get_dependency_track_point(),
                            "concept",
                        )
                    }
                    _ => (cd.dep_track_point, "other"),
                }
            };
            eprintln!("DEP-CHAIN[{n2}] ({kind_str}):");
            let mut stack: Vec<(TrackPointId, usize)> = vec![(des_tp, 1)];
            let mut seen: crate::fxhash::FxHashSet<usize> = Default::default();
            let mut lines = 0;
            while let Some((t, d)) = stack.pop() {
                if lines > 64 || d > 14 {
                    continue;
                }
                if t.is_none() {
                    // A NONE child edge — for a Connection this means the
                    // trigger's descriptor carried NO dependency track point
                    // at fire time (the taint-loss signature).
                    lines += 1;
                    eprintln!("{:indent$}(NONE prev)", "", indent = d * 2);
                    continue;
                }
                if t.index() >= ctx.track_point_count() {
                    lines += 1;
                    eprintln!("{:indent$}(rolled-back tp#{})", "", t.index(), indent = d * 2);
                    continue;
                }
                if !seen.insert(t.index()) {
                    lines += 1;
                    eprintln!("{:indent$}(dup tp#{})", "", t.index(), indent = d * 2);
                    continue;
                }
                lines += 1;
                let tpr = ctx.track_point(t);
                let dn = tpr.dependency_node();
                if dn.is_none() || dn.index() >= ctx.dep_node_count() {
                    eprintln!(
                        "{:indent$}tp#{} tag={} ({})",
                        "",
                        t.index(),
                        tpr.process_tag,
                        if dn.is_none() { "BASE" } else { "ROLLED-BACK" },
                        indent = d * 2
                    );
                    continue;
                }
                let node = ctx.dep_node(dn);
                let base = node.base();
                eprintln!(
                    "{:indent$}tp#{} tag={} node={:?} nondet={}",
                    "",
                    t.index(),
                    tpr.process_tag,
                    node.kind(),
                    node.kind().is_non_deterministic(),
                    indent = d * 2
                );
                stack.push((base.dep_track_point, d + 1));
                let mut al = base.additional_after;
                while al.is_some() && al.index() < ctx.dep_link_count() {
                    stack.push((ctx.dep_link(al).dep_track_point, d + 1));
                    al = ctx.dep_link(al).next;
                }
            }
            it2 = ctx.clash_desc(it2).next;
            n2 += 1;
        }
    }

    /// Reconstruct the first two live carriers in node order, with their
    /// original dependencies. Rebuild after each merge; retain nothing across
    /// rollback. The index changes lookup cost, not merge order or provenance.
    pub(super) fn singleton_first_carriers(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>> {
        self.singleton_carriers_with_limit(calc_alg_context, 2)
    }

    fn singleton_tag_bitmap(
        carriers: &crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>>,
    ) -> Option<(Cint64, Vec<u64>)> {
        carriers.keys().min().copied().zip(carriers.keys().max().copied())
            .and_then(|(first, last)| {
                let span = usize::try_from(last.checked_sub(first)?.checked_add(1)?).ok()?;
                if span > 1_048_576 { return None; }
                let mut bits = vec![0u64; span.div_ceil(64)];
                for &tag in carriers.keys() {
                    let offset = (tag - first) as usize;
                    bits[offset / 64] |= 1 << (offset % 64);
                }
                Some((first, bits))
            })
    }

    fn singleton_label_ref_counts(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<u32> {
        use super::super::process::satellites::{AdditionalDesDepMapRef, AdditionalMapSlot};
        let ctx = calc_alg_context.process_context();
        let mut counts = vec![0u32; ctx.label_set_count()];
        for i in 0..ctx.node_count() {
            if self.phantom_node_intervals.iter().any(|&(a, b)| i >= a && i < b) { continue; }
            let node = ctx.node(NodeId::new(i as Cint64));
            if node.has_merged_into_individual_node_id()
                || node.has_purged_blocked_processing_restriction_flags()
            {
                continue;
            }
            let label = node.reapply_con_label_set;
            if label.is_none() { continue; }
            if let Some(slot) = counts.get_mut(label.index()) {
                *slot = slot.saturating_add(1);
            }
            let mut next = match &ctx.label_set(label).additional_concept_des_dep_map {
                AdditionalDesDepMapRef::Shared(alias) => Some(*alias),
                _ => None,
            };
            while let Some(alias) = next {
                if let Some(slot) = counts.get_mut(alias.label_set.index()) {
                    *slot = slot.saturating_add(1);
                }
                next = match alias.which {
                    AdditionalMapSlot::Main => None,
                    AdditionalMapSlot::Additional => {
                        match &ctx.label_set(alias.label_set).additional_concept_des_dep_map {
                            AdditionalDesDepMapRef::Shared(alias) => Some(*alias),
                            _ => None,
                        }
                    }
                };
            }
        }
        counts
    }

    fn adjust_singleton_label_ref_counts(
        ctx: &super::super::process::context::ProcessContext,
        label: super::super::process::LabelSetId,
        counts: &mut Vec<u32>,
        increment: bool,
    ) {
        use super::super::process::satellites::{AdditionalDesDepMapRef, AdditionalMapSlot};
        if label.is_none() {
            return;
        }
        if increment && label.index() >= counts.len() {
            counts.resize(label.index() + 1, 0);
        }
        if let Some(slot) = counts.get_mut(label.index()) {
            *slot = if increment {
                slot.saturating_add(1)
            } else {
                slot.saturating_sub(1)
            };
        }
        let mut next = match &ctx.label_set(label).additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Shared(alias) => Some(*alias),
            _ => None,
        };
        while let Some(alias) = next {
            if increment && alias.label_set.index() >= counts.len() {
                counts.resize(alias.label_set.index() + 1, 0);
            }
            if let Some(slot) = counts.get_mut(alias.label_set.index()) {
                *slot = if increment {
                    slot.saturating_add(1)
                } else {
                    slot.saturating_sub(1)
                };
            }
            next = match alias.which {
                AdditionalMapSlot::Main => None,
                AdditionalMapSlot::Additional => {
                    match &ctx.label_set(alias.label_set).additional_concept_des_dep_map {
                        AdditionalDesDepMapRef::Shared(alias) => Some(*alias),
                        _ => None,
                    }
                }
            };
        }
    }

    fn singleton_carriers_with_limit(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
        max_per_tag: usize,
    ) -> crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>> {
        let ctx = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let mut carriers: crate::fxhash::FxHashMap<_, Vec<_>> = self.singleton_concepts.iter()
            .map(|&concept| (onto.concept(concept).get_concept_tag(), Vec::new())).collect();
        // Most visited labels are not literal singleton tags. An exact,
        // bounded bitmap rejects those misses before hashing. Sparse or
        // extreme tag ranges retain the original map-only lookup.
        let membership = Self::singleton_tag_bitmap(&carriers);
        for i in 0..ctx.node_count() {
            if self.phantom_node_intervals.iter().any(|&(a, b)| i >= a && i < b) { continue; }
            let node_id = NodeId::new(i as Cint64);
            let node = ctx.node(node_id);
            if node.has_merged_into_individual_node_id() || node.has_purged_blocked_processing_restriction_flags() { continue; }
            let label = node.reapply_con_label_set;
            if label.is_none() { continue; }
            // Label order cannot change the first two nodes for any tag:
            // nodes are visited in reference order and duplicate keys below
            // cannot insert the same node twice.
            ctx.label_set_visit_stored_descriptors(label, |tag, descriptor, additional| {
                if let Some((first, bits)) = &membership {
                    let Some(offset) = tag.checked_sub(*first).and_then(|n| usize::try_from(n).ok()) else { return; };
                    if bits.get(offset / 64).is_none_or(|word| word & (1 << (offset % 64)) == 0) {
                        return;
                    }
                }
                // Most singleton-labelled entries are negative. Their stored
                // descriptor suffices to reject them before either map lookup.
                // A positive additional entry is usable only when no local key
                // shadows it, exactly as get_concept_descriptor_by_tag_in_context.
                if descriptor.is_none() || ctx.con_desc(descriptor).is_negated() { return; }
                if additional && ctx.label_set(label).concept_des_dep_map.contains_key(&tag) { return; }
                if let Some(pair) = carriers.get_mut(&tag) {
                    if pair.len() < max_per_tag && pair.last().is_none_or(|&(last, _)| last != node_id) {
                        pair.push((node_id, ctx.con_desc(descriptor).get_dependency_track_point()));
                    }
                }
            });
        }
        carriers
    }

    pub fn build_retained_singleton_base(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<std::sync::Arc<RetainedSingletonBase>> {
        if self.singleton_concepts.is_empty() {
            return None;
        }
        let carriers = self.singleton_carriers_with_limit(calc_alg_context, 2);
        if carriers.values().any(|list| list.len() > 1) {
            return None;
        }
        let membership = Self::singleton_tag_bitmap(&carriers);
        let all_singleton_tags: crate::fxhash::FxHashSet<Cint64> =
            carriers.keys().copied().collect();
        let first_carrier_by_tag: crate::fxhash::FxHashMap<Cint64, (NodeId, TrackPointId)> =
            carriers
                .into_iter()
                .filter_map(|(tag, mut list)| list.pop().map(|pair| (tag, pair)))
                .collect();
        let pc = calc_alg_context.process_context();
        Some(std::sync::Arc::new(RetainedSingletonBase {
            node_count: pc.node_count(),
            label_set_count: pc.label_set_count(),
            con_desc_count: pc.con_desc_count(),
            base_epoch_depth: pc.branch_epoch_depth(),
            base_spine_depth: pc.spine_epoch_depth(),
            first_carrier_by_tag,
            all_singleton_tags,
            membership,
        }))
    }

    fn singleton_carriers_from_retained_base(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
        base: &RetainedSingletonBase,
    ) -> Option<Option<crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>>>> {
        let ctx = calc_alg_context.process_context();
        if !ctx.retained_singleton_base_unmodified(
            base.node_count,
            base.label_set_count,
            base.con_desc_count,
            base.base_epoch_depth,
            base.base_spine_depth,
        ) || !self
            .phantom_node_intervals
            .iter()
            .all(|&(a, _)| a >= base.node_count)
        {
            return None;
        }
        let mut fresh_by_tag: crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>> =
            Default::default();
        let mut any_pair = false;
        for i in base.node_count..ctx.node_count() {
            if self
                .phantom_node_intervals
                .iter()
                .any(|&(a, b)| i >= a && i < b)
            {
                continue;
            }
            let node_id = NodeId::new(i as Cint64);
            let node = ctx.node(node_id);
            if node.has_merged_into_individual_node_id()
                || node.has_purged_blocked_processing_restriction_flags()
            {
                continue;
            }
            let label = node.reapply_con_label_set;
            if label.is_none() {
                continue;
            }
            ctx.label_set_visit_stored_descriptors(label, |tag, descriptor, additional| {
                if let Some((first, bits)) = &base.membership {
                    let Some(offset) = tag
                        .checked_sub(*first)
                        .and_then(|n| usize::try_from(n).ok())
                    else {
                        return;
                    };
                    if bits
                        .get(offset / 64)
                        .is_none_or(|word| word & (1 << (offset % 64)) == 0)
                    {
                        return;
                    }
                }
                if descriptor.is_none() || ctx.con_desc(descriptor).is_negated() {
                    return;
                }
                if additional
                    && ctx
                        .label_set(label)
                        .concept_des_dep_map
                        .contains_key(&tag)
                {
                    return;
                }
                if !base.all_singleton_tags.contains(&tag) {
                    return;
                }
                let list = fresh_by_tag.entry(tag).or_default();
                if list.last().is_none_or(|&(last, _)| last != node_id) {
                    let has_base = base.first_carrier_by_tag.contains_key(&tag);
                    if has_base || !list.is_empty() {
                        any_pair = true;
                    }
                    list.push((node_id, ctx.con_desc(descriptor).get_dependency_track_point()));
                }
            });
        }
        if !any_pair {
            return Some(None);
        }
        let onto = calc_alg_context.ontology_arenas();
        let carriers: crate::fxhash::FxHashMap<_, Vec<_>> = self
            .singleton_concepts
            .iter()
            .map(|&concept| {
                let tag = onto.concept(concept).get_concept_tag();
                let mut pair = Vec::new();
                if let Some(&first) = base.first_carrier_by_tag.get(&tag) {
                    pair.push(first);
                }
                if let Some(fresh) = fresh_by_tag.remove(&tag) {
                    pair.extend(fresh);
                }
                (tag, pair)
            })
            .collect();
        Some(Some(carriers))
    }

    pub(super) fn singleton_first_carriers_cached(
        &self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
        cache: &mut SingletonLabelCache,
    ) -> crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>> {
        self.singleton_carriers_cached_with_limit(calc_alg_context, cache, 2)
    }

    fn singleton_carriers_cached_with_limit(
        &self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
        cache: &mut SingletonLabelCache,
        max_per_tag: usize,
    ) -> crate::fxhash::FxHashMap<Cint64, Vec<(NodeId, TrackPointId)>> {
        let epoch = calc_alg_context.process_context_mut().singleton_cache_scan_epoch();
        let changed = calc_alg_context.process_context_mut().take_singleton_changed_descriptors();
        if cache.epoch != epoch {
            cache.invalidations += 1;
            // Include negative and shadowed descriptors in the dependency
            // vector: polarity changes can create a previously absent carrier.
            // Same retained set either way: an entry is dropped iff one of its
            // descriptor ids changed. With many changes, probe each entry's
            // (short) id list against a set instead of binary-searching every
            // changed id in every entry.
            if changed.len() > 16 {
                let changed_set: crate::fxhash::FxHashSet<usize> = changed.iter().copied().collect();
                cache.labels.retain(|_, entry| !entry.2.iter().any(|id| changed_set.contains(id)));
            } else if !changed.is_empty() {
                cache.labels.retain(|_, entry| !changed.iter().any(|id| entry.2.binary_search(id).is_ok()));
            }
            cache.epoch = epoch;
        }
        let ctx = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let mut carriers: crate::fxhash::FxHashMap<_, Vec<_>> = self.singleton_concepts.iter()
            .map(|&concept| (onto.concept(concept).get_concept_tag(), Vec::new())).collect();
        // Cached entries keep only singleton-tag entries, so the per-scan
        // loop below touches nothing else. The filter is exact: every other
        // entry would be dropped by the `carriers` lookup anyway. Entries
        // filtered for a different tag set are discarded.
        let mut filter_tags: Vec<Cint64> = carriers.keys().copied().collect();
        filter_tags.sort_unstable();
        if cache.filter_tags != filter_tags {
            cache.labels.clear();
            cache.filter_tags = filter_tags;
        }
        let membership = Self::singleton_tag_bitmap(&carriers);
        // Phantom intervals as a sorted, merged list swept with a cursor:
        // the same membership test as `intervals.iter().any(..)` per node,
        // without rescanning every interval for every node.
        let mut phantoms = self.phantom_node_intervals.clone();
        phantoms.sort_unstable();
        let mut merged_phantoms: Vec<(usize, usize)> = Vec::with_capacity(phantoms.len());
        for (a, b) in phantoms {
            if a >= b { continue; }
            match merged_phantoms.last_mut() {
                Some(last) if a <= last.1 => last.1 = last.1.max(b),
                _ => merged_phantoms.push((a, b)),
            }
        }
        let mut phantom_cursor = 0usize;
        for i in 0..ctx.node_count() {
            while phantom_cursor < merged_phantoms.len() && merged_phantoms[phantom_cursor].1 <= i {
                phantom_cursor += 1;
            }
            if merged_phantoms.get(phantom_cursor).is_some_and(|&(a, _)| a <= i) { continue; }
            let node_id = NodeId::new(i as Cint64);
            let node = ctx.node(node_id);
            if node.has_merged_into_individual_node_id() || node.has_purged_blocked_processing_restriction_flags() { continue; }
            let label = node.reapply_con_label_set;
            if label.is_none() { continue; }
            // Label order cannot change the first two nodes for any tag:
            // nodes are visited in reference order and duplicate keys below
            // cannot insert the same node twice.
            let entry = cache.labels.entry(label.index()).or_insert_with(|| (Vec::new(), Vec::new(), Vec::new()));
            let unchanged = ctx.singleton_label_snapshot_matches(label, &entry.0);
            if unchanged { cache.hits += 1; }
            if !unchanged {
                cache.misses += 1;
                entry.1.clear();
                entry.2.clear();
                ctx.label_set_visit_stored_descriptors(label, |tag, descriptor, additional| {
                    if let Some((first, bits)) = &membership {
                        let Some(offset) = tag.checked_sub(*first).and_then(|n| usize::try_from(n).ok()) else { return; };
                        if bits.get(offset / 64).is_none_or(|word| word & (1 << (offset % 64)) == 0) {
                            return;
                        }
                    }
                    if !carriers.contains_key(&tag) { return; }
                    if descriptor.is_some() { entry.2.push(descriptor.index()); }
                    if descriptor.is_none() || ctx.con_desc(descriptor).is_negated() { return; }
                    if additional && ctx.label_set(label).concept_des_dep_map.contains_key(&tag) { return; }
                    entry.1.push((tag,descriptor));
                });
                entry.2.sort_unstable();
                entry.2.dedup();
                entry.0 = ctx.singleton_label_snapshot(label);
            }
            for &(tag, descriptor) in &entry.1 {
                if let Some(pair) = carriers.get_mut(&tag) {
                    if pair.len() < max_per_tag && pair.last().is_none_or(|&(last,_)| last != node_id) {
                        pair.push((node_id,ctx.con_desc(descriptor).get_dependency_track_point()));
                    }
                }
            }
        }
        cache.scans += 1;
        if super::bridge_progress_enabled() && (cache.scans <= 3 || cache.scans % 32 == 0) {
            eprintln!("SINGLETON-CACHE scans={} hits={} misses={} invalidations={} nodes={} labels={} merges={}",
                cache.scans,cache.hits,cache.misses,cache.invalidations,ctx.node_count(),
                cache.labels.len(),self.applied_singleton_merge_count);
        }
        carriers
    }

    /// Deterministic singleton-concept merge rule — the bridge's realisation
    /// of the clausal datatype value-identity `C(x) ∧ C(y) → x = y` (a
    /// role-free eq-head clause; Konclude never sees this shape because its
    /// databox literal handling gives value identity natively). Scans the
    /// live nodes for two distinct positive carriers of a singleton concept
    /// and merges the later into the earlier (the u08 min-id refinement),
    /// under a SameIndividualsMerge dependency joining BOTH carriers'
    /// concept-descriptor track points — faithful DDB provenance (a NONE or
    /// base track point here would repaint branch-dependent merges as
    /// independent: the u08 wrong-root-cancel class). Returns true when a
    /// merge happened (the caller re-drives before claiming fixpoint).
    fn ht_apply_pending_singleton_merges(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut merged_any = false;
        while !self.pending_singleton_concepts.is_empty() {
            let pending = std::mem::take(&mut self.pending_singleton_concepts);
            for concept in pending {
                loop {
                    let (first, second) = {
                        let ctx = calc_alg_context.process_context();
                        let onto = calc_alg_context.ontology_arenas();
                        let con_tag = onto.concept(concept).get_concept_tag();
                        let mut first: Option<(NodeId, TrackPointId)> = None;
                        let mut second: Option<(NodeId, TrackPointId)> = None;
                        let mut start_idx = 0usize;
                        if let Some(base) = self.retained_singleton_base.as_deref() {
                            if ctx.retained_singleton_base_unmodified(
                                base.node_count,
                                base.label_set_count,
                                base.con_desc_count,
                                base.base_epoch_depth,
                                base.base_spine_depth,
                            ) && self
                                .phantom_node_intervals
                                .iter()
                                .all(|&(a, _)| a >= base.node_count)
                            {
                                start_idx = base.node_count;
                                if let Some(&(base_node, base_tp)) =
                                    base.first_carrier_by_tag.get(&con_tag)
                                {
                                    let bn = ctx.node(base_node);
                                    if !bn.has_merged_into_individual_node_id()
                                        && !bn.has_purged_blocked_processing_restriction_flags()
                                    {
                                        first = Some((base_node, base_tp));
                                    }
                                }
                            }
                        }
                        let n = ctx.node_count();
                        for i in start_idx..n {
                            if self
                                .phantom_node_intervals
                                .iter()
                                .any(|&(a, b)| i >= a && i < b)
                            {
                                continue;
                            }
                            let node_id: NodeId = Id::new(i as Cint64);
                            let node = ctx.node(node_id);
                            if node.has_merged_into_individual_node_id()
                                || node.has_purged_blocked_processing_restriction_flags()
                                || !node.has_partial_processing_restriction_flags(
                                    IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                                )
                            {
                                continue;
                            }
                            let label = node.reapply_con_label_set;
                            if label.is_none() {
                                continue;
                            }
                            let mut con_des: ConDescId = Id::NONE;
                            let mut dep_track_point: TrackPointId = Id::NONE;
                            let found = ctx
                                .label_set(label)
                                .get_concept_descriptor_by_tag_in_context(
                                    ctx,
                                    con_tag,
                                    &mut con_des,
                                    &mut dep_track_point,
                                );
                            if !found || ctx.con_desc(con_des).is_negated() {
                                continue;
                            }
                            if first.is_none() {
                                first = Some((node_id, dep_track_point));
                            } else if first.unwrap().0 != node_id {
                                second = Some((node_id, dep_track_point));
                                break;
                            }
                        }
                        (first, second)
                    };
                    let (Some((into, into_tp)), Some((from, from_tp))) = (first, second) else {
                        break;
                    };
                    let mut clash = ClashDescId::NONE;
                    if !self.ht_individuals_mergeable_with_clashes(
                        into,
                        from,
                        &mut clash,
                        calc_alg_context,
                    ) {
                        if calc_alg_context.has_pending_signal() {
                            return true;
                        }
                        let tag = calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_concept_tag();
                        for (mut node, dependency) in [(into, into_tp), (from, from_tp)] {
                            let mut descriptor = ConDescId::NONE;
                            let mut ignored_dependency = TrackPointId::NONE;
                            let pc = calc_alg_context.process_context();
                            let label = pc.node(node).reapply_con_label_set;
                            pc.label_set(label)
                                .get_concept_descriptor_by_tag_in_context(
                                    pc,
                                    tag,
                                    &mut descriptor,
                                    &mut ignored_dependency,
                                );
                            clash = self.create_clashed_concept_descriptor(
                                clash,
                                &mut node,
                                descriptor,
                                dependency,
                                calc_alg_context,
                            );
                        }
                        calc_alg_context.raise_clash(clash);
                        return true;
                    }
                    let mut merge_dep_track_point: TrackPointId = Id::NONE;
                    let mut into_mut = into;
                    self.create_same_individual_merge_dependency(
                        &mut merge_dep_track_point,
                        &mut into_mut,
                        into_tp,
                        from_tp,
                        calc_alg_context,
                    );
                    self.merge_individual_node_into(
                        into,
                        from,
                        merge_dep_track_point,
                        calc_alg_context,
                    );
                    self.applied_singleton_merge_count += 1;
                    merged_any = true;
                    if calc_alg_context.has_pending_signal() {
                        return true;
                    }
                }
            }
        }
        merged_any
    }

    fn ht_apply_singleton_merges(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // The cache never survives a return to the completion driver, so no
        // rollback or branch restoration can reuse its entries.
        let mut cache = SingletonLabelCache::default();
        let result = self.ht_apply_singleton_merges_cached(calc_alg_context, &mut cache);
        calc_alg_context.process_context_mut().end_singleton_cache_scope();
        result
    }

    fn ht_apply_singleton_merges_cached(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
        cache: &mut SingletonLabelCache,
    ) -> bool {
        let mut merged_any = false;
        if crate::konclude_ht::value_singletons::audit_enabled() {
            crate::konclude_ht::value_singletons::audit_labels(calc_alg_context, &self.phantom_node_intervals);
        }
        // Diagnostic scheduling alternative: after the first mutation, use
        // the existing exact per-concept scan instead of rebuilding every
        // singleton's index after each merge. Both paths select the first two
        // live positive carriers in node order with their current dependencies.
        let scan_after_merge = super::ht_singleton_scan_after_merge_enabled();
        let singleton_concepts = self.singleton_concepts.clone(); // tiny (distinct literal values)
        if let Some(base) = self.retained_singleton_base.as_deref() {
            match self.singleton_carriers_from_retained_base(calc_alg_context, base) {
                Some(None) => return false,
                Some(Some(_)) | None => {}
            }
        }
        // A dry first scan needs no label snapshots or descriptor journals.
        // Use the differential-tested reference index initially; allocate the
        // cache only after a real merge requires repeated scans of this state.
        let mut indexed = (singleton_concepts.len() >= 32).then(|| {
            if let Some(base) = self.retained_singleton_base.as_deref() {
                if let Some(Some(carriers)) =
                    self.singleton_carriers_from_retained_base(calc_alg_context, base)
                {
                    return carriers;
                }
            }
            self.singleton_carriers_with_limit(calc_alg_context, usize::MAX)
        });
        let membership = indexed.as_ref().and_then(Self::singleton_tag_bitmap);
        let mut label_ref_counts = if indexed.is_some() {
            let _ = calc_alg_context.process_context_mut().singleton_cache_scan_epoch();
            let _ = calc_alg_context.process_context_mut().take_singleton_changed_descriptors();
            self.singleton_label_ref_counts(calc_alg_context)
        } else {
            Vec::new()
        };
        for &concept in &singleton_concepts {
            loop {
                // Collect the first two LIVE positive carriers (read-only
                // label access: skip nodes with no materialised label set —
                // never allocate during the scan).
                let mut first: Option<(NodeId, TrackPointId)> = None;
                let mut second: Option<(NodeId, TrackPointId)> = None;
                if let Some(index) = &mut indexed {
                    let ctx = calc_alg_context.process_context();
                    let tag = calc_alg_context.ontology_arenas().concept(concept).get_concept_tag();
                    if let Some(pair) = index.get_mut(&tag) {
                        pair.retain(|&(node_id, _)| {
                            let node = ctx.node(node_id);
                            !node.has_merged_into_individual_node_id()
                                && !node.has_purged_blocked_processing_restriction_flags()
                        });
                        first = pair.first().copied();
                        second = pair.get(1).copied();
                    }
                } else {
                    let ctx = calc_alg_context.process_context();
                    let onto = calc_alg_context.ontology_arenas();
                    let con_tag = onto.concept(concept).get_concept_tag();
                    let n = ctx.node_count();
                    for i in 0..n {
                        // skip PHANTOM nodes (created by refuted alternatives,
                        // lingering in the arena under chronological no-COW
                        // backtracking — dead state, never merge with them)
                        if self
                            .phantom_node_intervals
                            .iter()
                            .any(|&(a, b)| i >= a && i < b)
                        {
                            continue;
                        }
                        let node_id: NodeId = Id::new(i as Cint64);
                        let node = ctx.node(node_id);
                        // skip nodes already merged away
                        if node.has_merged_into_individual_node_id()
                            || node.has_purged_blocked_processing_restriction_flags()
                        {
                            continue;
                        }
                        let label = node.reapply_con_label_set;
                        if label.is_none() {
                            continue;
                        }
                        let mut con_des: ConDescId = Id::NONE;
                        let mut dep_track_point: TrackPointId = Id::NONE;
                        let found = ctx
                            .label_set(label)
                            .get_concept_descriptor_by_tag_in_context(
                                ctx,
                                con_tag,
                                &mut con_des,
                                &mut dep_track_point,
                            );
                        if !found || ctx.con_desc(con_des).is_negated() {
                            continue;
                        }
                        if first.is_none() {
                            first = Some((node_id, dep_track_point));
                        } else {
                            second = Some((node_id, dep_track_point));
                            break;
                        }
                    }
                }
                let (Some((into, into_tp)), Some((from, from_tp))) = (first, second) else {
                    break; // zero or one carrier: this concept is done
                };
                // KM_BRIDGE_WATCH_SINGLETON: provenance for every singleton
                // merge (phantom-merge hunts: a `from`/`into` node id that was
                // created by an ABANDONED alternative marks the cross-branch
                // pollution case).
                if super::bridge_watch_singleton_enabled() {
                    let ctx = calc_alg_context.process_context();
                    eprintln!(
                        "SINGLETON-MERGE tag={} into=#{}(indi {}) from=#{}(indi {}) bp_depth={} backtracks={}",
                        calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_concept_tag(),
                        into.raw,
                        ctx.node(into).individual_node_id(),
                        from.raw,
                        ctx.node(from).individual_node_id(),
                        self.or_branch_stack.len(),
                        self.or_backtrack_count,
                    );
                }
                // Forced value identity must respect distinct-successor edges and
                // opposing labels, just like the native nominal merge rule. Include
                // both value-membership premises in the clash dependency so a
                // branch-dependent equality remains backtrackable.
                let mut clash = ClashDescId::NONE;
                if !self.ht_individuals_mergeable_with_clashes(
                    into, from, &mut clash, calc_alg_context,
                ) {
                    if calc_alg_context.has_pending_signal() {
                        return true;
                    }
                    let tag = calc_alg_context.ontology_arenas().concept(concept).get_concept_tag();
                    for (mut node, dependency) in [(into, into_tp), (from, from_tp)] {
                        let mut descriptor = ConDescId::NONE;
                        let mut ignored_dependency = TrackPointId::NONE;
                        let pc = calc_alg_context.process_context();
                        let label = pc.node(node).reapply_con_label_set;
                        pc.label_set(label).get_concept_descriptor_by_tag_in_context(
                            pc, tag, &mut descriptor, &mut ignored_dependency,
                        );
                        clash = self.create_clashed_concept_descriptor(
                            clash, &mut node, descriptor, dependency, calc_alg_context,
                        );
                    }
                    calc_alg_context.raise_clash(clash);
                    return true;
                }
                let mut merge_dep_track_point: TrackPointId = Id::NONE;
                let mut into_mut = into;
                self.create_same_individual_merge_dependency(
                    &mut merge_dep_track_point,
                    &mut into_mut,
                    into_tp,
                    from_tp,
                    calc_alg_context,
                );
                let into_label_before = calc_alg_context
                    .process_context()
                    .node(into)
                    .reapply_con_label_set;
                let from_label_before = calc_alg_context
                    .process_context()
                    .node(from)
                    .reapply_con_label_set;
                self.merge_individual_node_into(
                    into,
                    from,
                    merge_dep_track_point,
                    calc_alg_context,
                );
                self.applied_singleton_merge_count += 1;
                merged_any = true;
                if calc_alg_context.has_pending_signal() {
                    return true; // a clash raised during the merge unwinds to the drive
                }
                if indexed.is_some() {
                    if scan_after_merge {
                        indexed = None;
                    } else {
                        let desc_changed = calc_alg_context
                            .process_context_mut()
                            .singleton_cache_has_semantic_descriptor_changes();
                        let ctx = calc_alg_context.process_context();
                        Self::adjust_singleton_label_ref_counts(
                            ctx,
                            from_label_before,
                            &mut label_ref_counts,
                            false,
                        );
                        let into_node = ctx.node(into);
                        let into_label = into_node.reapply_con_label_set;
                        if into_label != into_label_before {
                            Self::adjust_singleton_label_ref_counts(
                                ctx,
                                into_label_before,
                                &mut label_ref_counts,
                                false,
                            );
                            Self::adjust_singleton_label_ref_counts(
                                ctx,
                                into_label,
                                &mut label_ref_counts,
                                true,
                            );
                        }
                        let unique_into_label = into_label.is_some()
                            && label_ref_counts.get(into_label.index()).copied() == Some(1);
                        let can_fast_update = !desc_changed
                            && !into_node.has_merged_into_individual_node_id()
                            && !into_node.has_purged_blocked_processing_restriction_flags()
                            && unique_into_label;
                        if can_fast_update {
                            let index = indexed.as_mut().unwrap();
                            ctx.label_set_visit_stored_descriptors(
                                into_label,
                                |tag, descriptor, additional| {
                                    if let Some((first_tag, bits)) = &membership {
                                        let Some(offset) = tag
                                            .checked_sub(*first_tag)
                                            .and_then(|n| usize::try_from(n).ok())
                                        else {
                                            return;
                                        };
                                        if bits
                                            .get(offset / 64)
                                            .is_none_or(|word| word & (1 << (offset % 64)) == 0)
                                        {
                                            return;
                                        }
                                    }
                                    if descriptor.is_none() {
                                        return;
                                    }
                                    if ctx.con_desc(descriptor).is_negated() {
                                        if !additional {
                                            if let Some(pair) = index.get_mut(&tag) {
                                                if let Ok(pos) =
                                                    pair.binary_search_by_key(&into.raw, |&(n, _)| n.raw)
                                                {
                                                    pair.remove(pos);
                                                }
                                            }
                                        }
                                        return;
                                    }
                                    if additional
                                        && ctx
                                            .label_set(into_label)
                                            .concept_des_dep_map
                                            .contains_key(&tag)
                                    {
                                        return;
                                    }
                                    if let Some(pair) = index.get_mut(&tag) {
                                        let tp =
                                            ctx.con_desc(descriptor).get_dependency_track_point();
                                        match pair.binary_search_by_key(&into.raw, |&(n, _)| n.raw)
                                        {
                                            Ok(pos) => pair[pos].1 = tp,
                                            Err(pos) => pair.insert(pos, (into, tp)),
                                        }
                                    }
                                },
                            );
                        } else {
                            indexed = Some(self.singleton_carriers_cached_with_limit(
                                calc_alg_context,
                                cache,
                                usize::MAX,
                            ));
                            label_ref_counts = self.singleton_label_ref_counts(calc_alg_context);
                        }
                    }
                }
            }
        }
        merged_any
    }

    /// Shared body for the early/late `CIndividualReactivationProcessingQueue`
    /// probes in `takeNextProcessIndividual`.
    fn take_next_reactivation_individual_from_queue(
        &mut self,
        q: super::super::process::queues::IndividualReactivationProcessingQueueId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        let (react_indi_node, force_reactivation) = calc_alg_context
            .process_context_mut()
            .indi_reactivation_proc_queue_mut(q)
            .take_next_reactivation_individual()
            .unwrap_or((NodeId::NONE, false));
        let indi_proc_node = self.get_localized_individual(react_indi_node, true, calc_alg_context);
        if force_reactivation {
            let completion_graph_cached = calc_alg_context
                .process_context()
                .node(indi_proc_node)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
                );
            if completion_graph_cached {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(indi_proc_node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
                    );
                self.reapply_satisfiable_cached_absorbed_disjunction_concepts(
                    indi_proc_node,
                    calc_alg_context,
                );
                self.reapply_satisfiable_cached_absorbed_generating_concepts(
                    indi_proc_node,
                    calc_alg_context,
                );
            }
            calc_alg_context
                .process_context_mut()
                .node_mut(indi_proc_node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_COMPLETIONGRAPHCACHINGINVALIDATED,
                );
        }
        indi_proc_node
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::takeNextProcessIndividual`.
    ///
    /// PORT-PENDING: the 601-line body probes ~40 distinct processing queues /
    /// review sets in a fixed priority order, none of whose container subsystems are
    /// ported yet (the Process-layer processing queues, the `IndividualProcessNodeVector`,
    /// the backend-neighbour-expansion controlling data, the signature-blocking /
    /// reusing review data, the nominal-non-deterministic sort linkers), and it
    /// dispatches into ~30 not-yet-ported algorithm helpers from other units
    /// (`getLocalizedIndividual`, `getUpToDateIndividual`,
    /// `queuedIndividualBackendNeighbourExpansion`,
    /// `detectIndividualNodeSignatureBlockingStatus`, `expand*FromBackendCache`,
    /// `reuseIndividualBackendExpansion`, `incrementalNodeExpansion`,
    /// `incrementalMergeWithPreviousDeterministicCompletionGraph`,
    /// `getCorrectedNominalIndividualNode`, ...). The signature is preserved; the
    /// fixed probe order is recorded for the eventual full port.
    ///
    /// Probe order (each guarded by `if (!indiProcNode)`, setting mIndiNodeFromQueueType):
    ///   1. cache-testing nodes                  (INQT_CACHETEST, sets concludeUnsatCaching)
    ///   2. immediately-processing queue         (INQT_IMMEDIATE)
    ///   3. delayed-backend-init queue           (INQT_DELAYEDBACKENDINIT)
    ///   4. role-assertion-expansion queue       (INQT_ROLEASS)
    ///   5. depth-deterministic-expansion queue  (INQT_DETEXP, min-pri=deterministic)
    ///   6. depth-first-deterministic-exp queue  (INQT_DEPTHFIRST)
    ///   7. distinct value-space sat-checking    (INQT_VSTSATTESTING)
    ///   8. value-space-triggering queue         (INQT_VSTRIGGERING)
    ///   9. backend-cache-sync retest queue      (INQT_BACKENDSYNCRETEST)
    ///  10. backend-direct-influence-expansion   (INQT_BACKENDDIRECTINFLUENCEEXPANSION)
    ///  11. variable-binding concept batch queue (INQT_VARBINDBATCHQUE)
    ///  12. incremental-compatibility checking   (drains, checkCompatibilityUpdate...)
    ///  13. incremental-expansion initializing   (drains, initializeIncremental...)
    ///  14. incremental-expansion queue          (incrementalNodeExpansion)
    ///  15. incremental compatible-merge         (incrementalMergeWithPreviousDeterministic...)
    ///  16. early individual-reactivation queue  (INQT_COMPCACHEDREACT)
    ///  17. sort nominal-non-deterministic nodes (qSort by id desc)
    ///  18. prepare backend-expansion-reuse branching
    ///  19. fixed-mode backend reuse-expansion   (INQT_BACKENDEXPANSIONREUSE)
    ///  20. individual processing queue          (INQT_OUTDATED, min-pri=0)
    ///  21. nominal processing queue             (INQT_NOMINAL)
    ///  22. backend individual neighbour expansion
    ///  23. propagation-cut backend expansion    (recurse into takeNextProcessIndividual)
    ///  24. sorted nominal-non-deterministic node (INQT_NOMINAL)
    ///  25. individual depth processing queue    (INQT_DEPTHNORMAL)
    ///  26. nominal-caching-loss reactivation     (INQT_NOMINALCACHINGLOSSREACTIVATION)
    ///  27. individual depth-first queue          (INQT_DEPTHFIRST)
    ///  28. late individual-reactivation queue    (INQT_COMPCACHEDREACT)
    ///  29. blocking-update review queue          (INQT_BLOCKUP)
    ///  30. blocked-reactivation queue            (INQT_BLOCKREACT)
    ///  31. signature-blocking review set
    ///  32. reusing review data
    ///  33. backend late neighbour expansion
    ///  34. prioritized-mode backend reuse-expansion (INQT_BACKENDEXPANSIONREUSE)
    ///  35. delaying-nominal processing queue     (INQT_DELAYEDNOMINAL)
    ///  36. backend indirect-compatibility expansion (INQT_BACKENDINDIRECTCOMPATIBILITYEXPANSION)
    pub fn take_next_process_individual(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // CIndividualProcessNode* indiProcNode = nullptr;
        let mut indi_proc_node: NodeId = NodeId::NONE;
        // mIndiNodeConcludeUnsatCaching = false;
        self.indi_node_conclude_unsat_caching = false;
        // mIndiNodeFromQueueType = INQT_NONE;
        self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_None;

        // --- Probe 1: cache-testing individual nodes (cpp 2195-2202). LIVE. ---
        // This arm is backed by the real `mIndividualNodeCacheTestingLinker`
        // (`process/db4.rs`), so it is ported in full.
        if indi_proc_node.is_none() {
            // mMinConceptProcessingPriorityLevel = mImmediatelyProcessPriority;
            self.min_concept_processing_priority_level =
                super::algorithm::IMMEDIATELY_PROCESS_PRIORITY as f64;
            if calc_alg_context
                .processing_data_box()
                .has_cache_testing_individual_nodes()
            {
                indi_proc_node = calc_alg_context
                    .processing_data_box_mut()
                    .take_next_cache_testing_individual_node();
                self.indi_node_conclude_unsat_caching = true;
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_CacheTest;
            }
        }

        // --- Probe 2: immediately-processing queue (cpp 2204-2210). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_individual_immediately_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_individual_immediately_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_Immediate;
            }
        }

        // --- Probe 3: delayed-backend-init queue (cpp 2212-2226). W3-DEFER[api]:
        // `CIndividualDelayedBackendInitializationProcessingQueue` stub +
        // `getUpToDateIndividual` MISS path + backend-sync data. ---

        // --- Probe 4: role-assertion-expansion queue (cpp 2228-2234). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_role_assertion_expansion_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_role_assertion_expansion_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_RoleAss;
            }
        }

        // --- Probe 5: depth-deterministic-expansion preprocessing queue
        // (cpp 2236-2243, min-pri = deterministic). LIVE. ---
        if indi_proc_node.is_none() {
            self.min_concept_processing_priority_level = DETERMINISTIC_PROCESS_PRIORITY as f64;
            let q = calc_alg_context
                .get_individual_depth_deterministic_expansion_preprocessing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context
                    .get_individual_depth_deterministic_expansion_preprocessing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_DetExp;
            }
        }

        // --- Probe 6: depth-first-deterministic-exp queue (cpp 2245-2251). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context
                .get_individual_depth_first_deterministic_expansion_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context
                    .get_individual_depth_first_deterministic_expansion_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_DepthFirst;
            }
        }

        // Literal identity is deterministic datatype work. Finish the same
        // branch-local singleton equality rule after deterministic expansion,
        // before selecting a nondeterministic node. Otherwise these forced
        // merges occur below the first fork and disappear from the retained
        // consistency base when classification rolls back that alternative.
        // No node/descriptor has been removed from a queue at this point.
        // Only prepare the deterministic base here. Once a choice is open,
        // the existing final-fixpoint check handles branch-local identities;
        // rescanning after each nondeterministic queue item adds no reuse.
        // Retained class jobs already inherit the prepared consistency base.
        // Query-created identities still run at the final fixpoint below.
        if indi_proc_node.is_none() && self.or_branch_stack.is_empty()
            && self.retained_base_node_count == 0
            && self.retained_singleton_base.is_none()
            && !self.singleton_base_prepared && !self.singleton_concepts.is_empty() {
            // This is a scheduling optimization only. Later identities still
            // run at candidate fixpoint, including after branch rollback.
            self.singleton_base_prepared = true;
            calc_alg_context.base.current_indi_node = Id::NONE;
            let merged = self.ht_apply_singleton_merges(calc_alg_context);
            if calc_alg_context.has_pending_signal() { return NodeId::NONE; }
            if merged {
                // Merging can enqueue new deterministic consequences; drain
                // those before continuing with the lower-priority queues.
                return self.take_next_process_individual(calc_alg_context);
            }
        }

        // Deterministic pre-NonDet DL-safe rule pass: fire fully decided rules
        // over named individuals before opening the first nondeterministic
        // branch so deterministic rule consequences land in the retained
        // depth-0 consistency base rather than being re-derived per probe.
        if indi_proc_node.is_none()
            && self.or_branch_stack.is_empty()
            && !self.native_dl_safe_rules.is_empty()
        {
            let cur_inserts = self.stat_con_des_insertion_count as u64;
            let cur_edges = calc_alg_context.process_context().edges().len();
            if cur_inserts != self.native_rule_last_det_scan_inserts
                || cur_edges != self.native_rule_last_det_scan_edges
            {
                self.native_rule_last_det_scan_inserts = cur_inserts;
                self.native_rule_last_det_scan_edges = cur_edges;
                calc_alg_context.base.current_indi_node = Id::NONE;
                let fired = self.ht_apply_native_dl_safe_rules(false, calc_alg_context);
                if calc_alg_context.has_pending_signal() {
                    return NodeId::NONE;
                }
                if fired {
                    return self.take_next_process_individual(calc_alg_context);
                }
            }
        }

        // --- Probe 7: distinct value-space sat-checking queue (cpp 2259-2270). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_distinct_value_space_satisfiability_checking_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q =
                    calc_alg_context.get_distinct_value_space_satisfiability_checking_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_VstSatTesting;
                if indi_proc_node.is_some() {
                    indi_proc_node =
                        calc_alg_context.get_localized_individual(indi_proc_node, true);
                }
            }
        }

        // --- Probe 8: value-space-triggering queue (cpp 2272-2283). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_value_space_triggering_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_value_space_triggering_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_VsTriggering;
                if indi_proc_node.is_some() {
                    indi_proc_node =
                        calc_alg_context.get_localized_individual(indi_proc_node, true);
                }
            }
        }

        // --- Probe 9: backend-cache-sync retest queue (cpp 2287-2293). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_backend_cache_synchronization_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_backend_cache_synchronization_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_BackendSyncRetest;
            }
        }

        // --- Probe 10: backend-direct-influence-expansion queue (cpp 2295-2301). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_backend_direct_influence_expansion_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_backend_direct_influence_expansion_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type =
                    IndiNodeQueueType::Inqt_BackendDirectInfluenceExpansion;
            }
        }

        // --- Probe 11: variable-binding concept-batch (cpp 2305-2315). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_variable_binding_concept_batch_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_concept_batch_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_variable_binding_concept_batch_processing_queue(true);
                let next =
                    calc_alg_context.take_next_variable_binding_concept_batch_process_individual(q);
                if let Some((_var_bind_concept, batch_indi_node, con_pro_des)) = next {
                    if batch_indi_node.is_some() {
                        let localized =
                            self.get_localized_individual(batch_indi_node, true, calc_alg_context);
                        let con_pro_que = calc_alg_context
                            .process_context_mut()
                            .node_concept_processing_queue(localized, true);
                        ConceptProcessingQueue::insert_concept_process_descriptor(
                            con_pro_que,
                            con_pro_des,
                            calc_alg_context.process_context_mut(),
                        );
                        indi_proc_node = localized;
                        self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_VarBindBatchQue;
                    }
                }
            }
        }

        // --- Probe 12: incremental compatibility-checking queue (cpp 2318-2337). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_incremental_compatibility_checking_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_incremental_compatibility_checking_queue(true);
                while !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
                {
                    let mut comp_check_indi_node = calc_alg_context
                        .process_context_mut()
                        .indi_depth_queue_take_next(q);
                    comp_check_indi_node =
                        self.get_localized_individual(comp_check_indi_node, true, calc_alg_context);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(comp_check_indi_node)
                        .set_incremental_compatibility_checking_queued(false);
                    if calc_alg_context
                        .process_context()
                        .node(comp_check_indi_node)
                        .has_partial_processing_restriction_flags(
                            IndividualProcessNode::PRF_INCREMENTALEXPANSIONRETESTDUEDIRECTMODIFIED,
                        )
                    {
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(comp_check_indi_node)
                            .clear_processing_restriction_flags(
                                IndividualProcessNode::PRF_INCREMENTALEXPANSIONRETESTDUEDIRECTMODIFIED,
                            );
                    }
                    self.check_compatibility_update_directly_changed_propagation(
                        comp_check_indi_node,
                        calc_alg_context,
                    );
                }
            }
        }

        // --- Probe 13: incremental-expansion initializing queue (cpp 2340-2361). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_incremental_expansion_initializing_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q =
                    calc_alg_context.get_incremental_expansion_initializing_processing_queue(true);
                while !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
                {
                    let mut inc_exp_init_indi_node = calc_alg_context
                        .process_context_mut()
                        .indi_depth_queue_take_next(q);
                    inc_exp_init_indi_node = self.get_localized_individual(
                        inc_exp_init_indi_node,
                        true,
                        calc_alg_context,
                    );
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(inc_exp_init_indi_node)
                        .set_incremental_expansion_queued(false);
                    if self.requires_incremental_node_expansion(
                        inc_exp_init_indi_node,
                        calc_alg_context,
                    ) {
                        self.initialize_incremental_individual_expansion(
                            inc_exp_init_indi_node,
                            calc_alg_context,
                        );
                    }
                }
            }
        }

        // --- Probe 14: incremental-expansion processing queue (cpp 2364-2373). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_incremental_expansion_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_custom_priority_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_incremental_expansion_processing_queue(true);
                while indi_proc_node.is_none()
                    && !calc_alg_context
                        .process_context()
                        .indi_custom_priority_proc_queue(q)
                        .is_empty()
                {
                    let mut inc_exp_indi_node = calc_alg_context
                        .process_context_mut()
                        .indi_custom_priority_queue_take_next(q);
                    inc_exp_indi_node =
                        self.get_localized_individual(inc_exp_indi_node, true, calc_alg_context);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(inc_exp_indi_node)
                        .set_incremental_expansion_queued(false);
                    if self.requires_incremental_node_expansion(inc_exp_indi_node, calc_alg_context)
                    {
                        indi_proc_node =
                            self.incremental_node_expansion(inc_exp_indi_node, calc_alg_context);
                    }
                }
            }
        }

        // --- Probe 15: incremental compatible-merge.
        // W3-DEFER[api]: deferred merge helper. ---

        // --- Probe 16: early individual-reactivation queue (cpp 2402-2419). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.early_individual_reactivation_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_reactivation_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.early_individual_reactivation_processing_queue(true);
                indi_proc_node =
                    self.take_next_reactivation_individual_from_queue(q, calc_alg_context);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_CompCachedReact;
            }
        }

        // --- Probe 17: nominal-non-deterministic processing sort prep
        // (cpp 2421-2439). LIVE. ---
        if indi_proc_node.is_none()
            && !calc_alg_context
                .processing_data_box()
                .has_nominal_non_deterministic_processing_nodes_sorted()
        {
            let mut nom_non_det_pro_linkers = calc_alg_context
                .processing_data_box_mut()
                .take_sorted_nominal_non_deterministic_processing_node_linker();
            nom_non_det_pro_linkers.sort_by(|left, right| {
                let left_id = calc_alg_context
                    .process_context()
                    .node(*left)
                    .individual_node_id();
                let right_id = calc_alg_context
                    .process_context()
                    .node(*right)
                    .individual_node_id();
                right_id.cmp(&left_id)
            });
            calc_alg_context
                .processing_data_box_mut()
                .clear_sorted_nominal_non_deterministic_processing_node_linker();
            for nom_non_det_pro_linker in nom_non_det_pro_linkers {
                calc_alg_context
                    .processing_data_box_mut()
                    .add_sorted_nominal_non_deterministic_processing_node_linker(vec![
                        nom_non_det_pro_linker,
                    ]);
            }
            calc_alg_context
                .processing_data_box_mut()
                .set_nominal_non_deterministic_processing_nodes_sorted(true);
        }

        // --- Probe 18: prepare backend reuse-expansion branching (cpp 2446-2449).
        // LIVE. Creates the `REUSEBACKENDEXPANSIONMODES` dependency once and selects
        // the PRIORITIZED reuse mode — the arm Konclude takes whenever the task
        // carries a representative-backend updating adapter that has not hit its
        // expansion limit (cpp 24785-24790), which is the bridge's situation. The
        // fixed/prioritized MODE fork (the no-adapter arm) stays W3-DEFER[task]. ---
        if indi_proc_node.is_none() && self.opt_backend_expansion_reuse {
            self.prepare_backend_expansion_reuse_branching(calc_alg_context);
        }

        // --- Probe 19: fixed-mode backend reuse-expansion (cpp 2453-2460). LIVE. ---
        if indi_proc_node.is_none() && self.opt_backend_expansion_reuse {
            let exp_cont_data = calc_alg_context.backend_neighbour_expansion_controlling_data(true);
            if calc_alg_context
                .process_context()
                .backend_neighbour_expansion_controlling_data(exp_cont_data)
                .is_fixed_reuse_expansion_mode()
            {
                indi_proc_node =
                    self.take_next_backend_reuse_expansion_individual(calc_alg_context);
            }
        }

        // --- Probe 20: individual-processing queue (cpp 2459-2467). LIVE. ---
        if indi_proc_node.is_none() {
            self.min_concept_processing_priority_level = 0.0;
            let q = calc_alg_context.individual_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.individual_processing_queue(true);
                let indi_process_node_des = calc_alg_context
                    .process_context_mut()
                    .indi_processing_queue_take_next_descriptor(q);
                indi_proc_node = calc_alg_context
                    .process_context()
                    .indi_proc_node_desc(indi_process_node_des)
                    .get_individual();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_Outdated;
            }
        }

        // --- Probe 21: nominal processing queue (cpp 2381-2387). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_nominal_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_nominal_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_Nominal;
            }
        }

        // --- Probes 22-23: backend individual-neighbour + propagation-cut expansion.
        // W3-DEFER[api]: backend-cache + neighbour-expansion controlling data. ---

        // --- Probe 24: sorted nominal-non-deterministic processing node
        // (cpp 2576-2581). LIVE (db4-backed `mSortedNominalNonDeterministicProcessing
        // NodeLinker`); reached only after the deferred sort-prep arm, so it is inert
        // until nominal non-deterministic nodes exist (none on the trivial path). ---
        if indi_proc_node.is_none()
            && calc_alg_context
                .processing_data_box()
                .has_sorted_nominal_non_deterministic_processing_nodes()
        {
            indi_proc_node = calc_alg_context
                .processing_data_box_mut()
                .take_sorted_nominal_non_deterministic_processing_node();
            self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_Nominal;
        }

        // --- Probe 25: individual depth processing queue (cpp 2589-2595). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_individual_depth_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_individual_depth_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_DepthNormal;
            }
        }

        // --- Probe 26: nominal-caching-loss reactivation (cpp 2597-2610). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_nominal_caching_loss_reactivation_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q =
                    calc_alg_context.get_nominal_caching_loss_reactivation_processing_queue(true);
                while indi_proc_node.is_none()
                    && !calc_alg_context
                        .process_context()
                        .indi_unsorted_proc_queue(q)
                        .is_empty()
                {
                    let tmp_indi_proc_node = calc_alg_context
                        .process_context_mut()
                        .indi_unsorted_proc_queue_mut(q)
                        .take_next_process_individual_node();
                    if tmp_indi_proc_node.is_none() {
                        break;
                    }
                    let tmp_indi_proc_node =
                        self.get_up_to_date_individual(tmp_indi_proc_node, calc_alg_context);
                    if tmp_indi_proc_node.is_some()
                        && calc_alg_context
                            .process_context()
                            .node(tmp_indi_proc_node)
                            .has_partial_processing_restriction_flags(
                                IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED
                                    | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED
                                    | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                            )
                    {
                        indi_proc_node = self.get_localized_individual(
                            tmp_indi_proc_node,
                            false,
                            calc_alg_context,
                        );
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(indi_proc_node)
                            .add_processing_restriction_flags(
                                IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED,
                            );
                    }
                    self.indi_node_from_queue_type =
                        IndiNodeQueueType::Inqt_NominalCachingLossReactivation;
                }
            }
        }

        // --- Probe 27: individual depth-first queue (cpp 2613-2619). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_individual_depth_first_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_individual_depth_first_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_DepthFirst;
            }
        }

        // --- Probe 28: late individual-reactivation queue (cpp 2621-2640). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.late_individual_reactivation_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_reactivation_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.late_individual_reactivation_processing_queue(true);
                indi_proc_node =
                    self.take_next_reactivation_individual_from_queue(q, calc_alg_context);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_CompCachedReact;
            }
        }

        // --- Probe 29: blocking-update review queue (cpp 2643-2650). LIVE. ---
        if indi_proc_node.is_none() {
            // mOptDetExpPreporcessing = false;
            self.opt_det_exp_preporcessing = false;
            let q = calc_alg_context.get_blocking_update_review_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_blocking_update_review_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_BlockUp;
            }
        }

        // --- Probe 30: blocked-reactivation queue (cpp 2652-2658). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_blocked_reactivation_processing_queue(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .indi_depth_proc_queue(q)
                    .is_empty()
            {
                let q = calc_alg_context.get_blocked_reactivation_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_depth_queue_take_next(q);
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_BlockReact;
            }
        }

        // --- Probe 31: signature-blocking review set (cpp 2661-2694). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.signature_blocking_review_set(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .signature_blocking_review_set(q)
                    .is_empty()
            {
                let q = calc_alg_context.signature_blocking_review_set(true);
                let next_review = calc_alg_context
                    .process_context_mut()
                    .signature_blocking_review_set_mut(q)
                    .take_next_review_individual();
                if let Some((blocked_indi_id, is_non_subset_data)) = next_review {
                    indi_proc_node =
                        self.get_localized_individual_by_id(blocked_indi_id, calc_alg_context);

                    if !is_non_subset_data && self.conf_individual_reusing_from_signature_blocking {
                        self.upgrade_signature_blocking_to_individual_reusing(
                            indi_proc_node,
                            calc_alg_context,
                        );
                    }

                    let loc_sig_blocking_data = self
                        .get_or_create_signature_blocking_concept_expansion_data(
                            indi_proc_node,
                            calc_alg_context,
                        );
                    if !calc_alg_context
                        .process_context()
                        .sig_block_con_exp_data(loc_sig_blocking_data)
                        .is_identic_concept_set_required()
                    {
                        calc_alg_context
                            .process_context_mut()
                            .sig_block_con_exp_data_mut(loc_sig_blocking_data)
                            .set_identic_concept_set_required(true);
                        calc_alg_context
                            .process_context_mut()
                            .node_mut(indi_proc_node)
                            .set_last_search_blocker_candidate_count(0);
                        self.detect_individual_node_signature_blocking_status(
                            indi_proc_node,
                            calc_alg_context,
                        );
                    }
                }
            }
        }

        // --- Probe 32: reusing review data (cpp 2698-2714). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.reusing_review_data(false);
            if q.is_some()
                && !calc_alg_context
                    .process_context()
                    .reusing_review_data(q)
                    .is_empty()
            {
                let q = calc_alg_context.reusing_review_data(false);
                while calc_alg_context
                    .process_context()
                    .reusing_review_data(q)
                    .has_next_individual_id()
                    && indi_proc_node.is_none()
                {
                    let indi_node_id = calc_alg_context
                        .process_context_mut()
                        .reusing_review_data_mut(q)
                        .take_next_individual_id();

                    indi_proc_node =
                        self.get_localized_individual_by_id(indi_node_id, calc_alg_context);
                    let reuse_data = calc_alg_context
                        .process_context()
                        .node(indi_proc_node)
                        .reusing_individual_node_concept_expansion_data(false);
                    if !calc_alg_context
                        .process_context()
                        .reusing_con_exp_data(reuse_data)
                        .is_concept_set_still_subset()
                    {
                        self.remove_individual_reusing(&mut indi_proc_node, calc_alg_context);
                    } else {
                        indi_proc_node = NodeId::NONE;
                    }
                }
            }
        }

        // --- Probe 33: backend late-neighbour expansion.
        // W3-DEFER[api]: backend-neighbour expansion cursor. ---

        // --- Probe 34: prioritized-mode backend reuse-expansion (cpp 2734-2741). LIVE. ---
        if indi_proc_node.is_none() && self.opt_backend_expansion_reuse {
            let exp_cont_data = calc_alg_context.backend_neighbour_expansion_controlling_data(true);
            if calc_alg_context
                .process_context()
                .backend_neighbour_expansion_controlling_data(exp_cont_data)
                .is_prioritized_reuse_expansion_mode()
            {
                indi_proc_node =
                    self.take_next_backend_reuse_expansion_individual(calc_alg_context);
            }
        }

        // --- Probe 35: delaying-nominal processing queue (cpp 2761-2767). LIVE. ---
        if indi_proc_node.is_none() {
            let q = calc_alg_context.get_delaying_nominal_processing_queue(false);
            if q.is_some() {
                let q = calc_alg_context.get_delaying_nominal_processing_queue(true);
                indi_proc_node = calc_alg_context
                    .process_context_mut()
                    .indi_unsorted_proc_queue_mut(q)
                    .take_next_process_individual_node();
                self.indi_node_from_queue_type = IndiNodeQueueType::Inqt_DelayedNominal;
            }
        }

        // --- Probe 36: backend indirect-compatibility expansion. W3-DEFER[api]:
        // `getCorrectedNominalIndividualNode` + backend-cache sync/expansion. ---

        // return indiProcNode;
        indi_proc_node
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::analyzeCompletionGraphStatistics`.
    pub fn analyze_completion_graph_statistics(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // CProcessingDataBox* processingDataBox = calcAlgContext->getProcessingDataBox();
        // CIndividualProcessNodeVector* indiNodeVec = processingDataBox->getIndividualProcessNodeVector();
        // cint64 indiCount = indiNodeVec->getItemCount();
        let indi_count: Cint64 = calc_alg_context
            .processing_data_box()
            .individual_process_node_vector()
            .get_item_count();
        // cint64 indiStart = indiNodeVec->getItemMinIndex();
        let indi_start: Cint64 = calc_alg_context
            .processing_data_box()
            .individual_process_node_vector()
            .get_item_min_index();

        let mut indi_idx = indi_start;
        while indi_idx < indi_count {
            // CIndividualProcessNode* indiNode = getLocalizedIndividual(indiIdx,calcAlgContext);
            let mut indi_node: NodeId = calc_alg_context.get_localized_individual_by_id(indi_idx);
            if indi_node.is_some() {
                // CReapplyConceptLabelSet* conSet = indiNode->getReapplyConceptLabelSet(false);
                let con_set: LabelSetId = calc_alg_context
                    .process_context()
                    .node(indi_node)
                    .use_reapply_con_label_set;
                // cint64 conSigValue = indiNode->getReapplyConceptLabelSet(false)->getConceptSignatureValue();
                let con_sig_value: Cint64 = if con_set.is_some() {
                    calc_alg_context
                        .process_context()
                        .label_set(con_set)
                        .get_concept_signature_value()
                } else {
                    0
                };
                // cint64 processingRestrictionFlags = indiNode->getProcessingRestrictionFlags();
                let processing_restriction_flags: Cint64 = calc_alg_context
                    .process_context()
                    .node(indi_node)
                    .processing_restriction_flags();
                // KONCLUDE-PORT-NOTE[api]: QHash::insertMulti (a multimap insert) →
                // HashMap::insert; `signature_indi_node_status_hash` is single-valued
                // (statistics-only field), so duplicate-key keeps only the last value.
                self.signature_indi_node_status_hash
                    .insert(con_sig_value, processing_restriction_flags);

                if !self
                    .signature_indi_node_pred_dep_hash
                    .contains_key(&con_sig_value)
                {
                    // cint64 indiAncestorDepth = indiNode->getIndividualAncestorDepth();
                    let indi_ancestor_depth: Cint64 = calc_alg_context
                        .process_context()
                        .node(indi_node)
                        .individual_ancestor_depth();
                    if con_set.is_some() && indi_ancestor_depth > 0 {
                        let mut con_from_pred_count: Cint64 = 0;
                        // CConceptDescriptor* conDesIt = conSet->getAddingSortedConceptDescriptionLinker();
                        let mut con_des_it: ConDescId = calc_alg_context
                            .process_context()
                            .label_set(con_set)
                            .get_adding_sorted_concept_description_linker();
                        while con_des_it.is_some() {
                            // cint64 conceptTag = conDesIt->getConceptTag();
                            let concept_tag: Cint64 = {
                                let onto = calc_alg_context.ontology_arenas();
                                calc_alg_context
                                    .process_context()
                                    .con_desc(con_des_it)
                                    .get_concept_tag(onto)
                            };
                            if concept_tag != 1 {
                                // CDependencyTrackPoint* depTrackPoint = conDesIt->getDependencyTrackPoint();
                                let dep_track_point: TrackPointId = calc_alg_context
                                    .process_context()
                                    .con_desc(con_des_it)
                                    .get_dependency_track_point();
                                // if (isConceptFromPredecessorDependent(indiNode,conDesIt,depTrackPoint,calcAlgContext))
                                if self.is_concept_from_predecessor_dependent(
                                    &mut indi_node,
                                    con_des_it,
                                    dep_track_point,
                                    calc_alg_context,
                                ) {
                                    con_from_pred_count += 1;
                                }
                            }
                            // conDesIt = conDesIt->getNext();
                            con_des_it = calc_alg_context
                                .process_context()
                                .con_desc(con_des_it)
                                .get_next_concept_descriptor();
                        }
                        self.signature_indi_node_pred_dep_hash
                            .insert(con_sig_value, con_from_pred_count);
                    }
                }
            }
            indi_idx += 1;
        }

        // mIndiNodeCountMap.insert(indiCount,mIndiNodeCountMap.value(indiCount,0)+1);
        let prev_count = *self.indi_node_count_map.get(&indi_count).unwrap_or(&0);
        self.indi_node_count_map.insert(indi_count, prev_count + 1);
        // mIndiNodeCountList.append(indiCount);
        self.indi_node_count_list.push(indi_count);
    }

    /// Debug-only fixpoint invariant check for backend-cached native nominals.
    ///
    /// At a clash-free completion fixpoint:
    /// 1. Every live nominal node carrying disjoint-role connections must have
    ///    all its native ABox role assertions materialized (otherwise a cached
    ///    assertion could violate a disjoint/asymmetric/negation link).
    /// 2. No live nominal node may hold a negated `CCSELF(r)` concept while a
    ///    deterministic cached self-edge or asserted ABox self-edge on `r`
    ///    exists for that nominal (otherwise neighbour-expansion blocking hid
    ///    a self-loop clash).
    /// Debug-only invariant checked on BOTH all three final-clash exits and
    /// clash-free fixpoints: no non-fake temporary nominal individual may have
    /// been fabricated in `ontology_arenas` (catching false clashes caused by
    /// phantom anonymous saturation-node IDs being expanded as nominals).
    #[cfg(debug_assertions)]
    fn debug_assert_native_backend_no_phantom_nominals(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        let onto = calc_alg_context.ontology_arenas();
        for ind in onto.individual_iter() {
            debug_assert!(
                !ind.is_temporary_individual() || ind.is_fake_individual(),
                "native-nominal completion fabricated temporary phantom nominal individual tag {}",
                ind.get_individual_id()
            );
        }
    }

    #[cfg(debug_assertions)]
    fn debug_assert_fixpoint_queue_and_self_invariants(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        let imm_q = calc_alg_context
            .processing_data_box()
            .use_indi_imm_process_queue;
        debug_assert!(
            imm_q.is_none()
                || calc_alg_context
                    .process_context()
                    .indi_unsorted_proc_queue(imm_q)
                    .is_empty(),
            "fixpoint reached with non-empty individual_immediately_processing_queue"
        );
        let indi_vec = calc_alg_context
            .processing_data_box()
            .individual_process_node_vector();
        let indi_start = indi_vec.get_item_min_index();
        let indi_count = indi_vec.get_item_count();
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        for indi_idx in indi_start..indi_count {
            let node = indi_vec.get_data(indi_idx);
            if node.is_none() || node.index() >= pc.node_count() {
                continue;
            }
            let n = pc.node(node);
            if n.has_merged_into_individual_node_id()
                || n.has_purged_blocked_processing_restriction_flags()
                || n.use_succ_role_hash.is_none()
            {
                continue;
            }
            let con_set = n.use_reapply_con_label_set;
            if con_set.is_none() {
                continue;
            }
            let self_id = n.individual_node_id();
            let mut has_any_self_edge = false;
            {
                let mut it = pc.node_successor_role_iterator(node, self_id);
                if it.has_next() {
                    has_any_self_edge = true;
                }
            }
            if !has_any_self_edge {
                continue;
            }
            let mut con_des_it = pc
                .label_set(con_set)
                .get_adding_sorted_concept_description_linker();
            let mut walked = 0usize;
            while con_des_it.is_some()
                && con_des_it.index() < pc.con_desc_count()
                && walked <= pc.con_desc_count()
            {
                let des = pc.con_desc(con_des_it);
                let concept = des.get_concept();
                if des.is_negated()
                    && concept.is_some()
                    && concept.index() < onto.concept_count() as usize
                    && onto.concept(concept).get_operator_code()
                        == super::super::model::op::CCSELF
                {
                    let role = onto.concept(concept).get_role();
                    let mut it = pc.node_successor_role_iterator(node, self_id);
                    while it.has_next() {
                        let e = it.next(true);
                        if e.is_some() {
                            debug_assert!(
                                pc.edge(e).get_link_role() != role,
                                "fixpoint reached with negated CCSELF(role={}) on node id={} despite live self-edge",
                                role.raw,
                                self_id
                            );
                        }
                    }
                }
                con_des_it = des.get_next_concept_descriptor();
                walked += 1;
            }
        }
    }

    #[cfg(debug_assertions)]
    fn debug_assert_native_backend_fixpoint_invariants(
        &self,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) {
        let indi_vec = calc_alg_context
            .processing_data_box()
            .individual_process_node_vector();
        let indi_start = indi_vec.get_item_min_index();
        let indi_count = indi_vec.get_item_count();
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        for indi_idx in indi_start..indi_count {
            let node = indi_vec.get_data(indi_idx);
            if node.is_none() || node.index() >= pc.node_count() {
                continue;
            }
            let n = pc.node(node);
            if n.has_merged_into_individual_node_id()
                || n.has_purged_blocked_processing_restriction_flags()
            {
                continue;
            }
            let Some(tag) = self.native_association_tag(node, calc_alg_context) else {
                continue;
            };
            if n.has_disjoint_role_connections() {
                debug_assert!(
                    !self.has_unmaterialized_native_role_assertions(node, calc_alg_context),
                    "fixpoint reached with disjoint-role connections and unmaterialized native assertions on nominal tag {}",
                    tag
                );
            }
            let Some(replay) = self.native_nominal_backend_replay.get(&tag) else {
                continue;
            };
            let con_set = n.use_reapply_con_label_set;
            if con_set.is_none() {
                continue;
            }
            let mut con_des_it = pc
                .label_set(con_set)
                .get_adding_sorted_concept_description_linker();
            let mut walked = 0usize;
            while con_des_it.is_some()
                && con_des_it.index() < pc.con_desc_count()
                && walked <= pc.con_desc_count()
            {
                let des = pc.con_desc(con_des_it);
                let concept = des.get_concept();
                if des.is_negated()
                    && concept.is_some()
                    && concept.index() < onto.concept_count() as usize
                    && onto.concept(concept).get_operator_code()
                        == super::super::model::op::CCSELF
                {
                    let role = onto.concept(concept).get_role();
                    debug_assert!(
                        !replay.cached_neighbour_roles.iter().any(
                            |&(nb, cached_role, inversed, deterministic)| {
                                nb == tag && cached_role == role && !inversed && deterministic
                            }
                        ),
                        "fixpoint reached with negated CCSELF(role={}) on nominal tag {} despite deterministic cached self-edge",
                        role.raw,
                        tag
                    );
                    debug_assert!(
                        !self.native_asserted_role_edge(node, role, tag, calc_alg_context),
                        "fixpoint reached with negated CCSELF(role={}) on nominal tag {} despite asserted self-edge",
                        role.raw,
                        tag
                    );
                }
                con_des_it = des.get_next_concept_descriptor();
                walked += 1;
            }
        }
    }
}

#[cfg(all(test, debug_assertions))]
mod r3_phantom_clash_assert_tests {
    use super::super::super::model::concept::Concept;
    use super::super::super::model::individual::Individual;
    use super::super::super::model::op::CCATOM;
    use super::super::super::model::substrate::Id;
    use super::super::super::process::node::{IndividualProcessNode, IndividualType};
    use super::super::algorithm::CompletionTaskHandleAlgorithm;
    use super::super::context::CalculationAlgorithmContextBase;

    fn setup_clashing_nominal(
        ddb_backjumping: bool,
        build_dependencies: bool,
        inject_phantom: bool,
    ) -> (CompletionTaskHandleAlgorithm, CalculationAlgorithmContextBase) {
        let mut algo = CompletionTaskHandleAlgorithm::new();
        algo.conf_dependency_backjumping = ddb_backjumping;
        algo.conf_dependency_backtracking = ddb_backjumping;
        algo.conf_build_dependencies = build_dependencies;
        let mut ctx = CalculationAlgorithmContextBase::new();

        let mut c = Concept::new();
        c.set_concept_tag(10).set_operator_code(CCATOM);
        let con_a = ctx.ontology_arenas_mut().alloc_concept(c);

        let ind = ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(0));
        let mut node = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut()
            .node_mut(node)
            .set_individual_node_id(0)
            .set_individual_type(IndividualType::Nominal)
            .set_nominal_individual(ind);
        ctx.processing_data_box_mut()
            .individual_process_node_vector_mut()
            .set_data(0, node);

        if inject_phantom {
            let _ = algo.create_new_temporary_nominal_individual(15, &mut ctx);
        }

        let tp = if build_dependencies {
            ctx.get_or_create_base_dependency_track_point()
        } else {
            Id::NONE
        };
        algo.add_concept_to_individual(con_a, false, &mut node, tp, false, true, &mut ctx);
        algo.add_concept_to_individual(con_a, true, &mut node, tp, false, true, &mut ctx);
        assert!(ctx.has_pending_signal(), "A and ¬A must raise a clash");
        (algo, ctx)
    }

    /// Kills `A60_M08` on the `chrono-exhausted` final-clash exit.
    #[test]
    #[should_panic(expected = "temporary phantom nominal")]
    fn final_clash_chrono_exhausted_panics_on_temporary_phantom_nominal() {
        let _test_env = crate::test_env::read();
        let (mut algo, mut ctx) = setup_clashing_nominal(false, false, true);
        let _ = algo.run_completion_on(&mut ctx);
    }

    /// Kills `A60_M08` on the `ddb-root-cancel` final-clash exit.
    #[test]
    #[should_panic(expected = "temporary phantom nominal")]
    fn final_clash_ddb_root_cancel_panics_on_temporary_phantom_nominal() {
        let _test_env = crate::test_env::read();
        let (mut algo, mut ctx) = setup_clashing_nominal(true, true, true);
        let _ = algo.run_completion_on(&mut ctx);
    }

    /// Kills `A60_M08` on the `ddb-exhausted` final-clash exit.
    #[test]
    #[should_panic(expected = "temporary phantom nominal")]
    fn final_clash_ddb_exhausted_panics_on_temporary_phantom_nominal() {
        let _test_env = crate::test_env::read();
        // Verify first without phantom that this configuration reaches `ddb-exhausted`
        // (clash with `ddb_root_cancelled == false`), not `ddb-root-cancel`.
        let (mut clean_algo, mut clean_ctx) = setup_clashing_nominal(true, false, false);
        assert!(!clean_algo.run_completion_on(&mut clean_ctx));
        assert!(
            !clean_algo.ddb_root_cancelled,
            "ddb-exhausted control must not set ddb_root_cancelled"
        );
        let (mut algo, mut ctx) = setup_clashing_nominal(true, false, true);
        let _ = algo.run_completion_on(&mut ctx);
    }

    /// Verifies that a clash-free fixpoint also catches a fabricated temporary nominal.
    #[test]
    #[should_panic(expected = "temporary phantom nominal")]
    fn fixpoint_panics_on_temporary_phantom_nominal() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();
        let _ = algo.create_new_temporary_nominal_individual(15, &mut ctx);
        let _ = algo.run_completion_on(&mut ctx);
    }
}
