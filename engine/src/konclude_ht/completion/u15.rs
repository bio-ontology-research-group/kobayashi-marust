//! `completion::u15` — port unit #15 of the completion task-handle algorithm
//! (Merge handling family).
//!
//! Ports seven methods of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`:
//!   - `mergeIndividualNodeInto`                                                  (.cpp 21010–21562)
//!   - `visitIndividualsRelevantMergingsBackendSynchronisationDataIndividuals`    (.cpp 23036–23083)
//!   - `visitNewlyMergedIndividualsBackendSynchronisationData` (hash overload)    (.cpp 23089–23110)
//!   - `visitNewlyMergedIndividualsBackendSynchronisationData` (linker overload)  (.cpp 23118–23142)
//!   - `visitNewlyMergedOnlyDeterministicRepresentativeIndividualsBackendSynchronisationData` (.cpp 23144–23155)
//!   - `testIndividualNodeBackendCacheNewMergings`                                (.cpp 25849–25888)
//!   - `testIndividualNodeBackendCacheSameMergedBlockingCritical`                 (.cpp 26007–26032)
//!
//! KONCLUDE-PORT-NOTE[ownership]: C++ threads the per-thread
//! `CCalculationAlgorithmContextBase*` through every method; the port passes it as
//! an explicit `&mut CalculationAlgorithmContextBase` parameter (it owns the single
//! `ProcessingDataBox` and the per-test `ProcessContext` arenas).
//! `CIndividualProcessNode*` becomes a `NodeId`, `CDependencyTrackPoint*` a
//! `TrackPointId`. Node accessors resolve as `ctx.used_process_context().node(id)`
//! per the W3.5 convention.
//!
//! KONCLUDE-PORT-NOTE[api]: six of the seven methods are the **backend
//! representative-memory cache synchronisation** subsystem
//! (`CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData`,
//! `CBackendRepresentativeMemoryCacheIndividualAssociationData`,
//! `CBackendRepresentativeMemoryLabelCacheItem`, `mBackendCacheHandler`) plus the
//! intrusive `CXLinker<…>` / `CPROCESSHASH<…>` chains and `std::function` visitor
//! callbacks. That entire subsystem is the W6 Cache layer (not yet ported), so per
//! the porting plan their bodies are `W6-DEFER[api]` stubs: the faithful control
//! flow is recorded, the visitor signatures + structure are preserved, and every
//! cache/linker dereference is a marked stub. EXCEPTION: the `CXLinker` overload of
//! `visitNewlyMergedIndividualsBackendSynchronisationData` and its
//! `…OnlyDeterministicRepresentative…` wrapper are LIVE — their linkers are the
//! process-side `Vec<NodeId>` of `IndividualNodeBackendCacheSynchronisationData`,
//! which the u20 criticality predicates depend on. `mergeIndividualNodeInto` is the core
//! merge driver (not a Cache helper) but is `PORT-PENDING` for the same structural
//! reason `takeNextProcessIndividual` (u02) is: 553 lines dispatching ~15 not-yet-
//! ported sibling helpers from other units plus unported satellite-container
//! iterators — its full phase sequence is recorded in the doc comment for the
//! eventual reconcile.

#![allow(dead_code, unused_variables, unused_mut)]

use super::super::model::individual::{ReverseRoleAssertion, RoleAssertion};
use super::super::model::op::{CCATLEAST, CCATMOST};
use super::super::model::substrate::Cint64;
use super::super::model::RoleId;
use super::super::process::distinct::DistinctHashId;
use super::super::process::edge::DistinctEdge;
use super::super::process::node::IndividualProcessNode;
use super::super::process::stubs::{
    AdditionalProcessDataAssertionsLinker, AdditionalProcessRoleAssertionsLinker,
    ProcessAssertedDataLiteralLinker,
};
use super::super::process::{ConDescId, NodeId, TrackPointId};
use super::context::CalculationAlgorithmContextBase;

impl super::algorithm::CompletionTaskHandleAlgorithm {
    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::mergeIndividualNodeInto`.
    ///
    /// PARTIALLY PORTED (2026-06-30 merge-core wave): the 553-line merge driver.
    /// The phases whose dependencies now exist are ported with faithful control flow
    /// — the marking sibling (phase 1), the node setters (phase 3), the DISTINCT
    /// relocation (phase 8), the prune/flag-propagation (phase 9), the
    /// assertion-linker relocation (phase 11), and the final
    /// `propagateIndividualNodeModified` + `addIndividualToProcessingQueue` (phase
    /// 13). The phases that still bottom out in stub/missing facilities are kept as
    /// structured inline DEFER markers, each naming the exact gap:
    ///   - phase 2  completion-graph cache → `mCompGraphCacheHandler` /
    ///     `clearCompletionGraphCaching` are the unported W6 Cache layer;
    ///   - phase 4  concept-label merge → the `ReapplyConceptLabelSet` iterator
    ///     constructor, `containsConcept`, and `getConceptCount` are live; the
    ///     phase body is still deferred until the whole label-merge branch is
    ///     wired through the existing dependency/add-concept helpers;
    ///   - phase 5  connection-link relocation → the iterator surface exists but
    ///     still awaits the threaded successor-role hash backends, and the nominal
    ///     neighbour backend-expansion is the W6 Cache layer;
    ///   - phase 6  nominal `IndividualMergingHash` → the merging hash is live,
    ///     but the `CCondensedReapplyQueueIterator` drain is still missing;
    ///   - phase 7  minimize-merging ancestor-link repoint → accessor surface is
    ///     live, but the phase depends on phase 5's per-merge dependency map;
    ///   - phase 10 exact-nominal connection set → live;
    ///   - phase 12 backend-cache sync transfer → the W6 Cache layer.
    /// The complete phase sequence (the C++ control flow is linear, phase after
    /// phase) is recorded below and mirrored 1:1 in the body:
    ///
    ///  0. `STATINC(INDINODEMERGECOUNT)`; debug model-string capture (debug-only).
    ///  1. `markIndividualNodeBackendNonConceptSetRelatedAndNeighbourLabelRelatedProcessing`
    ///     on both `mergeIntoIndividualNode` and `individual`.
    ///  2. completion-graph-cache fixup: if `mCompGraphCacheHandler &&
    ///     mConfCompletionGraphCaching` and `individual` is a nominal node merged
    ///     into a non-nominal, and it is not caching-invalidated and ≤
    ///     `getMaxCompletionGraphCachedIndividualNodeID()`, mark
    ///     `PRFCOMPLETIONGRAPHCACHEDNODELOCATED`, clear
    ///     `PRFRETESTCOMPLETIONGRAPHCACHEDDUEDIRECTMODIFIED`, `clearCompletionGraphCaching`.
    ///  3. `mergeIntoIndividualNode->setLastMergedIntoIndividualNode(individual)`;
    ///     `individual->setMergedDependencyTrackPoint(mergeDepTrackPoint)`;
    ///     `newLinksAdded = false`.
    ///  4. MERGE CONCEPT LABEL SET: take `individual`'s `ReapplyConceptLabelSet`; if
    ///     present, compare its concept count against `mergeIntoIndividualNode`'s
    ///     (scaled by `mMapComparisonDirectLookupFactor`) to pick the direct-lookup
    ///     branch vs the merge-walk branch; for each concept not already present,
    ///     `createMERGEDCONCEPTDependency` + `addConceptToIndividual(…,false,true,…)`
    ///     (`STATINC(INDINODEMERGECONCEPTSADDCOUNT)`).
    ///  5. MOVE CONNECTED INCOMING LINKS: over `individual`'s `ConnectionSuccessorSet`;
    ///     for each connected id — self-loop sub-branch (re-create role-succ links to
    ///     self) vs other-node sub-branch: nominal/ancestor/successor guard, optional
    ///     backend neighbour-expansion (`expandIndividualNeighbourNodeFromBackendCache`),
    ///     re-create forward + reverse role-succ links (`createNewIndividualsLinkReapplyed`,
    ///     dedup via `depTrackPointHash` + `createMERGEDLINKDependency`), re-create
    ///     forward + reverse negation/disjoint links (`createIndividualNodeNegationLink`),
    ///     remove the old links/disjoints/connection on `locConnIndi`.
    ///  6. NOMINAL MERGE BOOKKEEPING: if `individual` is nominal, promote
    ///     `mergeIntoIndividualNode` to `NOMINALINDIVIDUALTYPE` + copy nominal indi;
    ///     merge the `IndividualMergingHash` (init-from / per-entry add with
    ///     `createMERGEDINDIVIDUALDependency` + reapply-queue drain via
    ///     `applyReapplyQueueConcepts`); self-id merging-hash entry when
    ///     `nominalIndividual->getIndividualID() == -individual->getIndividualNodeID()`.
    ///  7. inherit `mergeIntoIndividualNode->getDependencyTrackPoint()` from the
    ///     `depTrackPointHash` if unset; if `mConfMinimizeMerging`, re-point the
    ///     ancestor link (`getAncestorLink` / `getRoleSuccessorToIndividualLink`).
    ///  8. ADD DISTINCT INFORMATION: over `individual`'s `DistinctHash`; relocate each
    ///     distinct edge to `mergeIntoIndividualNode` (`createMERGEDLINKDependency` +
    ///     new `CDistinctEdge`, `STATINC` distinct/creation), notify the datatype
    ///     handler of distinct changes.
    ///  9. PRUNE: `individual->setMergedIntoIndividualNodeID(mergeInto…ID)`;
    ///     `pruneSuccessors(individual,…)`; propagate `PRFINVALIDBLOCKINGORCACHING`.
    /// 10. if `mConfExactNominalDependencyTracking` and both nominal, copy
    ///     `SuccessorNominalConnectionSet` + the own nominal id into
    ///     `mergeIntoIndividualNode` (`addSuccessorConnectionToNominal`).
    /// 11. RELOCATE ASSERTION LINKERS: role-assertion + reverse, additional
    ///     role-assertion, init-concept, data-assertion + additional data-assertion,
    ///     asserted-data-literal linkers — each re-allocated onto `mergeIntoIndividualNode`
    ///     (with `createMERGEDINDIVIDUALDependency` for the additional ones),
    ///     `newLinksAdded = true`.
    /// 12. backend-sync transfer: if `mergeIntoIndividualNode` / `individual` carry
    ///     `PRFSYNCHRONIZEDBACKEN…` flags, `newLinksAdded = true`; if `individual`
    ///     has backend-cache sync data and `mergeIntoIndividualNode` does not, clone
    ///     it (`setIndividualBackendCacheSynchronisationData`,
    ///     `addIndividualToBackendIndirectCompatibilityExpansionQueue`).
    /// 13. if `newLinksAdded`, `propagateIndividualNodeModified`;
    ///     `addIndividualToProcessingQueue(mergeIntoIndividualNode)`; debug capture.
    /// Relocate `pred`'s role links that point at `from` onto `into` — the
    /// ht-scoped core of Konclude's merge phase 5 (cpp 21203–21232: per-link
    /// `createMERGEDLINKDependency` + `createNewIndividualsLinkReapplyed`).
    /// The install goes through `ht_install_role_successor_edge`, which fires
    /// the role reapply queues over the fresh link (the `…Reapplyed` part) —
    /// without this the predecessor LOSES its successor on a ≤n merge and
    /// successor-side recognitions (`D ⊑ ∀R⁻.E`) can never reach it again.
    /// Returns true iff a link was created.
    pub fn ht_relocate_incoming_links(
        &mut self,
        pred: NodeId,
        from: NodeId,
        into: NodeId,
        merge_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if pred.is_none() || from == into {
            return false;
        }
        // Merging a successor into its own predecessor (`pred == into`)
        // turns every `pred→from` link into a self link of `into`
        // (Konclude phase 5: `createNewIndividualsLinkReapplyed(creator,
        // locConnIndi = mergeInto, mergeInto, role)`, and the reverse loop
        // re-creates the inverse self link). The reapply queues then fire
        // `∀`, `¬∃R.Self` and number restrictions over the self link.
        let self_loop = pred == into;
        let from_id = calc_alg_context
            .process_context()
            .node(from)
            .individual_node_id();
        // snapshot (role, link dep track point, created by `pred`) of every
        // pred→from link.
        let links: Vec<(super::super::model::RoleId, TrackPointId, bool)> = {
            let pc = calc_alg_context.process_context();
            let mut it = pc.node_successor_role_iterator(pred, from_id);
            let mut v = Vec::new();
            while it.has_next() {
                let link = it.next(true);
                if link.is_none() {
                    continue;
                }
                let e = pc.edge(link);
                v.push((
                    e.get_link_role(),
                    e.get_dependency_track_point(),
                    pc.link_created_by(link, pred),
                ));
            }
            v
        };
        let mut links = links;
        if self_loop {
            let inverses: Vec<(super::super::model::RoleId, TrackPointId, bool)> = links.iter()
                .filter_map(|&(role, dep, by_pred)| {
                    let inverse = calc_alg_context.ontology_arenas().role(role).get_inverse_role();
                    inverse.is_some().then_some((inverse, dep, by_pred))
                })
                .collect();
            for entry in inverses {
                if !links.iter().any(|&(role, _, _)| role == entry.0) {
                    links.push(entry);
                }
            }
        }
        let mut added = false;
        for (role, link_dep_track_point, by_pred) in links {
            // hasRoleSuccessorToIndividual(role, into) — skip existing.
            let exists = self
                .ht_role_successor_links(pred, role, calc_alg_context)
                .iter()
                .any(|&(_, s)| s == into);
            if exists {
                continue;
            }
            // createMERGEDLINKDependency(newDtp, mergeInto, mergeDtp, prevLinkDtp)
            let mut new_dep_track_point = TrackPointId::NONE;
            let mut into_mut = into;
            self.create_merged_link_dependency(
                &mut new_dep_track_point,
                &mut into_mut,
                merge_dep_track_point,
                link_dep_track_point,
                calc_alg_context,
            );
            // createNewIndividualsLinkReapplyed (cpp 22355): the relocated
            // link's own disjoint-role negation edges, then the negation
            // check of `installIndividualNodeRoleLinkReapplied`. The reverse
            // loop of Konclude's phase 5 re-creates the mirrored `into→pred`
            // links; the Rust graph keeps the link at `pred` only, so the
            // mirrored negation edges and checks are performed here.
            if !self.ht_relocated_link_disjoint_roles(
                pred,
                into,
                role,
                new_dep_track_point,
                calc_alg_context,
            ) {
                return added;
            }
            // The creator stays the same: `pred`, or the merged node, for
            // which `into` stands now (cpp 21261-21264).
            self.ht_install_role_successor_edge_created_by(
                if by_pred { pred } else { into },
                pred,
                into,
                role,
                new_dep_track_point,
                calc_alg_context,
            );
            added = true;
            if calc_alg_context.has_pending_signal() {
                return added;
            }
        }
        // neg/disjoint links between `pred` and `from` (cpp 21226–21258):
        // re-created between `pred` and `into` under a MERGEDLINK dependency
        // through createIndividualNodeNegationLink, which clashes against an
        // existing positive link of the same role.
        self.ht_relocate_negation_links(pred, from, into, merge_dep_track_point, calc_alg_context);
        added
    }

    /// Disjoint-role processing of one relocated positive link
    /// `source --role--> destination`. Returns false if a clash was raised.
    pub(crate) fn ht_relocated_link_disjoint_roles(
        &mut self,
        source: NodeId,
        destination: NodeId,
        role: super::super::model::RoleId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let inverse = calc_alg_context.ontology_arenas().role(role).get_inverse_role();
        let mut orientations = vec![(source, destination, role)];
        if inverse.is_some() {
            orientations.push((destination, source, inverse));
        }
        for (from_node, to_node, link_role) in orientations {
            let disjoint = calc_alg_context
                .ontology_arenas()
                .role(link_role)
                .get_disjoint_role_list()
                .to_vec();
            if !disjoint.is_empty() {
                let (mut s, mut d) = (from_node, to_node);
                self.create_individual_node_disjoint_roles_links(
                    &mut s,
                    &mut d,
                    &disjoint,
                    dep_track_point,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return false;
                }
            }
            // installIndividualNodeRoleLink: a stored negation edge for this
            // role towards the destination clashes with the new link.
            let destination_id = calc_alg_context
                .process_context()
                .node(to_node)
                .individual_node_id();
            let negative = calc_alg_context
                .process_context()
                .node_disjoint_successor_role_link(from_node, link_role, destination_id);
            if negative.is_some() {
                let negative_dep = calc_alg_context
                    .process_context()
                    .disjoint_edge(negative)
                    .get_dependency_track_point();
                // Konclude allocates the link before this test; the clash
                // carries the link and the negation edge.
                let mut edge = super::super::process::edge::IndividualLinkEdge::new();
                edge.creator = from_node;
                edge.set_source_individual(from_node);
                edge.set_destination_individual(to_node);
                edge.set_link_role(link_role);
                edge.set_dependency_track_point(dep_track_point);
                let link = calc_alg_context.process_context_mut().alloc_edge(edge);
                let mut clash = self.create_clashed_individual_link_descriptor(
                    super::super::process::ClashDescId::NONE,
                    link,
                    dep_track_point,
                    calc_alg_context,
                );
                clash = self.create_clashed_negation_disjoint_descriptor(
                    clash,
                    negative,
                    negative_dep,
                    calc_alg_context,
                );
                calc_alg_context.raise_clash(clash);
                return false;
            }
        }
        true
    }

    /// Relocate the negation edges between `pred` and the merged-away
    /// `from` onto `into` (Konclude merge phase 5, neg/disjoint part).
    pub(crate) fn ht_relocate_negation_links(
        &mut self,
        pred: NodeId,
        from: NodeId,
        into: NodeId,
        merge_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if pred.is_none() || from == into {
            return;
        }
        let (pred_id, from_id, into_id) = {
            let pc = calc_alg_context.process_context();
            (
                pc.node(pred).individual_node_id(),
                pc.node(from).individual_node_id(),
                pc.node(into).individual_node_id(),
            )
        };
        let plan = if pred == from {
            // self edges of the merged node become self edges of `into`.
            vec![(self.ht_negation_edges(from, from_id, calc_alg_context), into, into, into_id)]
        } else {
            // connected → merged: pred→from becomes pred→into, and
            // merged → connected: from→pred becomes into→pred.
            let pred = if pred == into { into } else { pred };
            let pred_id = if pred == into { into_id } else { pred_id };
            vec![
                (self.ht_negation_edges(pred, from_id, calc_alg_context), pred, into, into_id),
                (self.ht_negation_edges(from, pred_id, calc_alg_context), into, pred, pred_id),
            ]
        };
        for (relocations, source, destination, destination_id) in plan {
            for (negative, role) in relocations {
                if calc_alg_context
                    .process_context()
                    .node_has_negation_disjoint_to_individual_id(source, role, destination_id)
                {
                    continue;
                }
                let old_dep = calc_alg_context
                    .process_context()
                    .disjoint_edge(negative)
                    .get_dependency_track_point();
                let mut new_dep = TrackPointId::NONE;
                let mut into_mut = into;
                self.create_merged_link_dependency(
                    &mut new_dep,
                    &mut into_mut,
                    merge_dep_track_point,
                    old_dep,
                    calc_alg_context,
                );
                let (mut s, mut d) = (source, destination);
                self.create_individual_node_negation_link(
                    &mut s,
                    &mut d,
                    role,
                    new_dep,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
        }
    }

    /// Neighbours of `individual` (its predecessors from the connection-
    /// successor set and the destinations of its successor links), resolved
    /// to live nodes, in a deterministic order.
    pub(super) fn ht_live_neighbours(
        &mut self,
        individual: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Vec<NodeId> {
        let mut ids: Vec<Cint64> = Vec::new();
        {
            let pc = calc_alg_context.process_context();
            let conn = pc.node_connection_successor_set_existing(individual);
            if conn.is_some() {
                let mut it = pc.conn_succ_set(conn).get_connection_successor_iterator();
                while it.has_next() {
                    ids.push(it.next(true));
                }
            }
            let mut it = pc.node_successor_iterator(individual);
            while it.has_next() {
                let link = it.next_link(false);
                let id = it.next_individual_id(true);
                if link.is_some() {
                    ids.push(id);
                }
            }
        }
        ids.sort_unstable();
        ids.dedup();
        let own_id = calc_alg_context.process_context().node(individual).individual_node_id();
        let mut out = Vec::new();
        for id in ids {
            if id == own_id {
                continue;
            }
            let node = calc_alg_context
                .processing_data_box()
                .individual_process_node_vector()
                .get_data(id);
            if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
                continue;
            }
            let n = calc_alg_context.process_context().node(node);
            if n.has_merged_into_individual_node_id() || n.has_purged_blocked_processing_restriction_flags() {
                continue;
            }
            out.push(node);
        }
        out
    }

    /// `individual -> individual` links become `into -> into` links
    /// (cpp 21122–21148, unconditional in Konclude's walk).
    fn ht_relocate_self_links(
        &mut self,
        individual: NodeId,
        into: NodeId,
        merge_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut relocated = false;
        let own_id = calc_alg_context.process_context().node(individual).individual_node_id();
        let links: Vec<(super::super::model::RoleId, TrackPointId)> = {
            let pc = calc_alg_context.process_context();
            let mut it = pc.node_successor_role_iterator(individual, own_id);
            let mut v = Vec::new();
            while it.has_next() {
                let link = it.next(true);
                if link.is_some() {
                    let e = pc.edge(link);
                    v.push((e.get_link_role(), e.get_dependency_track_point()));
                }
            }
            v
        };
        for (role, link_dep_track_point) in links {
            if self
                .ht_role_successor_links(into, role, calc_alg_context)
                .iter()
                .any(|&(_, s)| s == into)
            {
                continue;
            }
            let mut new_dep_track_point = TrackPointId::NONE;
            let mut into_mut = into;
            self.create_merged_link_dependency(
                &mut new_dep_track_point,
                &mut into_mut,
                merge_dep_track_point,
                link_dep_track_point,
                calc_alg_context,
            );
            if !self.ht_relocated_link_disjoint_roles(into, into, role, new_dep_track_point, calc_alg_context) {
                return relocated;
            }
            self.ht_install_role_successor_edge(into, into, role, new_dep_track_point, calc_alg_context);
            relocated = true;
            if calc_alg_context.has_pending_signal() {
                return relocated;
            }
        }
        relocated
    }

    /// Merge phase 5, self-link and nominal arms (cpp 21122–21196). Self
    /// links of `individual` become self links of `into`. Every link between
    /// `individual` and a connected nominal node (or, when `individual` is a
    /// nominal, any connected node other than its own tree children, cpp
    /// 21155) moves onto `into` in both directions, through the reapplying
    /// link install; links between `individual` and `into` itself become self
    /// links of `into`. The ancestor arm is handled by the caller. Without
    /// this, a nominal's links to a node merged away by a ≤n / NI merge only
    /// point at the ghost, which `ht_role_successor_links` filters, so the
    /// nominal's ≤n and ∀ restrictions never see the merge target (fuzz case
    /// 1002: two r-predecessors of `a` under InverseFunctional(r) unmerged).
    fn ht_relocate_nominal_connections(
        &mut self,
        individual: NodeId,
        into: NodeId,
        ancestor: NodeId,
        merge_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let individual_nominal = calc_alg_context
            .process_context()
            .node(individual)
            .is_nominal_individual_node();
        let neighbours = self.ht_live_neighbours(individual, calc_alg_context);
        let mut relocated =
            self.ht_relocate_self_links(individual, into, merge_dep_track_point, calc_alg_context);
        if calc_alg_context.has_pending_signal() {
            return relocated;
        }
        for neighbour in neighbours {
            if neighbour == ancestor {
                continue;
            }
            let neighbour_nominal = calc_alg_context
                .process_context()
                .node(neighbour)
                .is_nominal_individual_node();
            if !individual_nominal && !neighbour_nominal {
                continue;
            }
            if individual_nominal && !neighbour_nominal {
                let mut child = neighbour;
                if self.get_ancestor_individual(&mut child, calc_alg_context) == individual {
                    continue;
                }
            }
            // neighbour -> individual becomes neighbour -> into
            // (`ht_relocate_incoming_links` builds self loops when
            // `neighbour == into`).
            let incoming_added = self.ht_relocate_incoming_links(
                neighbour,
                individual,
                into,
                merge_dep_track_point,
                calc_alg_context,
            );
            let mut neighbour_modified = incoming_added;
            relocated |= incoming_added;
            if calc_alg_context.has_pending_signal() {
                return relocated;
            }
            // and reverse: individual -> neighbour becomes into -> neighbour.
            let neighbour_id = calc_alg_context.process_context().node(neighbour).individual_node_id();
            let links: Vec<(super::super::model::RoleId, TrackPointId, bool)> = {
                let pc = calc_alg_context.process_context();
                let mut it = pc.node_successor_role_iterator(individual, neighbour_id);
                let mut v = Vec::new();
                while it.has_next() {
                    let link = it.next(true);
                    if link.is_some() {
                        let e = pc.edge(link);
                        v.push((
                            e.get_link_role(),
                            e.get_dependency_track_point(),
                            pc.link_created_by(link, neighbour),
                        ));
                    }
                }
                v
            };
            for (role, link_dep_track_point, by_neighbour) in links {
                if self
                    .ht_role_successor_links(into, role, calc_alg_context)
                    .iter()
                    .any(|&(_, s)| s == neighbour)
                {
                    continue;
                }
                let mut new_dep_track_point = TrackPointId::NONE;
                let mut into_mut = into;
                self.create_merged_link_dependency(
                    &mut new_dep_track_point,
                    &mut into_mut,
                    merge_dep_track_point,
                    link_dep_track_point,
                    calc_alg_context,
                );
                if !self.ht_relocated_link_disjoint_roles(
                    into,
                    neighbour,
                    role,
                    new_dep_track_point,
                    calc_alg_context,
                ) {
                    return relocated;
                }
                self.ht_install_role_successor_edge_created_by(
                    if by_neighbour { neighbour } else { into },
                    into,
                    neighbour,
                    role,
                    new_dep_track_point,
                    calc_alg_context,
                );
                relocated = true;
                neighbour_modified = true;
                if calc_alg_context.has_pending_signal() {
                    return relocated;
                }
            }
            if neighbour_modified && neighbour != into {
                let mut neighbour_mut = neighbour;
                self.propagate_individual_node_modified(&mut neighbour_mut, calc_alg_context);
                self.add_individual_to_processing_queue(neighbour_mut, calc_alg_context);
            }
        }
        relocated
    }

    /// Whether relocating an outgoing tree-child edge `from_ancestor -> child`
    /// onto `from_ancestor -> merge_into` (with `from_ancestor != merge_into`
    /// and `L(from_ancestor)` unchanged) is guaranteed to preserve every direct
    /// block `(w, from_ancestor)`.
    ///
    /// - Subset, equal, and pairwise blocking depend only on node labels and
    ///   incoming ancestor links, none of which change on `from_ancestor`.
    /// - Optimized blocking (`u19.rs`) B1/B2/B6 do not read `from_ancestor`'s
    ///   outgoing links; B3/B5 read them only when `from_ancestor` carries an
    ///   at-most (`CCATMOST` / negated `CCATLEAST`) restriction; B4 reads them
    ///   for existentials / `>=m` restrictions, and when `from_ancestor` has no
    ///   `>=2` restriction and nominal `merge_into` has no at-most restriction
    ///   (`nominal_bound_counts_copy(merge_into, from_ancestor) == false`), the
    ///   relocated live link `from_ancestor -> merge_into` counts and inherits `L(child) <= L(merge_into)` from phase 4,
    ///   preserving every `cardinality == 1` witness.
    fn ht_ancestor_link_relocation_preserves_blocking(
        &mut self,
        from_ancestor: NodeId,
        merge_into: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if self.opt_analogous_propagation_path_blocking {
            return false;
        }
        if !self.is_individual_node_valid_blocker(from_ancestor, calc_alg_context) {
            return false;
        }
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let anc_node = pc.node(from_ancestor);
        if !anc_node.has_partial_processing_restriction_flags(
            IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION,
        ) {
            return false;
        }
        if pc.node_has_blocking_follower(from_ancestor)
            || !anc_node.get_processing_blocked_individuals_linker().is_empty()
        {
            return false;
        }
        let into_node = pc.node(merge_into);
        if !into_node.is_nominal_individual_node() {
            return false;
        }
        // Scope the cardinality checks to the roles actually connecting
        // `from_ancestor` and `merge_into` (closed symmetrically under
        // super-roles and inverses). Cardinality restrictions on unrelated
        // roles (such as a global `FunctionalDataProperty`) cannot be affected
        // by relocating this link.
        let mut out_roles: Vec<RoleId> = Vec::new();
        let mut in_roles: Vec<RoleId> = Vec::new();
        let push_with_supers = |r: RoleId, dst: &mut Vec<RoleId>, opp: &mut Vec<RoleId>| {
            if r.is_some() && !dst.contains(&r) {
                dst.push(r);
                let ro = onto.role(r);
                for sr in ro.get_super_role_list() {
                    let target = if sr.negated { &mut *opp } else { &mut *dst };
                    if sr.target.is_some() && !target.contains(&sr.target) {
                        target.push(sr.target);
                    }
                }
                for sr in ro.get_indirect_super_role_list() {
                    let target = if sr.negated { &mut *opp } else { &mut *dst };
                    if sr.target.is_some() && !target.contains(&sr.target) {
                        target.push(sr.target);
                    }
                }
            }
        };
        // The blocking test compares the links of a blocker to a nominal with
        // the role disjointness axioms (`block_breaks_role_axioms`, u19).
        if !self.disjointness_roles_between(from_ancestor, merge_into, calc_alg_context).is_empty() {
            return false;
        }
        let into_id = into_node.individual_node_id();
        let anc_id = anc_node.individual_node_id();
        let mut out_it = pc.node_successor_role_iterator(from_ancestor, into_id);
        while out_it.has_next() {
            let link = out_it.next(true);
            if link.is_some() {
                push_with_supers(pc.edge(link).get_link_role(), &mut out_roles, &mut in_roles);
            }
        }
        let mut in_it = pc.node_successor_role_iterator(merge_into, anc_id);
        while in_it.has_next() {
            let link = in_it.next(true);
            if link.is_some() {
                push_with_supers(pc.edge(link).get_link_role(), &mut in_roles, &mut out_roles);
            }
        }
        let mut oi = 0;
        let mut ii = 0;
        while oi < out_roles.len() || ii < in_roles.len() {
            while oi < out_roles.len() {
                let ro = onto.role(out_roles[oi]);
                oi += 1;
                push_with_supers(ro.get_inverse_role(), &mut in_roles, &mut out_roles);
                for inv in ro.get_inverse_role_list() {
                    push_with_supers(inv.target, &mut in_roles, &mut out_roles);
                }
            }
            while ii < in_roles.len() {
                let ro = onto.role(in_roles[ii]);
                ii += 1;
                push_with_supers(ro.get_inverse_role(), &mut out_roles, &mut in_roles);
                for inv in ro.get_inverse_role_list() {
                    push_with_supers(inv.target, &mut out_roles, &mut in_roles);
                }
            }
        }
        // If any affected outgoing or incoming role is functional or
        // inverse-functional, or if `from_ancestor` is a probe root (so the
        // NN-rule does not convert it to a nominal) and any affected incoming
        // role carries an at-most restriction anywhere in the ontology, fall
        // back to full blocker reactivation.
        let anc_is_root = anc_node.ancestor_link.is_none();
        for &r in &out_roles {
            let ro = onto.role(r);
            if ro.is_functional() || ro.is_inverse_functional() {
                return false;
            }
        }
        for &r in &in_roles {
            let ro = onto.role(r);
            if ro.is_functional()
                || ro.is_inverse_functional()
                || (anc_is_root && self.role_has_any_atmost_in_ontology(onto, r))
            {
                return false;
            }
        }
        let anc_labels = [anc_node.use_reapply_con_label_set, anc_node.reapply_con_label_set];
        for (idx, &anc_label) in anc_labels.iter().enumerate() {
            if anc_label.is_none() || (idx == 1 && anc_label == anc_labels[0]) {
                continue;
            }
            let mut it = pc
                .label_set(anc_label)
                .get_concept_label_set_iterator(false, false, false);
            while it.has_next() {
                let cd = it.next(true, pc);
                if cd.is_none() {
                    continue;
                }
                let d = pc.con_desc(cd);
                let neg = d.is_negated();
                let c = onto.concept(d.get_concept());
                let op = c.get_operator_code();
                if ((!neg && op == CCATMOST)
                    || (neg && op == CCATLEAST)
                    || (!neg && op == CCATLEAST && c.get_parameter() > 1)
                    || (neg && op == CCATMOST && c.get_parameter() >= 1))
                    && out_roles.contains(&c.get_role())
                {
                    return false;
                }
            }
        }
        let into_labels = [into_node.use_reapply_con_label_set, into_node.reapply_con_label_set];
        for (idx, &into_label) in into_labels.iter().enumerate() {
            if into_label.is_none() || (idx == 1 && into_label == into_labels[0]) {
                continue;
            }
            let mut it = pc
                .label_set(into_label)
                .get_concept_label_set_iterator(false, false, false);
            while it.has_next() {
                let cd = it.next(true, pc);
                if cd.is_none() {
                    continue;
                }
                let d = pc.con_desc(cd);
                let neg = d.is_negated();
                let c = onto.concept(d.get_concept());
                let op = c.get_operator_code();
                if ((!neg && op == CCATMOST) || (neg && op == CCATLEAST))
                    && in_roles.contains(&c.get_role())
                {
                    return false;
                }
            }
        }
        true
    }

    pub fn merge_individual_node_into(
        &mut self,
        merge_into_individual_node: NodeId,
        individual: NodeId,
        merge_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // A representative-cache expansion block is valid only for the exact
        // cached concept/neighbour state. Konclude invalidates both
        // synchronization records before merging and carries the assertions
        // under the merge dependency. Do the same before phase 1 mutates
        // either completion node.
        self.invalidate_native_nominal_backend_blocking(
            merge_into_individual_node,
            calc_alg_context,
        );
        self.invalidate_native_nominal_backend_blocking(individual, calc_alg_context);
        if super::graph_dump_enabled() {
            let pc = calc_alg_context.process_context();
            eprintln!(
                "MERGE {} into {} (flags {:#x} / {:#x}) dep={:?}",
                pc.node(individual).individual_node_id(),
                pc.node(merge_into_individual_node).individual_node_id(),
                pc.node(individual).processing_restriction_flags,
                pc.node(merge_into_individual_node).processing_restriction_flags,
                merge_dep_track_point
            );
        }

        // ---- phase 0: statistics + debug captures -------------------------------
        // STATINC(INDINODEMERGECOUNT, calcAlgContext);
        // (statistics gathering is a not-yet-ported subsystem; see u02 precedent.)
        // KONCLUCE_TASK_ALGORITHM_*_DEBUGGING model-string capture — debug-only, omitted.

        // ---- phase 1: mark both nodes backend-non-concept/neighbour-label related --
        self.mark_individual_node_backend_non_concept_set_related_and_neighbour_label_related_processing(
            merge_into_individual_node,
            calc_alg_context,
        );
        self.mark_individual_node_backend_non_concept_set_related_and_neighbour_label_related_processing(
            individual,
            calc_alg_context,
        );

        // ---- phase 2: completion-graph-cache fixup (nominal→non-nominal merge) ----
        // W6-DEFER[api]: `mCompGraphCacheHandler && mConfCompletionGraphCaching` gate +
        //   `clearCompletionGraphCaching(individual, …)` are the unported W6 Cache layer.
        //   The faithful guard, kept for the eventual un-defer:
        //   if mCompGraphCacheHandler && self.conf_completion_graph_caching
        //       && ctx.node(individual).is_nominal_individual_node()
        //       && !ctx.node(merge_into).is_nominal_individual_node() {
        //     if !indi.has_partial(PRFCOMPLETIONGRAPHCACHINGINVALIDATED)
        //         && indi.individual_node_id() <= ctx.max_completion_graph_cached_individual_node_id() {
        //       indi.add(PRFCOMPLETIONGRAPHCACHEDNODELOCATED);
        //       if indi.has_partial(PRFRETESTCOMPLETIONGRAPHCACHEDDUEDIRECTMODIFIED) {
        //         indi.clear(PRFRETESTCOMPLETIONGRAPHCACHEDDUEDIRECTMODIFIED); }
        //       self.clear_completion_graph_caching(individual, ctx);  // W6
        //     }
        //   }

        // ---- phase 3: link the two nodes + reset newLinksAdded -------------------
        {
            let pc = calc_alg_context.process_context_mut();
            pc.node_mut(merge_into_individual_node)
                .set_last_merged_into_individual_node(individual);
            pc.node_mut(individual)
                .set_merged_dependency_track_point(merge_dep_track_point);
        }
        let mut new_links_added = false;

        // The C++ `CPROCESSINGHASH<CDependencyTrackPoint*,CDependencyTrackPoint*>
        // depTrackPointHash` dedups the per-merge link dependency track points; it is
        // consulted in phases 5 and 7. Only phases 5/7 use it and both are deferred,
        // so it is not materialised yet (kept as a note for the un-defer wave).

        // ---- phase 4: merge the concept label set (PORTED) ------------------------
        // cpp 21077–21141: every concept of `individual`'s label whose TAG is not yet
        // in `merge_into`'s label is added under a MERGEDCONCEPT dependency.
        // Konclude's contains test is `containsConcept(concept, nullptr)` — ANY
        // polarity — because a cross-polarity pair is caught BEFORE the merge by
        // `isIndividualNodesMergeable` → `isLabelConceptClashSet` (cpp 20714/20867).
        // KONCLUDE-PORT-NOTE[api]: the C++ picks direct-lookup vs sorted merge-walk
        // purely as a map-size heuristic (mMapComparisonDirectLookupFactor); the port
        // always direct-looks-up — identical insertions either way.
        let _ = self.map_comparison_direct_lookup_factor;
        let adding_concept_label_set = calc_alg_context
            .process_context()
            .node(individual)
            .use_reapply_con_label_set;
        if adding_concept_label_set.is_some() {
            // snapshot (conDes, depTrackPoint) — the iterator borrows the context
            // immutably while add_concept_to_individual mutates it.
            let adding: Vec<(ConDescId, TrackPointId)> = {
                let pc = calc_alg_context.process_context();
                let ls = pc.label_set(adding_concept_label_set);
                let mut it = ls.get_concept_label_set_iterator(true, true, false);
                let mut v = Vec::new();
                while it.has_next() {
                    let cd = it.get_concept_descriptor();
                    if cd.is_some() {
                        v.push((cd, it.get_dependency_track_point(pc)));
                    }
                    it.move_next(pc);
                }
                v
            };
            let merge_into_label_set = calc_alg_context
                .process_context_mut()
                .node_reapply_concept_label_set(merge_into_individual_node);
            for (con_des, con_dep_track_point) in adding {
                let (concept, negation) = {
                    let pc = calc_alg_context.process_context();
                    (
                        pc.con_desc(con_des).get_concept(),
                        pc.con_desc(con_des).is_negated(),
                    )
                };
                // containsConcept(concept, nullptr) — ANY polarity, tag-RESOLVED
                // (ls1::has_concept is a W2-DEFER stub; see u35 resolved helpers).
                // Should the target have gained the complement since that test,
                // the concept is added all the same and raises the clash.
                let mut contained_negated = false;
                let contained = self.contains_individual_node_concept_label(
                    merge_into_label_set,
                    concept,
                    Some(&mut contained_negated),
                    calc_alg_context,
                );
                if !contained || contained_negated != negation {
                    // STATINC(INDINODEMERGECONCEPTSADDCOUNT)
                    let mut new_dep_track_point = TrackPointId::NONE;
                    let mut merge_into_mut = merge_into_individual_node;
                    self.create_merged_concept_dependency(
                        &mut new_dep_track_point,
                        &mut merge_into_mut,
                        con_des,
                        merge_dep_track_point,
                        con_dep_track_point,
                        calc_alg_context,
                    );
                    self.add_concept_to_individual(
                        concept,
                        negation,
                        &mut merge_into_mut,
                        new_dep_track_point,
                        false,
                        true,
                        calc_alg_context,
                    );
                    // the C++ insert-clash THROWS out of the merge — mirror via the
                    // pending signal (caller handles it like the exception).
                    if calc_alg_context.has_pending_signal() {
                        return;
                    }
                }
            }
        }

        // ---- phase 5: move connected incoming links (PORTED, ancestor-scoped) ----
        // Konclude's outer walk covers `individual`'s ConnectionSuccessorSet; for a
        // BLOCKABLE tree node the processed entries reduce to the tree PREDECESSOR
        // (the `individual->isIndividualAncestor(locConnIndi)` arm) — children fail
        // every arm and are handled by prune + re-derivation from the unioned label.
        // The ht layer maintains no connection-successor sets, so the port relocates
        // from the ancestor directly (the ≤n-merge caller additionally relocates from
        // the counted parent; see `ht_apply_atmost_merge`). The old predecessor→
        // `individual` links stay in the hashes — `ht_role_successor_links` filters
        // merged/purged ghosts, realising Konclude's `removeIndividualLink`.
        {
            let mut individual_mut = individual;
            let from_ancestor = self.get_ancestor_individual(&mut individual_mut, calc_alg_context);
            if from_ancestor.is_some() {
                let anc_added = self.ht_relocate_incoming_links(
                    from_ancestor,
                    individual,
                    merge_into_individual_node,
                    merge_dep_track_point,
                    calc_alg_context,
                );
                new_links_added |= anc_added;
                if anc_added && from_ancestor != merge_into_individual_node {
                    let mut anc_mut = from_ancestor;
                    let preserve_blocked = self.ht_ancestor_link_relocation_preserves_blocking(
                        from_ancestor,
                        merge_into_individual_node,
                        calc_alg_context,
                    );
                    self.propagate_individual_node_modified_ex(
                        &mut anc_mut,
                        !preserve_blocked,
                        calc_alg_context,
                    );
                    self.add_individual_to_processing_queue(anc_mut, calc_alg_context);
                }
            }
            if calc_alg_context.has_pending_signal() {
                return;
            }
            // The self-link and nominal arms of the same walk (cpp 21122–21196):
            // see `ht_relocate_nominal_connections`.
            new_links_added |= self.ht_relocate_nominal_connections(
                individual,
                merge_into_individual_node,
                from_ancestor,
                merge_dep_track_point,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
        }
        // neg/disjoint links (cpp 21226–21258): Konclude re-creates them for
        // every connected node it keeps (nominals, the ancestor, successors of
        // the merge target). Negation edges are stored mirrored at both
        // endpoints, so `individual`'s own disjoint hash lists every node it
        // shares one with. Relocate them all except those to `individual`'s
        // own tree children, which `pruneSuccessors` below discards. A kept
        // negation edge is an entailed fact about the merged element, so
        // keeping more of them than Konclude's guard never admits a model
        // Konclude rejects.
        if calc_alg_context.process_context().node(individual).has_disjoint_role_connections() {
            let neighbours: Vec<Cint64> = {
                let pc = calc_alg_context.process_context();
                let hash = pc.node(individual).use_disjoint_succ_role_hash;
                if hash.is_some() { pc.disjoint_succ_role_hash(hash).successor_ids() } else { Vec::new() }
            };
            for neighbour_id in neighbours {
                let neighbour = calc_alg_context
                    .processing_data_box()
                    .individual_process_node_vector()
                    .get_data(neighbour_id);
                if neighbour.is_none() {
                    calc_alg_context.raise_stop(false);
                    return;
                }
                if neighbour == individual {
                    // individual→individual negation edges become self edges.
                    self.ht_relocate_negation_links(
                        individual,
                        individual,
                        merge_into_individual_node,
                        merge_dep_track_point,
                        calc_alg_context,
                    );
                } else {
                    let mut child = neighbour;
                    let parent = self.get_ancestor_individual(&mut child, calc_alg_context);
                    let pruned_child = parent == individual
                        && !calc_alg_context.process_context().node(neighbour).is_nominal_individual_node();
                    if !pruned_child {
                        self.ht_relocate_negation_links(
                            neighbour,
                            individual,
                            merge_into_individual_node,
                            merge_dep_track_point,
                            calc_alg_context,
                        );
                    }
                }
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
        }
        // W6-DEFER[api]: the nominal neighbour backend-expansion sub-block
        // remains deferred with the W6 Cache layer.

        // ---- phase 6: nominal merge bookkeeping ---------------------------------
        // `IndividualMergingHash` and the node nominal accessors are live, but
        // the CCondensedReapplyQueueIterator drain is still missing. The
        // merging-hash init/merge + `apply_reapply_queue_concepts` drain + the
        // `create_merged_individual_dependency` per-entry dependency remain deferred.
        // Full structure in the doc comment (phase 6).

        // ---- phase 7: inherit dep track point + minimize-merging ancestor repoint -
        // if ctx.node(merge_into).dependency_track_point().is_none() {
        //   merge_into.set_dependency_track_point(depTrackPointHash[individual.dep_tp]); }
        // The minimize-merging node accessors are live; this phase remains deferred
        // with phase 5 because it depends on the per-merge `depTrackPointHash` dedup.
        let _ = self.conf_minimize_merging;

        // ---- phase 8: add distinct information (PORTED) --------------------------
        // KONCLUDE-PORT-NOTE[ownership]: the C++ walks `addDisHash`'s CDistinctIterator
        // while mutating other nodes' distinct hashes; in Rust the iterator borrows the
        // arena, so the distinct ids (+ their per-edge dep track points) are snapshotted
        // into a Vec first, then processed — behaviour identical, only the borrow split
        // differs.
        let mut merged_node_datatype_distinct_change_notified = false;
        let add_dis_hash_present = calc_alg_context
            .process_context()
            .node(individual)
            .distinct_hash
            .is_some(); // getDistinctHash(false)
        if add_dis_hash_present {
            let individual_node_id = calc_alg_context
                .process_context()
                .node(individual)
                .individual_node_id();
            let merge_into_node_id = calc_alg_context
                .process_context()
                .node(merge_into_individual_node)
                .individual_node_id();
            // mergeDisHash = mergeIntoIndividualNode->getDistinctHash(true)
            let merge_dis_hash: DistinctHashId = calc_alg_context
                .process_context_mut()
                .node_distinct_hash(merge_into_individual_node);
            // Snapshot (disIndiID, depTrackPoint) from addDisHash's iterator.
            let add_dis_hash: DistinctHashId = calc_alg_context
                .process_context_mut()
                .node_distinct_hash(individual);
            let mut dis_entries: Vec<(Cint64, TrackPointId)> = Vec::new();
            {
                let pc = calc_alg_context.process_context();
                let mut dis_it = pc.distinct_hash(add_dis_hash).get_distinct_iterator();
                while dis_it.has_next() {
                    // cint64 disIndiID = disIt.nextDistinctIndividualID(depTrackPoint);
                    let (dis_indi_id, dep_track_point) =
                        dis_it.next_distinct_individual_id_dep(pc.distinct_edges(), true);
                    dis_entries.push((dis_indi_id, dep_track_point));
                }
            }
            for (dis_indi_id, dep_track_point) in dis_entries {
                // locDisIndiNode = getLocalizedIndividual(disIndiID, calcAlgContext)
                let loc_dis_indi_node =
                    calc_alg_context.get_localized_individual_by_id(dis_indi_id);
                // disHash = locDisIndiNode->getDistinctHash(true)
                let dis_hash: DistinctHashId = calc_alg_context
                    .process_context_mut()
                    .node_distinct_hash(loc_dis_indi_node);
                // disHash->removeDistinctIndividual(individual->getIndividualNodeID())
                calc_alg_context
                    .process_context_mut()
                    .distinct_hash_mut(dis_hash)
                    .remove_distinct_individual(individual_node_id);
                // if (!mergeDisHash->isIndividualDistinct(disIndiID))
                let already_distinct = calc_alg_context
                    .process_context()
                    .distinct_hash(merge_dis_hash)
                    .is_individual_distinct(dis_indi_id);
                if !already_distinct {
                    // STATINC(INDINODEMERGEDISTINCTADDCOUNT) / STATINC(DISTINCTCREATIONCOUNT)
                    // create dependency
                    let mut new_dep_track_point: TrackPointId = TrackPointId::NONE;
                    let mut merge_into = merge_into_individual_node;
                    self.create_merged_link_dependency(
                        &mut new_dep_track_point,
                        &mut merge_into,
                        merge_dep_track_point,
                        dep_track_point,
                        calc_alg_context,
                    );
                    let dis_edge = calc_alg_context
                        .process_context_mut()
                        .alloc_distinct_edge(DistinctEdge::new());
                    calc_alg_context
                        .process_context_mut()
                        .distinct_edge_mut(dis_edge)
                        .init_distinct_edge(
                            loc_dis_indi_node,
                            merge_into_individual_node,
                            new_dep_track_point,
                        );
                    calc_alg_context
                        .process_context_mut()
                        .distinct_hash_mut(merge_dis_hash)
                        .insert_distinct_individual(dis_indi_id, dis_edge);
                    calc_alg_context
                        .process_context_mut()
                        .distinct_hash_mut(dis_hash)
                        .insert_distinct_individual(merge_into_node_id, dis_edge);

                    // if (mDatatypeHandler) { notifyDistinctChanges(...) ×2 }
                    // W6-DEFER[api]: `mDatatypeHandler` (the datatype handler) is STILL
                    //   MISSING; the distinct-change notification is deferred.
                    if !merged_node_datatype_distinct_change_notified {
                        merged_node_datatype_distinct_change_notified = true;
                    }
                }
            }
        }

        // ---- phase 9: prune nodes (PORTED) --------------------------------------
        // individual->setMergedIntoIndividualNodeID(mergeIntoIndividualNode->getIndividualNodeID())
        let merge_into_node_id = calc_alg_context
            .process_context()
            .node(merge_into_individual_node)
            .individual_node_id();
        calc_alg_context
            .process_context_mut()
            .node_mut(individual)
            .set_merged_into_individual_node_id(merge_into_node_id);
        // pruneSuccessors(individual, nullptr, false, calcAlgContext)
        let mut individual_mut = individual;
        self.prune_successors(&mut individual_mut, NodeId::NONE, false, calc_alg_context);
        if !self.pruned_neighbours.is_empty() {
            self.ht_requeue_generating_concepts_of_pruned_neighbours(calc_alg_context);
        }
        // propagate PRFINVALIDBLOCKINGORCACHING, PRFSATURATIONBLOCKINGCACHEDINVALIDATED,
        // and no_sat_cache_blocking, and clear any blocking/caching flags that are no
        // longer admissible on the surviving node.
        let (
            indi_has_invalid_blocking,
            indi_has_value_singleton,
            indi_has_sat_invalidated,
            indi_no_sat_cache_blocking,
            indi_sat_succ_block_disallowed,
            indi_has_nom_conn,
        ) = {
            let n = calc_alg_context.process_context().node(individual);
            (
                n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                ),
                n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                ),
                n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED,
                ),
                n.no_sat_cache_blocking,
                n.sat_succ_creation_block_disallowed,
                n.is_nominal_individual_node()
                    || n.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION
                            | IndividualProcessNode::PRF_SUCCESSORNEWNOMINALCONNECTION,
                    ),
            )
        };
        if indi_has_invalid_blocking {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                );
        }
        if indi_has_value_singleton {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                );
            self.eliminiate_blocked_individuals(merge_into_individual_node, calc_alg_context);
        }
        let indi_card_hints = calc_alg_context
            .process_context()
            .node(individual)
            .processing_restriction_flags()
            & (IndividualProcessNode::PRF_HAS_ATLEAST_CONCEPT
                | IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
                | IndividualProcessNode::PRF_HAS_ZERO_ATMOST_CONCEPT);
        if indi_card_hints != 0 {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(indi_card_hints);
        }
        if indi_has_sat_invalidated {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED,
                );
        }
        if indi_no_sat_cache_blocking {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .no_sat_cache_blocking = true;
        }
        if indi_sat_succ_block_disallowed {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .sat_succ_creation_block_disallowed = true;
        }
        if indi_has_nom_conn {
            self.propagate_individual_node_nominal_connection_status_to_ancestors(
                merge_into_individual_node,
                individual,
                calc_alg_context,
            );
        }
        let (
            target_invalid_or_nominal,
            target_no_sat_cache,
            target_sat_invalidated,
            target_sat_succ_block_disallowed,
            target_was_sat_cached,
            target_was_sat_block_cached,
            target_was_sat_succ_creation_blocked,
            target_was_sig_self_blocked,
            target_was_sig_blocked,
            target_was_reuse_blocked,
            target_was_pairwise_blocked,
            target_was_comp_graph_cached,
        ) = {
            let target = calc_alg_context
                .process_context()
                .node(merge_into_individual_node);
            (
                target.is_nominal_individual_node()
                    || target.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING
                            | IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                    ),
                target.no_sat_cache_blocking,
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED,
                ),
                target.sat_succ_creation_block_disallowed,
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATISFIABLECACHED
                        | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED
                        | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED
                        | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
                        | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_REUSINGINDIVIDUAL
                        | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_DIRECTBLOCKED
                        | IndividualProcessNode::PRF_INDIRECTBLOCKED
                        | IndividualProcessNode::PRF_PROCESSINGBLOCKED,
                ),
                target.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
                ),
            )
        };
        if target_invalid_or_nominal || target_no_sat_cache {
            if target_was_sat_cached {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(merge_into_individual_node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATISFIABLECACHED
                            | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
                            | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHEDABOLISHED,
                    );
                self.reactivate_indirect_satisfiable_cached_successors(
                    merge_into_individual_node,
                    false,
                    calc_alg_context,
                );
                self.reapply_satisfiable_cached_absorbed_disjunction_concepts(
                    merge_into_individual_node,
                    calc_alg_context,
                );
                self.reapply_satisfiable_cached_absorbed_generating_concepts(
                    merge_into_individual_node,
                    calc_alg_context,
                );
            }
            if target_was_sat_block_cached {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(merge_into_individual_node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED
                            | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                    );
                self.reactivate_indirect_saturation_cached_successors(
                    merge_into_individual_node,
                    false,
                    calc_alg_context,
                );
                self.reapply_satisfiable_cached_absorbed_generating_concepts(
                    merge_into_individual_node,
                    calc_alg_context,
                );
            }
            if target_was_sig_blocked {
                if target_was_sig_self_blocked {
                    self.remove_signature_blocking_blocker_following(
                        merge_into_individual_node,
                        calc_alg_context,
                    );
                }
                calc_alg_context
                    .process_context_mut()
                    .node_mut(merge_into_individual_node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED
                            | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHEDABOLISHED,
                    );
                self.reactivate_indirect_signature_blocked_successors(
                    merge_into_individual_node,
                    false,
                    calc_alg_context,
                );
                self.reapply_satisfiable_cached_absorbed_generating_concepts(
                    merge_into_individual_node,
                    calc_alg_context,
                );
            }
            if target_was_reuse_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(merge_into_individual_node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_REUSINGINDIVIDUAL
                            | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED
                            | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKEDABOLISHED,
                    );
                let mut target_mut = merge_into_individual_node;
                self.reactivate_indirect_reuse_successors(
                    &mut target_mut,
                    false,
                    calc_alg_context,
                );
            }
            if target_was_comp_graph_cached {
                self.clear_completion_graph_caching(merge_into_individual_node, calc_alg_context);
            }
        } else if target_sat_invalidated && target_was_sat_block_cached {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED
                        | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED
                        | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED
                        | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                );
            self.reactivate_indirect_saturation_cached_successors(
                merge_into_individual_node,
                false,
                calc_alg_context,
            );
            self.reapply_satisfiable_cached_absorbed_generating_concepts(
                merge_into_individual_node,
                calc_alg_context,
            );
        } else if target_sat_succ_block_disallowed && target_was_sat_succ_creation_blocked {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED,
                );
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEDIRECTMODIFIED,
                );
            self.reactivate_indirect_saturation_cached_successors(
                merge_into_individual_node,
                false,
                calc_alg_context,
            );
            self.reapply_satisfiable_cached_absorbed_generating_concepts(
                merge_into_individual_node,
                calc_alg_context,
            );
        }
        if target_invalid_or_nominal && target_was_pairwise_blocked {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRELATEDFLAGCOMPINATION,
                );
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .set_blocker_individual_node(NodeId::NONE);
            self.reactivate_indirect_blocked_successors(
                merge_into_individual_node,
                false,
                calc_alg_context,
            );
        }

        // ---- phase 10: exact-nominal dependency-tracking connection copy --------
        if self.conf_exact_nominal_dependency_tracking {
            let (merge_into_nominal, individual_nominal, individual_nominal_id) = {
                let pc = calc_alg_context.process_context();
                (
                    pc.node(merge_into_individual_node)
                        .is_nominal_individual_node(),
                    pc.node(individual).is_nominal_individual_node(),
                    pc.node(individual).nominal_individual(),
                )
            };
            if merge_into_nominal && individual_nominal {
                let connected_nominals = calc_alg_context
                    .process_context()
                    .node_successor_connected_nominals(individual);
                for nominal_id in connected_nominals {
                    calc_alg_context
                        .process_context_mut()
                        .node_add_successor_connection_to_nominal(
                            merge_into_individual_node,
                            nominal_id,
                        );
                }
                if individual_nominal_id.is_some() {
                    let nominal_id = calc_alg_context
                        .ontology_arenas()
                        .individual(individual_nominal_id)
                        .get_individual_id();
                    calc_alg_context
                        .process_context_mut()
                        .node_add_successor_connection_to_nominal(
                            merge_into_individual_node,
                            -nominal_id,
                        );
                }
            }
        }

        // ---- phase 11: relocate assertion linkers -------------------------------
        let (
            nominal_individual,
            role_ass_linker,
            reverse_role_ass_linker,
            role_assertions,
            reverse_role_assertions,
            assertion_owner_tag,
            initializing_concepts,
            data_ass_linker,
            mut additional_role_entries,
            mut additional_data_entries,
            mut asserted_data_literal_entries,
        ) = {
            let pc = calc_alg_context.process_context();
            let node = pc.node(individual);
            let nominal_individual = node.nominal_individual().raw;
            let role_ass_linker = node.assertion_role_linker();
            let reverse_role_ass_linker = node.reverse_assertion_role_linker();
            let role_assertions = node.assertion_role_assertions().to_vec();
            let reverse_role_assertions = node.reverse_assertion_role_assertions().to_vec();
            let assertion_owner_tag = -node.individual_node_id();
            let initializing_concepts = node.process_initializing_concept_linker().to_vec();
            let data_ass_linker = node.assertion_data_linker();

            let mut additional_role_entries = Vec::new();
            let mut role_it = node.additional_role_assertions_linker();
            while role_it.is_some() {
                let linker = pc.additional_role_assertion_linker(role_it);
                additional_role_entries.push((
                    linker.individual(),
                    linker.role_assertion_linker(),
                    linker.reverse_role_assertion_linker(),
                    linker.dependency_track_point(),
                ));
                role_it = linker.next();
            }

            let mut additional_data_entries = Vec::new();
            let mut data_it = node.additional_data_assertions_linker();
            while data_it.is_some() {
                let linker = pc.additional_data_assertion_linker(data_it);
                additional_data_entries.push((
                    linker.individual(),
                    linker.data_assertion_linker(),
                    linker.dependency_track_point(),
                ));
                data_it = linker.next();
            }

            let mut asserted_data_literal_entries = Vec::new();
            let mut literal_it = node.asserted_data_literal_linker();
            while literal_it.is_some() {
                let linker = pc.process_asserted_data_literal_linker(literal_it);
                asserted_data_literal_entries
                    .push((linker.data_literal(), linker.dependency_track_point()));
                literal_it = linker.next();
            }

            (
                nominal_individual,
                role_ass_linker,
                reverse_role_ass_linker,
                role_assertions,
                reverse_role_assertions,
                assertion_owner_tag,
                initializing_concepts,
                data_ass_linker,
                additional_role_entries,
                additional_data_entries,
                asserted_data_literal_entries,
            )
        };

        if role_ass_linker.is_some() || reverse_role_ass_linker.is_some() {
            let mut linker = AdditionalProcessRoleAssertionsLinker::new();
            linker.init_additional_process_role_assertions_linker(
                nominal_individual,
                role_ass_linker,
                reverse_role_ass_linker,
                merge_dep_track_point,
            );
            let pc = calc_alg_context.process_context_mut();
            let linker = pc.alloc_additional_role_assertion_linker(linker);
            let old_head = pc
                .node(merge_into_individual_node)
                .additional_role_assertions_linker();
            pc.additional_role_assertion_linker_mut(linker)
                .set_next(old_head);
            pc.node_mut(merge_into_individual_node)
                .set_additional_role_assertions_linker(linker);
            new_links_added = true;
        }

        // Rust's native ABox bridge stores the same assertion chains by value
        // because the C++ intrusive-linker addresses are not stable here.
        // The links are installed on the surviving node now, under the merge
        // dependency. The chains themselves stay with their owner: the
        // surviving node installs its own chain later on its own dependency
        // (`materialize_native_role_assertion_vectors`, u36), and an assertion
        // of the merged individual in it would lose the merge.
        let mut transferred_role_assertions: Vec<RoleAssertion> = Vec::new();
        let mut transferred_reverse_role_assertions: Vec<ReverseRoleAssertion> = Vec::new();
        {
            let pc = calc_alg_context.process_context();
            let target = pc.node(merge_into_individual_node);
            for assertion in role_assertions {
                if !target.assertion_role_assertions().contains(&assertion) {
                    transferred_role_assertions.push(assertion);
                }
            }
            for assertion in reverse_role_assertions {
                if !target
                    .reverse_assertion_role_assertions()
                    .contains(&assertion)
                {
                    transferred_reverse_role_assertions.push(assertion);
                }
            }
        }
        if !transferred_role_assertions.is_empty()
            || !transferred_reverse_role_assertions.is_empty()
        {
            for assertion in transferred_role_assertions {
                if assertion.individual.is_none()
                    || assertion.individual.index()
                        >= calc_alg_context.ontology_arenas().individual_count() as usize
                {
                    calc_alg_context.raise_stop(false);
                    return;
                }
                let target_tag = calc_alg_context
                    .ontology_arenas()
                    .individual(assertion.individual)
                    .get_individual_id();
                if !self.install_native_role_assertion_edge(
                    merge_into_individual_node,
                    assertion.role,
                    target_tag,
                    merge_dep_track_point,
                    calc_alg_context,
                ) {
                    calc_alg_context.raise_stop(false);
                    return;
                }
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            if assertion_owner_tag < 0 {
                calc_alg_context.raise_stop(false);
                return;
            }
            for assertion in transferred_reverse_role_assertions {
                if assertion.individual.is_none()
                    || assertion.individual.index()
                        >= calc_alg_context.ontology_arenas().individual_count() as usize
                {
                    calc_alg_context.raise_stop(false);
                    return;
                }
                let source_tag = calc_alg_context
                    .ontology_arenas()
                    .individual(assertion.individual)
                    .get_individual_id();
                let source = self.get_up_to_date_individual_by_id(-source_tag, calc_alg_context);
                // The asserting individual may itself have been merged away
                // earlier; its edge then belongs on its live representative,
                // under that chain's merge dependency as well as this merge's.
                let Some((source, source_merge_dep, _)) =
                    self.resolve_native_merge_chain(source, calc_alg_context)
                else {
                    calc_alg_context.raise_stop(false);
                    return;
                };
                let mut edge_prev_dep = merge_dep_track_point;
                if source_merge_dep.is_some() {
                    let mut combined = TrackPointId::NONE;
                    let mut source_mut = source;
                    self.create_merged_individual_dependency(
                        &mut combined,
                        &mut source_mut,
                        merge_dep_track_point,
                        source_merge_dep,
                        calc_alg_context,
                    );
                    if combined.is_some() {
                        edge_prev_dep = combined;
                    }
                }
                if !self.install_native_role_assertion_edge(
                    source,
                    assertion.role,
                    assertion_owner_tag,
                    edge_prev_dep,
                    calc_alg_context,
                ) {
                    calc_alg_context.raise_stop(false);
                    return;
                }
                if calc_alg_context.has_pending_signal() {
                    return;
                }
            }
            new_links_added = true;
        }
        if assertion_owner_tag >= 0 {
            self.expand_neighbours_that_count_merged_individual(
                assertion_owner_tag,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                return;
            }
        }
        for (source_individual, role_linker, reverse_role_linker, dep_track_point) in
            additional_role_entries.drain(..)
        {
            let mut new_indi_dep_track_point = TrackPointId::NONE;
            let mut merge_into = merge_into_individual_node;
            self.create_merged_individual_dependency(
                &mut new_indi_dep_track_point,
                &mut merge_into,
                merge_dep_track_point,
                dep_track_point,
                calc_alg_context,
            );

            let mut linker = AdditionalProcessRoleAssertionsLinker::new();
            linker.init_additional_process_role_assertions_linker(
                source_individual,
                role_linker,
                reverse_role_linker,
                new_indi_dep_track_point,
            );
            let pc = calc_alg_context.process_context_mut();
            let linker = pc.alloc_additional_role_assertion_linker(linker);
            let old_head = pc
                .node(merge_into_individual_node)
                .additional_role_assertions_linker();
            pc.additional_role_assertion_linker_mut(linker)
                .set_next(old_head);
            pc.node_mut(merge_into_individual_node)
                .set_additional_role_assertions_linker(linker);
            new_links_added = true;
        }

        for init_linker in initializing_concepts {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_initializing_concept_linker(vec![init_linker]);
        }

        if data_ass_linker.is_some() {
            let mut linker = AdditionalProcessDataAssertionsLinker::new();
            linker.init_additional_process_data_assertions_linker(
                nominal_individual,
                data_ass_linker,
                merge_dep_track_point,
            );
            let pc = calc_alg_context.process_context_mut();
            let linker = pc.alloc_additional_data_assertion_linker(linker);
            let old_head = pc
                .node(merge_into_individual_node)
                .additional_data_assertions_linker();
            pc.additional_data_assertion_linker_mut(linker)
                .set_next(old_head);
            pc.node_mut(merge_into_individual_node)
                .set_additional_data_assertions_linker(linker);
            new_links_added = true;
        }
        for (source_individual, data_linker, dep_track_point) in additional_data_entries.drain(..) {
            let mut new_indi_dep_track_point = TrackPointId::NONE;
            let mut merge_into = merge_into_individual_node;
            self.create_merged_individual_dependency(
                &mut new_indi_dep_track_point,
                &mut merge_into,
                merge_dep_track_point,
                dep_track_point,
                calc_alg_context,
            );

            let mut linker = AdditionalProcessDataAssertionsLinker::new();
            linker.init_additional_process_data_assertions_linker(
                source_individual,
                data_linker,
                new_indi_dep_track_point,
            );
            let pc = calc_alg_context.process_context_mut();
            let linker = pc.alloc_additional_data_assertion_linker(linker);
            let old_head = pc
                .node(merge_into_individual_node)
                .additional_data_assertions_linker();
            pc.additional_data_assertion_linker_mut(linker)
                .set_next(old_head);
            pc.node_mut(merge_into_individual_node)
                .set_additional_data_assertions_linker(linker);
            new_links_added = true;
        }

        for (data_literal, dep_track_point) in asserted_data_literal_entries.drain(..) {
            let mut new_indi_dep_track_point = TrackPointId::NONE;
            let mut merge_into = merge_into_individual_node;
            self.create_merged_individual_dependency(
                &mut new_indi_dep_track_point,
                &mut merge_into,
                merge_dep_track_point,
                dep_track_point,
                calc_alg_context,
            );

            let mut linker = ProcessAssertedDataLiteralLinker::new();
            linker.init_process_data_literal_linker(data_literal, new_indi_dep_track_point);
            let pc = calc_alg_context.process_context_mut();
            let linker = pc.alloc_process_asserted_data_literal_linker(linker);
            let old_head = pc
                .node(merge_into_individual_node)
                .asserted_data_literal_linker();
            pc.process_asserted_data_literal_linker_mut(linker)
                .set_next(old_head);
            pc.node_mut(merge_into_individual_node)
                .set_asserted_data_literal_linker(linker);
            new_links_added = true;
        }

        // ---- phase 12: backend-cache sync transfer ------------------------------
        // W6-DEFER[api]: the `PRFSYNCHRONIZEDBACKEN…` flag transfer + the
        //   `getIndividualBackendCacheSynchronisationData` clone +
        //   `addIndividualToBackendIndirectCompatibilityExpansionQueue` are the unported
        //   W6 Cache layer. (`new_links_added` would be set here on a backend-sync flag.)

        // ---- phase 13: propagate-modified + enqueue (PORTED) --------------------
        let _ = new_links_added;
        {
            let mut merge_into = merge_into_individual_node;
            self.propagate_individual_node_modified(&mut merge_into, calc_alg_context);
        }
        // Merging combines another individual's concepts, links, and distinct
        // constraints onto `merge_into_individual_node`. Abolish an inherited
        // `PRF_ANCESTORSATURATIONBLOCKINGCACHED` flag so the merged label is
        // re-evaluated (`PRF_SATURATIONBLOCKINGCACHED` is NOT in
        // `PRF_INVALIDATEBLOCKERFLAGSCOMPINATION`, so ancestors remain valid
        // blockers and termination is preserved by A-blocking / pairwise
        // blocking).
        //
        // By contrast, `PRF_SATISFIABLECACHED`, `PRF_SIGNATUREBLOCKINGCACHED`,
        // and `PRF_REUSINGINDIVIDUAL` ARE in
        // `PRF_INVALIDATEBLOCKERFLAGSCOMPINATION` — a node holding one cannot
        // act as a blocker. Abolishing its descendant's `PRF_ANCESTOR*` flag
        // while the parent still holds that cache flag wakes the descendant,
        // lets it promote to the same blocker-invalidating flag, create and
        // merge depth+2 children, and expand to unbounded depth without any
        // valid blocker (review a26 Defect 1). Only abolish those three flags
        // when they are genuinely orphaned (no live ancestor still holds the
        // corresponding cache flag); invalid/nominal/nominal-connection merges
        // already cleared them in phase 9.
        let anc_flags = {
            let mut target_mut = merge_into_individual_node;
            let anc = self.get_ancestor_individual(&mut target_mut, calc_alg_context);
            if anc.is_some() {
                calc_alg_context
                    .process_context()
                    .node(anc)
                    .processing_restriction_flags()
            } else {
                0
            }
        };
        let mut abolish_flags: Cint64 = 0;
        {
            let n = calc_alg_context
                .process_context()
                .node(merge_into_individual_node);
            if n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
            ) && !n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
            ) {
                abolish_flags |=
                    IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED;
            }
            if n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED,
            ) && !n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHEDABOLISHED,
            ) && (anc_flags
                & (IndividualProcessNode::PRF_SATISFIABLECACHED
                    | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED))
                == 0
            {
                abolish_flags |= IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHEDABOLISHED;
            }
            if n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED,
            ) && !n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHEDABOLISHED,
            ) && (anc_flags
                & (IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
                    | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED))
                == 0
            {
                abolish_flags |=
                    IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHEDABOLISHED;
            }
            if n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED,
            ) && !n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKEDABOLISHED,
            ) && (anc_flags
                & (IndividualProcessNode::PRF_REUSINGINDIVIDUAL
                    | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED))
                == 0
            {
                abolish_flags |=
                    IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKEDABOLISHED;
            }
        }
        if abolish_flags != 0 {
            calc_alg_context
                .process_context_mut()
                .node_mut(merge_into_individual_node)
                .add_processing_restriction_flags(abolish_flags);
        }
        self.add_individual_to_processing_queue(merge_into_individual_node, calc_alg_context);
        // KONCLUCE_TASK_ALGORITHM_MODEL_STRING_INSTRUCTION — debug-only, omitted.

        // Unsat-cache probe on the merged node (cpp 15457:
        // `testUnsatisfiableCacheForMergedIndividualNodes`, constant-true —
        // Konclude tests right after `getMergedIndividualNodes` in the merging
        // loop; probing at the shared primitive's tail covers every KM merge
        // path identically). Pending-gated: the merge itself may have raised
        // a clash, and `raise_clash` overwrites the signal.
        if !calc_alg_context.has_pending_signal() {
            self.test_individual_node_unsatisfiable_cached(
                merge_into_individual_node,
                calc_alg_context,
            );
        }
    }

    /// Port of
    /// `CCalculationTableauCompletionTaskHandleAlgorithm::visitIndividualsRelevantMergingsBackendSynchronisationDataIndividuals`.
    ///
    /// W6-DEFER[api]: the whole body walks the backend representative-memory cache
    /// synchronisation subsystem (`CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData`,
    /// `CBackendRepresentativeMemoryCacheIndividualAssociationData`, the
    /// deterministic/nondeterministic SAME-INDIVIDUAL-SET label cache items,
    /// `mBackendCacheHandler->hasIndividualIdsInAssociatedIndividualSetLabel`) over an
    /// intrusive `CXLinker<cint64>` chain (`mergedIndiLinker`), invoking `visitFunc`
    /// at each relevant merged individual. None of that subsystem is ported (W6).
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: `CXLinker<cint64>*` chain heads become opaque
    /// `Cint64` handles; `std::function<bool(base, locBackendSyncData, depTrackPoint)>`
    /// becomes an `impl FnMut(NodeId, NodeId, TrackPointId) -> bool` callback.
    ///
    /// Structure: fetch base dep-track-point + `indiNode`'s backend-sync-data +
    /// merging hash; iff the merging hash exists and `mergedIndiLinker !=
    /// lastProcessedMergedIndiLinker`, walk `[mergedIndiLinker .. lastProcessed)`; for
    /// each merged id with `isMergedWithIndividual()` and `baseIndiId != mergedIndiId`:
    /// promote sync-data to localized + non-deterministically-merged when the merge is
    /// nondeterministic; then, if the id is not yet in the (non)deterministic
    /// same-individual-set label, resolve `getUpToDateIndividual(-mergedIndiId)`,
    /// optionally localize, and `visited |= visitFunc(indiNode, loc…, backSyncDep…)`.
    pub fn visit_individuals_relevant_mergings_backend_synchronisation_data_individuals(
        &mut self,
        indi_node: NodeId,
        merged_indi_linker: Cint64,
        last_processed_merged_indi_linker: Cint64,
        localize: bool,
        mut visit_func: impl FnMut(NodeId, NodeId, TrackPointId) -> bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let _ = (
            indi_node,
            merged_indi_linker,
            last_processed_merged_indi_linker,
            localize,
            calc_alg_context,
        );
        // bool visited = false; bool continueVisiting = true;
        let visited = false;
        // W6-DEFER[api]: backend representative-memory cache synchronisation walk over
        // the CXLinker<cint64> merged-individual chain + same-individual-set label
        // cache; the entire merging-relevance test is the unported W6 Cache layer.
        visited
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::visitNewlyMergedIndividualsBackendSynchronisationData`
    /// (the `CPROCESSHASH<CIndividualProcessNode*, CDependencyTrackPoint*>` overload, .cpp 23089).
    ///
    /// KONCLUDE-PORT-NOTE[overload]: C++ overloads this name on the
    /// new-merged-individuals container; the port disambiguates with a `_hash`
    /// suffix (this overload takes the hash) vs `_linker` (the `CXLinker` overload).
    ///
    /// W6-DEFER[api]: walks `indiNode`'s backend-sync-data and the
    /// `newIndiMergedHash` of `(backendSyncDataIndiNode → backSyncDepTrackPoint)`,
    /// invoking `visitFunc` for the base individual (when `visitBaseIndividual`) and
    /// for every hashed node that carries backend-cache sync data. The hash + sync
    /// data are the unported W6 Cache layer.
    pub fn visit_newly_merged_individuals_backend_synchronisation_data_hash(
        &mut self,
        indi_node: NodeId,
        new_indi_merged_hash: Cint64,
        visit_base_individual: bool,
        mut visit_func: impl FnMut(NodeId, NodeId, TrackPointId) -> bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let _ = (
            indi_node,
            new_indi_merged_hash,
            visit_base_individual,
            calc_alg_context,
        );
        // bool visited = false; bool continueVisiting = true;
        let visited = false;
        // W6-DEFER[api]: getIndividualBackendCacheSynchronisationData(false) gate +
        // optional visitFunc(indiNode, indiNode, baseDepTrackPoint) for the base
        // individual, then iterate newIndiMergedHash invoking visitFunc per entry.
        visited
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::visitNewlyMergedIndividualsBackendSynchronisationData`
    /// (the `CXLinker<CIndividualProcessNode*>` overload, .cpp 23118).
    ///
    /// KONCLUDE-PORT-NOTE[overload]: see the `_hash` overload above; this one walks
    /// the `[newIndiMergedLinker .. prevIndiMergedLinker)` node linker chain.
    ///
    /// LIVE. Faithful transcription of cpp 23118–23142:
    ///
    /// ```text
    /// visited = false; continueVisiting = true;
    /// depTrackPoint = calcAlgContext->getBaseDependencyNode()->getContinueDependencyTrackPoint();
    /// backendSyncData = indiNode->getIndividualBackendCacheSynchronisationData(false);
    /// if (backendSyncData && visitBaseIndividual) {
    ///   continueVisiting = visitFunc(indiNode, indiNode, depTrackPoint); visited = true; }
    /// if (newIndiMergedLinker != prevIndiMergedLinker) {
    ///   mergingHash = indiNode->getIndividualMergingHash(false);
    ///   for (it = newIndiMergedLinker; it && it != prevIndiMergedLinker && continueVisiting; it = it->getNext()) {
    ///     backendSyncDataIndiNode = getUpToDateIndividual(it->getData(), calcAlgContext);
    ///     mergingData = mergingHash->value(backendSyncDataIndiNode->getNominalIndividual()->getIndividualID());
    ///     backSyncDepTrackPoint = mergingData.getDependencyTrackPoint();
    ///     if (backendSyncDataIndiNode->getIndividualBackendCacheSynchronisationData(false)) {
    ///       continueVisiting = visitFunc(indiNode, backendSyncDataIndiNode, backSyncDepTrackPoint);
    ///       visited = true; } } }
    /// return visited;
    /// ```
    ///
    /// The gate that matters to every caller is the LAST one: a merged node is only
    /// visited when it itself carries backend-cache synchronisation data, i.e. when
    /// it is a representative individual the backend cache knows about. A merged node
    /// without sync data is walked over silently.
    ///
    /// KM-DEVIATION[linker]: the C++ `CXLinker` is a prepend-list, so
    /// `prevIndiMergedLinker` is a *suffix* of `newIndiMergedLinker` and the
    /// `it != prevIndiMergedLinker` bound walks exactly the newly prepended prefix.
    /// KM stores both as `Vec<NodeId>` snapshots, so the same window is "the entries
    /// of `new` that `prev` does not already hold"; that coincides with the pointer
    /// walk whenever `prev` is a suffix of `new` and degrades to "every entry is new"
    /// when it is not, which never skips a visit.
    pub fn visit_newly_merged_individuals_backend_synchronisation_data_linker(
        &mut self,
        indi_node: NodeId,
        new_indi_merged_linker: &[NodeId],
        prev_indi_merged_linker: &[NodeId],
        visit_base_individual: bool,
        visit_func: &mut dyn FnMut(NodeId, NodeId, TrackPointId) -> bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // bool visited = false; bool continueVisiting = true;
        let mut visited = false;
        let mut continue_visiting = true;
        // depTrackPoint = calcAlgContext->getBaseDependencyNode()->getContinueDependencyTrackPoint();
        let base_dep_node = calc_alg_context.base_dependency_node();
        let dep_track_point = if base_dep_node.is_some() {
            calc_alg_context
                .process_context_mut()
                .materialize_continue_dependency_track_point(base_dep_node)
        } else {
            TrackPointId::NONE
        };
        // backendSyncData = indiNode->getIndividualBackendCacheSynchronisationData(false);
        let backend_sync_data = calc_alg_context
            .process_context()
            .node(indi_node)
            .individual_backend_cache_synchronisation_data(false);

        if backend_sync_data.is_some() && visit_base_individual {
            continue_visiting = visit_func(indi_node, indi_node, dep_track_point);
            visited = true;
        }

        if new_indi_merged_linker != prev_indi_merged_linker {
            for &merged in new_indi_merged_linker {
                if !continue_visiting {
                    break;
                }
                // the `it != prevIndiMergedLinker` window, see KM-DEVIATION[linker]
                if prev_indi_merged_linker.contains(&merged) {
                    continue;
                }
                // backendSyncDataIndiNode = getUpToDateIndividual(…, calcAlgContext);
                let backend_sync_data_indi_node =
                    self.get_up_to_date_individual(merged, calc_alg_context);
                // mergingData = mergingHash->value(…->getNominalIndividual()->getIndividualID());
                let back_sync_dep_track_point = {
                    let process_context = calc_alg_context.process_context();
                    let merging_hash = process_context.node(indi_node).use_individual_merging_hash;
                    let merged_nominal = process_context
                        .node(backend_sync_data_indi_node)
                        .nominal_individual();
                    if merging_hash.is_some() && merged_nominal.is_some() {
                        let merged_indi_id = calc_alg_context
                            .ontology_arenas()
                            .individual(merged_nominal)
                            .get_individual_id();
                        process_context
                            .individual_merging_hash(merging_hash)
                            .get(merged_indi_id)
                            .map(|merging_data| merging_data.get_dependency_track_point())
                            .unwrap_or(TrackPointId::NONE)
                    } else {
                        TrackPointId::NONE
                    }
                };
                // if (backendSyncDataIndiNode->getIndividualBackendCacheSynchronisationData(false))
                let merged_backend_sync_data = calc_alg_context
                    .process_context()
                    .node(backend_sync_data_indi_node)
                    .individual_backend_cache_synchronisation_data(false);
                if merged_backend_sync_data.is_none() {
                    continue;
                }
                continue_visiting = visit_func(
                    indi_node,
                    backend_sync_data_indi_node,
                    back_sync_dep_track_point,
                );
                visited = true;
            }
        }

        visited
    }

    /// Port of
    /// `CCalculationTableauCompletionTaskHandleAlgorithm::visitNewlyMergedOnlyDeterministicRepresentativeIndividualsBackendSynchronisationData`.
    ///
    /// Faithful port of THIS method's own logic: it delegates to the `_linker`
    /// overload, wrapping `visitFunc` so that when
    /// `mConfOnlyDeterministicRepresentativeBackendIndividualDataConsideration` is set
    /// and the merged node's backend assoc-data has a deterministic same-individual
    /// merging, the visit is skipped (the wrapper returns `true` to continue without
    /// calling the user callback). The wrapped cache reads are W6-DEFER[api].
    pub fn visit_newly_merged_only_deterministic_representative_individuals_backend_synchronisation_data(
        &mut self,
        indi_node: NodeId,
        new_indi_merged_linker: &[NodeId],
        prev_indi_merged_linker: &[NodeId],
        visit_base_individual: bool,
        visit_func: &mut dyn FnMut(NodeId, NodeId, TrackPointId) -> bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // Mirror the C++ lambda capture: `mConfOnlyDeterministicRepresentativeBackendIndividualDataConsideration`.
        let conf_only_det =
            self.conf_only_deterministic_representative_backend_individual_data_consideration;
        self.visit_newly_merged_individuals_backend_synchronisation_data_linker(
            indi_node,
            new_indi_merged_linker,
            prev_indi_merged_linker,
            visit_base_individual,
            &mut |base_indi_node, loc_backend_sync_data_indi_node, back_sync_dep_track_point| {
                // mergedBackendSyncData = locBackendSyncDataIndiNode->getIndividualBackendCacheSynchronisationData(false);
                // — the `_linker` overload above only forwards nodes that carry it, so
                // it is present for every node reaching this wrapper.
                let merged_backend_sync_data_present = true;
                if conf_only_det && merged_backend_sync_data_present {
                    // W6-DEFER[api]: CBackendRepresentativeMemoryCacheIndividualAssociationData*
                    //   mergedAssocData = mergedBackendSyncData->getAssocitaionData();
                    //   if (mergedAssocData && mergedAssocData->hasDeterministicSameIndividualMerging()) return true;
                    //
                    // The association arena lives in the (unported-to-this-context)
                    // W6 cache layer, so this SKIP stays deferred. It can only remove
                    // visits, so leaving it inactive never skips work — the same
                    // fail-open direction the rest of the backend-cache ports take.
                    let merged_assoc_data_has_det_same = false;
                    if merged_assoc_data_has_det_same {
                        return true;
                    }
                }
                visit_func(
                    base_indi_node,
                    loc_backend_sync_data_indi_node,
                    back_sync_dep_track_point,
                )
            },
            calc_alg_context,
        )
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::testIndividualNodeBackendCacheNewMergings`.
    ///
    /// W6-DEFER[api]: detects whether `indiNode` has newly merged individuals that
    /// the backend representative-memory cache has not yet integrated. It compares
    /// the merging hash's merged-individual count against the sync-data's last
    /// recorded count and, on change, localizes the sync data, then uses
    /// `visitIndividualsRelevantMergingsBackendSynchronisationDataIndividuals` to add
    /// each not-yet-integrated merged node to the localized sync data's merged-node
    /// linker (allocating a `CXLinker<CIndividualProcessNode*>`). The whole merging
    /// hash + sync-data + integrated-id-set machinery is the unported W6 Cache layer.
    pub fn test_individual_node_backend_cache_new_mergings(
        &mut self,
        indi_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let _ = (indi_node, calc_alg_context);
        // bool hasNewMergedIndividuals = false;
        let has_new_merged_individuals = false;
        // W6-DEFER[api]: merging-hash merged-count delta vs backend-sync-data, then
        // visitIndividualsRelevantMergingsBackendSynchronisationDataIndividuals(...)
        // appending newly integrated merged-individual-node linkers to the localized
        // sync data; sets hasNewMergedIndividuals on each genuinely new merge.
        has_new_merged_individuals
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::testIndividualNodeBackendCacheSameMergedBlockingCritical`.
    ///
    /// Faithful skeleton: gate on `indiNode`'s backend-sync-data, refresh new
    /// mergings via `test_individual_node_backend_cache_new_mergings`, then report
    /// expansion-blocking-critical when there is a merged-individual-node linker or a
    /// deterministic same-individual-set label cache entry. The backend-sync-data /
    /// assoc-data reads are the unported W6 Cache layer.
    pub fn test_individual_node_backend_cache_same_merged_blocking_critical(
        &mut self,
        indi_node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // bool expansionBlockingCritical = false;
        let mut expansion_blocking_critical = false;

        // W6-DEFER[api]: CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData*
        //   backendSyncData = (…)indiNode->getIndividualBackendCacheSynchronisationData(false);
        let backend_sync_data_present = false;

        if backend_sync_data_present {
            // testIndividualNodeBackendCacheNewMergings(indiNode, calcAlgContext);
            self.test_individual_node_backend_cache_new_mergings(indi_node, calc_alg_context);
            // backendSyncData = (…)indiNode->getIndividualBackendCacheSynchronisationData(false);

            // W6-DEFER[api]: if (backendSyncData->getMergedIndividualNodeLinker())
            //   expansionBlockingCritical = true;
            // else if (assocData && assocData->getLabelCacheEntry(DETERMINISTIC_SAME_INDIVIDUAL_SET_LABEL))
            //   expansionBlockingCritical = true;
            let merged_individual_node_linker_present = false;
            if merged_individual_node_linker_present {
                expansion_blocking_critical = true;
            } else {
                let det_same_individual_set_label_present = false;
                if det_same_individual_set_label_present {
                    expansion_blocking_critical = true;
                }
            }
        }

        expansion_blocking_critical
    }
}

#[cfg(test)]
mod tests {
    use crate::konclude_ht::completion::algorithm::CompletionTaskHandleAlgorithm;
    use crate::konclude_ht::completion::context::CalculationAlgorithmContextBase;
    use crate::konclude_ht::model::individual::{Individual, ReverseRoleAssertion, RoleAssertion};
    use crate::konclude_ht::model::role::Role;
    use crate::konclude_ht::model::substrate::{Id, NegLink};
    use crate::konclude_ht::model::ConceptId;
    use crate::konclude_ht::process::edge::DistinctEdge;
    use crate::konclude_ht::process::node::{IndividualProcessNode, IndividualType};
    use crate::konclude_ht::process::stubs::{
        AdditionalProcessDataAssertionsLinker, AdditionalProcessRoleAssertionsLinker,
        DataAssertionLinkerId, ProcessAssertedDataLiteralLinker,
        ProcessAssertedDataLiteralLinkerId, ReverseRoleAssertionLinkerId, RoleAssertionLinkerId,
    };
    use crate::konclude_ht::process::TrackPointId;

    #[test]
    fn merge_individual_node_into_propagates_invalid_blocking_flag() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .add_processing_restriction_flags(IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING);
        assert!(!calc_ctx
            .process_context()
            .node(merge_into)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
            ));

        algo.merge_individual_node_into(merge_into, individual, TrackPointId::NONE, &mut calc_ctx);

        assert!(calc_ctx
            .process_context()
            .node(merge_into)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
            ));
    }

    #[test]
    fn merge_individual_node_into_clears_all_sat_cache_flags_for_protected_root() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .no_sat_cache_blocking = true;
        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_SATISFIABLECACHED
                    | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
                    | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
            );

        algo.merge_individual_node_into(merge_into, individual, TrackPointId::NONE, &mut calc_ctx);

        let target = calc_ctx.process_context().node(merge_into);
        assert!(target.no_sat_cache_blocking);
        assert!(!target.has_partial_processing_restriction_flags(
            IndividualProcessNode::PRF_SATISFIABLECACHED
                | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
                | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED,
        ));

        // Even if `PRF_ANCESTORSATISFIABLECACHED` were ever present on a
        // protected node, `detect_individual_node_satisfiable_expanded_cached`
        // must clear it and return `false` instead of early-returning `true`.
        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED,
            );
        assert!(!algo.detect_individual_node_satisfiable_expanded_cached(
            merge_into,
            &mut calc_ctx,
        ));
        assert!(!calc_ctx
            .process_context()
            .node(merge_into)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED,
            ));
    }

    #[test]
    fn merge_individual_node_into_relocates_distinct_edges() {
        let _test_env = crate::test_env::read();
        check_merge_distinct_edge_relocation(false);
    }

    #[test]
    fn merge_individual_node_into_relocates_compressed_distinct_groups() {
        let _test_env = crate::test_env::read();
        check_merge_distinct_edge_relocation(true);
    }

    fn check_merge_distinct_edge_relocation(compressed: bool) {
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let other = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .set_individual_node_id(10);
        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .set_individual_node_id(20);
        calc_ctx
            .process_context_mut()
            .node_mut(other)
            .set_individual_node_id(30);
        calc_ctx
            .processing_data_box_mut()
            .individual_process_node_vector_mut()
            .set_data(10, merge_into)
            .set_data(20, individual)
            .set_data(30, other);

        let old_dep_track_point = TrackPointId::new(77);
        let other_hash = calc_ctx.process_context_mut().node_distinct_hash(other);
        if compressed {
            assert!(calc_ctx.process_context_mut().nodes_install_distinct_group(
                &[individual, other], old_dep_track_point));
            assert_eq!(calc_ctx.process_context().distinct_edges().len(), 0);
        } else {
        let mut old_edge = DistinctEdge::new();
        old_edge.init_distinct_edge(individual, other, old_dep_track_point);
        let old_edge = calc_ctx.process_context_mut().alloc_distinct_edge(old_edge);

        let individual_hash = calc_ctx
            .process_context_mut()
            .node_distinct_hash(individual);
        calc_ctx
            .process_context_mut()
            .distinct_hash_mut(individual_hash)
            .insert_distinct_individual(30, old_edge);
        calc_ctx
            .process_context_mut()
            .distinct_hash_mut(other_hash)
            .insert_distinct_individual(20, old_edge);
        }

        algo.merge_individual_node_into(
            merge_into,
            individual,
            TrackPointId::new(88),
            &mut calc_ctx,
        );

        let merge_hash = calc_ctx
            .process_context_mut()
            .node_distinct_hash(merge_into);
        let relocated_edge = calc_ctx
            .process_context()
            .distinct_hash(merge_hash)
            .get_individual_distinct_edge(30);
        assert!(relocated_edge.is_some());
        assert_eq!(
            calc_ctx
                .process_context()
                .distinct_hash(other_hash)
                .get_individual_distinct_edge(20),
            Id::NONE
        );
        assert_eq!(
            calc_ctx
                .process_context()
                .distinct_hash(other_hash)
                .get_individual_distinct_edge(10),
            relocated_edge
        );

        let edge = calc_ctx.process_context().distinct_edge(relocated_edge);
        assert_eq!(edge.get_source_individual(), other);
        assert_eq!(edge.get_destination_individual(), merge_into);
    }

    #[test]
    fn merge_individual_node_into_copies_exact_nominal_connections() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        algo.conf_exact_nominal_dependency_tracking = true;
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let merge_into_nominal = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(10));
        let individual_nominal = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(20));

        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .set_individual_node_id(10)
            .set_individual_type(IndividualType::Nominal)
            .set_nominal_individual(merge_into_nominal);
        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .set_individual_node_id(20)
            .set_individual_type(IndividualType::Nominal)
            .set_nominal_individual(individual_nominal);
        calc_ctx
            .process_context_mut()
            .node_add_successor_connection_to_nominal(individual, -31);
        calc_ctx
            .process_context_mut()
            .node_add_successor_connection_to_nominal(individual, -37);

        algo.merge_individual_node_into(merge_into, individual, TrackPointId::NONE, &mut calc_ctx);

        let mut copied = calc_ctx
            .process_context()
            .node_successor_connected_nominals(merge_into);
        copied.sort_unstable();
        assert_eq!(copied, vec![-37, -31, -20]);
    }

    #[test]
    fn merge_individual_node_into_relocates_assertion_linkers() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let nominal = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(10));
        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        let direct_role = RoleAssertionLinkerId::new(21);
        let direct_reverse = ReverseRoleAssertionLinkerId::new(22);
        let direct_data = DataAssertionLinkerId::new(23);
        let existing_role = RoleAssertionLinkerId::new(31);
        let existing_reverse = ReverseRoleAssertionLinkerId::new(32);
        let existing_data = DataAssertionLinkerId::new(33);
        let existing_role_dep = TrackPointId::new(41);
        let existing_data_dep = TrackPointId::new(42);
        let existing_literal_dep = TrackPointId::new(43);
        let merge_dep = TrackPointId::new(99);

        let mut role_linker = AdditionalProcessRoleAssertionsLinker::new();
        role_linker.init_additional_process_role_assertions_linker(
            101,
            existing_role,
            existing_reverse,
            existing_role_dep,
        );
        let role_linker = calc_ctx
            .process_context_mut()
            .alloc_additional_role_assertion_linker(role_linker);

        let mut data_linker = AdditionalProcessDataAssertionsLinker::new();
        data_linker.init_additional_process_data_assertions_linker(
            102,
            existing_data,
            existing_data_dep,
        );
        let data_linker = calc_ctx
            .process_context_mut()
            .alloc_additional_data_assertion_linker(data_linker);

        let mut literal_linker = ProcessAssertedDataLiteralLinker::new();
        literal_linker.init_process_data_literal_linker(700, existing_literal_dep);
        let literal_linker = calc_ctx
            .process_context_mut()
            .alloc_process_asserted_data_literal_linker(literal_linker);

        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .set_nominal_individual(nominal)
            .set_assertion_role_linker(direct_role)
            .set_reverse_assertion_role_linker(direct_reverse)
            .set_assertion_data_linker(direct_data)
            .set_additional_role_assertions_linker(role_linker)
            .set_additional_data_assertions_linker(data_linker)
            .set_asserted_data_literal_linker(literal_linker)
            .add_initializing_concept_linker(vec![
                NegLink {
                    target: ConceptId::new(1),
                    negated: false,
                },
                NegLink {
                    target: ConceptId::new(2),
                    negated: true,
                },
            ]);

        algo.merge_individual_node_into(merge_into, individual, merge_dep, &mut calc_ctx);

        let role_head = calc_ctx
            .process_context()
            .node(merge_into)
            .additional_role_assertions_linker();
        let cloned_role = calc_ctx
            .process_context()
            .additional_role_assertion_linker(role_head);
        assert_eq!(cloned_role.individual(), 101);
        assert_eq!(cloned_role.role_assertion_linker(), existing_role);
        assert_eq!(
            cloned_role.reverse_role_assertion_linker(),
            existing_reverse
        );
        let direct_role_head = cloned_role.next();
        let direct_role_entry = calc_ctx
            .process_context()
            .additional_role_assertion_linker(direct_role_head);
        assert_eq!(direct_role_entry.individual(), nominal.raw);
        assert_eq!(direct_role_entry.role_assertion_linker(), direct_role);
        assert_eq!(
            direct_role_entry.reverse_role_assertion_linker(),
            direct_reverse
        );
        assert_eq!(direct_role_entry.dependency_track_point(), merge_dep);

        let init = calc_ctx
            .process_context()
            .node(merge_into)
            .initializing_concept_linker();
        assert_eq!(init.len(), 2);
        assert_eq!(init[0].target, ConceptId::new(2));
        assert!(init[0].negated);
        assert_eq!(init[1].target, ConceptId::new(1));
        assert!(!init[1].negated);

        let data_head = calc_ctx
            .process_context()
            .node(merge_into)
            .additional_data_assertions_linker();
        let cloned_data = calc_ctx
            .process_context()
            .additional_data_assertion_linker(data_head);
        assert_eq!(cloned_data.individual(), 102);
        assert_eq!(cloned_data.data_assertion_linker(), existing_data);
        let direct_data_head = cloned_data.next();
        let direct_data_entry = calc_ctx
            .process_context()
            .additional_data_assertion_linker(direct_data_head);
        assert_eq!(direct_data_entry.individual(), nominal.raw);
        assert_eq!(direct_data_entry.data_assertion_linker(), direct_data);
        assert_eq!(direct_data_entry.dependency_track_point(), merge_dep);

        let literal_head = calc_ctx
            .process_context()
            .node(merge_into)
            .asserted_data_literal_linker();
        let literal = calc_ctx
            .process_context()
            .process_asserted_data_literal_linker(literal_head);
        assert_eq!(literal.data_literal(), 700);
        assert_eq!(literal.next(), ProcessAssertedDataLiteralLinkerId::NONE);
    }

    /// Asserted edges whose endpoint reaches its live node through two
    /// merges (`docs/HYBRID-CB-HT.md` section 10). `chained` was merged into
    /// `merged` earlier; `merged` holds the assertions `r(merged, chained)`
    /// and `r(source_chained, merged)`, where `source_chained` was merged
    /// into `source_live`. Merging `merged` into `merge_into` must put the
    /// edges on the live nodes (`merge_into -r-> merge_into` and
    /// `source_live -r-> merge_into`) instead of stopping.
    #[test]
    fn merge_individual_node_into_relocates_assertions_through_merge_chains() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();
        let role = calc_ctx.ontology_arenas_mut().alloc_role(Role::new());
        let individuals: Vec<_> = [10, 20, 30, 40, 50]
            .iter()
            .map(|&id| calc_ctx.ontology_arenas_mut().alloc_individual(Individual::new(id)))
            .collect();
        let mut allocate_nominal =
            |individual, tag: i64, calc_ctx: &mut CalculationAlgorithmContextBase| {
                let node = calc_ctx
                    .process_context_mut()
                    .alloc_node(IndividualProcessNode::new(Id::NONE));
                calc_ctx
                    .process_context_mut()
                    .node_mut(node)
                    .set_individual_node_id(-tag)
                    .set_individual_type(IndividualType::Nominal)
                    .set_nominal_individual(individual);
                calc_ctx
                    .processing_data_box_mut()
                    .individual_process_node_vector_mut()
                    .set_data(-tag, node);
                node
            };
        let merge_into = allocate_nominal(individuals[0], 10, &mut calc_ctx);
        let merged = allocate_nominal(individuals[1], 20, &mut calc_ctx);
        let chained = allocate_nominal(individuals[2], 30, &mut calc_ctx);
        let source_live = allocate_nominal(individuals[3], 40, &mut calc_ctx);
        let source_chained = allocate_nominal(individuals[4], 50, &mut calc_ctx);
        let base = calc_ctx.get_or_create_base_dependency_track_point();
        for (from, into_id) in [(chained, -20), (source_chained, -40)] {
            calc_ctx
                .process_context_mut()
                .node_mut(from)
                .set_merged_dependency_track_point(base);
            calc_ctx
                .process_context_mut()
                .node_mut(from)
                .set_merged_into_individual_node_id(into_id);
        }
        let forward = RoleAssertion {
            role,
            individual: individuals[2],
        };
        let reverse = ReverseRoleAssertion {
            individual: individuals[4],
            role,
            role_assertion: role.raw,
        };
        calc_ctx
            .process_context_mut()
            .node_mut(merged)
            .set_assertion_role_assertions(vec![forward])
            .set_reverse_assertion_role_assertions(vec![reverse]);

        algo.merge_individual_node_into(merge_into, merged, base, &mut calc_ctx);
        assert!(!calc_ctx.has_pending_signal(), "merge stopped");
        assert_eq!(
            algo.resolve_native_merge_chain(chained, &mut calc_ctx).map(|(n, _, d)| (n, d)),
            Some((merge_into, true))
        );
        assert!(algo
            .ht_role_successor_links(merge_into, role, &calc_ctx)
            .iter()
            .any(|&(_, successor)| successor == merge_into));
        assert!(algo
            .ht_role_successor_links(source_live, role, &calc_ctx)
            .iter()
            .any(|&(_, successor)| successor == merge_into));
    }

    #[test]
    fn merge_individual_node_into_transfers_value_backed_role_assertions() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();
        let role = calc_ctx.ontology_arenas_mut().alloc_role(Role::new());
        let merge_into_individual = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(10));
        let merged_individual = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(20));
        let forward_target_individual = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(30));
        let reverse_source_individual = calc_ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(40));

        let mut allocate_nominal =
            |individual, tag: i64, calc_ctx: &mut CalculationAlgorithmContextBase| {
                let node = calc_ctx
                    .process_context_mut()
                    .alloc_node(IndividualProcessNode::new(Id::NONE));
                calc_ctx
                    .process_context_mut()
                    .node_mut(node)
                    .set_individual_node_id(-tag)
                    .set_individual_type(IndividualType::Nominal)
                    .set_nominal_individual(individual);
                calc_ctx
                    .processing_data_box_mut()
                    .individual_process_node_vector_mut()
                    .set_data(-tag, node);
                node
            };
        let merge_into = allocate_nominal(merge_into_individual, 10, &mut calc_ctx);
        let merged = allocate_nominal(merged_individual, 20, &mut calc_ctx);
        let forward_target = allocate_nominal(forward_target_individual, 30, &mut calc_ctx);
        let reverse_source = allocate_nominal(reverse_source_individual, 40, &mut calc_ctx);
        let forward = RoleAssertion {
            role,
            individual: forward_target_individual,
        };
        let reverse = ReverseRoleAssertion {
            individual: reverse_source_individual,
            role,
            role_assertion: role.raw,
        };
        calc_ctx
            .process_context_mut()
            .node_mut(merged)
            .set_assertion_role_assertions(vec![forward])
            .set_reverse_assertion_role_assertions(vec![reverse]);

        let merge_dependency = calc_ctx.get_or_create_base_dependency_track_point();
        algo.merge_individual_node_into(merge_into, merged, merge_dependency, &mut calc_ctx);
        let survivor = calc_ctx.process_context().node(merge_into);
        // The chains stay with their owner; only the links move.
        assert!(survivor.assertion_role_assertions().is_empty());
        assert!(survivor.reverse_assertion_role_assertions().is_empty());
        assert!(algo
            .ht_role_successor_links(merge_into, role, &calc_ctx)
            .iter()
            .any(|&(_, successor)| successor == forward_target));
        assert!(algo
            .ht_role_successor_links(reverse_source, role, &calc_ctx)
            .iter()
            .any(|&(_, successor)| successor == merge_into));
    }

    #[test]
    fn merge_individual_node_into_clears_all_blocking_and_caching_flags_on_invalid_merge() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(individual)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
            );
        let stale_flags = IndividualProcessNode::PRF_SATISFIABLECACHED
            | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
            | IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED
            | IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED
            | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED
            | IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
            | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED
            | IndividualProcessNode::PRF_REUSINGINDIVIDUAL
            | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED
            | IndividualProcessNode::PRF_DIRECTBLOCKED
            | IndividualProcessNode::PRF_INDIRECTBLOCKED
            | IndividualProcessNode::PRF_PROCESSINGBLOCKED
            | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED;
        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .add_processing_restriction_flags(stale_flags);

        algo.merge_individual_node_into(merge_into, individual, TrackPointId::NONE, &mut calc_ctx);

        let target = calc_ctx.process_context().node(merge_into);
        assert!(target.has_partial_processing_restriction_flags(
            IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
        ));
        assert!(
            !target.has_partial_processing_restriction_flags(stale_flags),
            "merging a PRF_INVALIDBLOCKINGORCACHING node must clear all stale caching and blocking flags"
        );
    }

    #[test]
    fn merge_individual_node_into_preserves_anc_sat_cached_while_parent_still_cached() {
        let _test_env = crate::test_env::read();
        use super::super::super::process::edge::IndividualLinkEdge;

        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut calc_ctx = CalculationAlgorithmContextBase::new();

        let parent = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let merge_into = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual1 = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let individual2 = calc_ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));

        calc_ctx
            .process_context_mut()
            .node_mut(parent)
            .set_individual_node_id(1)
            .add_processing_restriction_flags(IndividualProcessNode::PRF_SATISFIABLECACHED);
        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .set_individual_node_id(2)
            .set_individual_ancestor_depth(1)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED,
            );
        calc_ctx
            .process_context_mut()
            .node_mut(individual1)
            .set_individual_node_id(3)
            .set_individual_ancestor_depth(1);
        calc_ctx
            .process_context_mut()
            .node_mut(individual2)
            .set_individual_node_id(4)
            .set_individual_ancestor_depth(1);

        let mut anc_edge = IndividualLinkEdge::new();
        anc_edge
            .set_source_individual(parent)
            .set_destination_individual(merge_into);
        let anc_edge_id = calc_ctx.process_context_mut().alloc_edge(anc_edge);
        calc_ctx
            .process_context_mut()
            .node_mut(merge_into)
            .set_ancestor_link(anc_edge_id);

        // Parent still holds PRF_SATISFIABLECACHED (invalid blocker): merging into
        // child must NOT abolish PRF_ANCESTORSATISFIABLECACHED.
        algo.merge_individual_node_into(merge_into, individual1, TrackPointId::NONE, &mut calc_ctx);
        assert!(
            !calc_ctx
                .process_context()
                .node(merge_into)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHEDABOLISHED,
                ),
            "must not abolish PRF_ANCESTORSATISFIABLECACHED while parent still carries PRF_SATISFIABLECACHED"
        );

        // Once parent clears PRF_SATISFIABLECACHED, an orphaned ancestor flag on the
        // survivor IS abolished on merge.
        calc_ctx
            .process_context_mut()
            .node_mut(parent)
            .clear_processing_restriction_flags(IndividualProcessNode::PRF_SATISFIABLECACHED);
        algo.merge_individual_node_into(merge_into, individual2, TrackPointId::NONE, &mut calc_ctx);
        assert!(
            calc_ctx
                .process_context()
                .node(merge_into)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHEDABOLISHED,
                ),
            "orphaned PRF_ANCESTORSATISFIABLECACHED should be abolished once parent no longer carries PRF_SATISFIABLECACHED"
        );
    }

    #[test]
    fn relocation_preserves_blocking_guards_into_atmost_anc_card_root_onto_and_minor_invariants() {
        let _test_env = crate::test_env::read();
        use super::super::super::model::concept::Concept;
        use super::super::super::model::op::{CCATLEAST, CCATMOST};
        use super::super::super::model::role::Role;
        use super::super::super::model::RoleId;
        use super::super::super::model::substrate::{NegLink, INVALID};
        use super::super::super::process::edge::IndividualLinkEdge;
        use super::super::super::process::node::IndividualType;
        use super::super::super::process::descriptor::ConceptDescriptor;
        use super::super::super::process::satellites::ReapplyConceptLabelSet;
        use super::super::super::process::{ConDescId, NodeId};

        let make_card_desc =
            |ctx: &mut CalculationAlgorithmContextBase,
             tag: i64,
             op_code: i64,
             role: RoleId,
             param: i64| {
                let mut c = Concept::new();
                c.set_concept_tag(tag);
                c.set_operator_code(op_code);
                c.set_role(role);
                c.set_parameter(param);
                let cid = ctx.ontology_arenas_mut().alloc_concept(c);
                let mut d = ConceptDescriptor::new();
                d.concept = cid;
                d.negated = false;
                ctx.process_context_mut().alloc_con_desc(d)
            };

        let set_single_label = |ctx: &mut CalculationAlgorithmContextBase, node: NodeId, desc: ConDescId| {
            let mut set = ReapplyConceptLabelSet::new(INVALID);
            set.insert_concept_get_clash_in_context(
                ctx.process_context(),
                ctx.ontology_arenas(),
                desc,
                TrackPointId::NONE,
                None,
                None,
                None,
            );
            let ls = ctx.process_context_mut().alloc_label_set(set);
            let n = ctx.process_context_mut().node_mut(node);
            n.use_reapply_con_label_set = ls;
            n.reapply_con_label_set = ls;
        };

        let clear_label = |ctx: &mut CalculationAlgorithmContextBase, node: NodeId| {
            let n = ctx.process_context_mut().node_mut(node);
            n.use_reapply_con_label_set = Id::NONE;
            n.reapply_con_label_set = Id::NONE;
        };

        let add_role_edge =
            |ctx: &mut CalculationAlgorithmContextBase, src: NodeId, dst: NodeId, role: RoleId| {
                let dst_id = ctx.process_context().node(dst).individual_node_id();
                let mut edge = IndividualLinkEdge::new();
                edge.set_source_individual(src)
                    .set_destination_individual(dst)
                    .set_link_role(role);
                let eid = ctx.process_context_mut().alloc_edge(edge);
                let hash = ctx.process_context_mut().node_successor_role_hash(src);
                ctx.process_context_mut()
                    .succ_role_hash_mut(hash)
                    .insert_successor_role_link(dst_id, eid);
            };

        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        // Roles r <-> inv_r.
        let r = ctx.ontology_arenas_mut().alloc_role(Role::new());
        let inv_r = ctx.ontology_arenas_mut().alloc_role(Role::new());
        ctx.ontology_arenas_mut().role_mut(r).set_inverse_role(inv_r);
        ctx.ontology_arenas_mut().role_mut(inv_r).set_inverse_role(r);

        // Non-root `from_ancestor` (has `parent` via `ancestor_link`) and nominal `merge_into`.
        let parent = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let from_ancestor = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let merge_into = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut()
            .node_mut(parent)
            .set_individual_node_id(1);
        ctx.process_context_mut()
            .node_mut(from_ancestor)
            .set_individual_node_id(2)
            .set_individual_type(IndividualType::Blockable)
            .add_processing_restriction_flags(IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION);
        ctx.process_context_mut()
            .node_mut(merge_into)
            .set_individual_node_id(3)
            .set_individual_type(IndividualType::Nominal);

        let mut anc_edge = IndividualLinkEdge::new();
        anc_edge
            .set_source_individual(parent)
            .set_destination_individual(from_ancestor);
        let anc_edge_id = ctx.process_context_mut().alloc_edge(anc_edge);
        ctx.process_context_mut()
            .node_mut(from_ancestor)
            .set_ancestor_link(anc_edge_id);

        add_role_edge(&mut ctx, from_ancestor, merge_into, r);

        // 1. Baseline invariant relocation returns true.
        assert!(
            algo.ht_ancestor_link_relocation_preserves_blocking(from_ancestor, merge_into, &ctx),
            "clean non-root relocation without affected cardinalities must preserve blocking"
        );

        // 2. Kills M1: CCATMOST on `in_roles` (`inv_r`) in nominal `merge_into`'s label
        //    with non-root `from_ancestor` (M3 cannot trigger) and empty `from_ancestor` label (M2 cannot trigger).
        let into_atmost_inv_r = make_card_desc(&mut ctx, 1001, CCATMOST, inv_r, 1);
        set_single_label(&mut ctx, merge_into, into_atmost_inv_r);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(from_ancestor, merge_into, &ctx),
            "M1: CCATMOST on merge_into for incoming role must reject skipping reactivation"
        );
        clear_label(&mut ctx, merge_into);

        // 3. Kills M2: CCATMOST / CCATLEAST(>1) on `out_roles` (`r`) in `from_ancestor`'s label.
        let anc_atmost_r = make_card_desc(&mut ctx, 1002, CCATMOST, r, 1);
        set_single_label(&mut ctx, from_ancestor, anc_atmost_r);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(from_ancestor, merge_into, &ctx),
            "M2: CCATMOST on from_ancestor for outgoing role must reject skipping reactivation"
        );
        let anc_atleast2_r = make_card_desc(&mut ctx, 1003, CCATLEAST, r, 2);
        set_single_label(&mut ctx, from_ancestor, anc_atleast2_r);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(from_ancestor, merge_into, &ctx),
            "M2: CCATLEAST(>1) on from_ancestor for outgoing role must reject skipping reactivation"
        );
        clear_label(&mut ctx, from_ancestor);

        // 4. Kills M3: probe-root `from_ancestor` (`ancestor_link = NONE`) with empty node labels
        //    (neither M1 nor M2 triggers), while `ontology_arenas` contains `into_atmost_inv_r` on `inv_r`.
        ctx.process_context_mut()
            .node_mut(from_ancestor)
            .set_ancestor_link(Id::NONE);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(from_ancestor, merge_into, &ctx),
            "M3: probe-root relocation with ontology-wide CCATMOST on incoming role must reject skipping"
        );
        ctx.process_context_mut()
            .node_mut(from_ancestor)
            .set_ancestor_link(anc_edge_id);

        // 5. Verifies MINOR #2 (`sr.negated` flips super-role bucket):
        //    `sub_r <= inv(opp_s)` puts `opp_s` in `in_roles`, so `CCATMOST` on `opp_s` at `merge_into` rejects.
        let mut ctx2 = CalculationAlgorithmContextBase::new();
        let sub_r = ctx2.ontology_arenas_mut().alloc_role(Role::new());
        let opp_s = ctx2.ontology_arenas_mut().alloc_role(Role::new());
        ctx2.ontology_arenas_mut()
            .role_mut(sub_r)
            .add_super_role_linker(NegLink { target: opp_s, negated: true });
        let p2 = ctx2.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        let a2 = ctx2.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        let m2 = ctx2.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx2.process_context_mut().node_mut(p2).set_individual_node_id(1);
        ctx2.process_context_mut()
            .node_mut(a2)
            .set_individual_node_id(2)
            .set_individual_type(IndividualType::Blockable)
            .add_processing_restriction_flags(IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION);
        ctx2.process_context_mut()
            .node_mut(m2)
            .set_individual_node_id(3)
            .set_individual_type(IndividualType::Nominal);
        let mut e2 = IndividualLinkEdge::new();
        e2.set_source_individual(p2).set_destination_individual(a2);
        let e2_id = ctx2.process_context_mut().alloc_edge(e2);
        ctx2.process_context_mut().node_mut(a2).set_ancestor_link(e2_id);
        add_role_edge(&mut ctx2, a2, m2, sub_r);
        let opp_atmost = make_card_desc(&mut ctx2, 2001, CCATMOST, opp_s, 1);
        set_single_label(&mut ctx2, m2, opp_atmost);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(a2, m2, &ctx2),
            "MINOR #2: negated super-role must flip into opposite role bucket"
        );

        // 6. Verifies MINOR #3 (`ro.is_inverse_functional()` on `in_roles`):
        let mut ctx3 = CalculationAlgorithmContextBase::new();
        let inv_func_in = ctx3.ontology_arenas_mut().alloc_role(Role::new());
        ctx3.ontology_arenas_mut()
            .role_mut(inv_func_in)
            .set_inverse_functional(true);
        let p3 = ctx3.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        let a3 = ctx3.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        let m3 = ctx3.process_context_mut().alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx3.process_context_mut().node_mut(p3).set_individual_node_id(1);
        ctx3.process_context_mut()
            .node_mut(a3)
            .set_individual_node_id(2)
            .set_individual_type(IndividualType::Blockable)
            .add_processing_restriction_flags(IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION);
        ctx3.process_context_mut()
            .node_mut(m3)
            .set_individual_node_id(3)
            .set_individual_type(IndividualType::Nominal);
        let mut e3 = IndividualLinkEdge::new();
        e3.set_source_individual(p3).set_destination_individual(a3);
        let e3_id = ctx3.process_context_mut().alloc_edge(e3);
        ctx3.process_context_mut().node_mut(a3).set_ancestor_link(e3_id);
        add_role_edge(&mut ctx3, m3, a3, inv_func_in);
        assert!(
            !algo.ht_ancestor_link_relocation_preserves_blocking(a3, m3, &ctx3),
            "MINOR #3: inverse-functional incoming role must reject skipping reactivation"
        );
    }
}
