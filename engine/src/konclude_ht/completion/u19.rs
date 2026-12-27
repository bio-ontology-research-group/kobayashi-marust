//! `completion::u19` — port unit #19 of the completion task-handle algorithm
//! (family: Blocking (pairwise / label-optimized / dynamic); 13 methods,
//! cpp ranges 17698–19322).
//!
//! Source (READ-ONLY): Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`.
//! Ported methods (in cpp order):
//!   - `hasOptimizedBlockingB2AutomateTransitionOperands`           [17698]
//!   - `isLabelConceptOptimizedBlocking`                            [18488]
//!   - `isLabelConceptSubSetBlocking`                               [18882]
//!   - `isLabelConceptEqualBlocking`                                [18896]
//!   - `isLabelConceptEqualPairwiseBlocking`                        [18904]
//!   - `isIndividualNodeBlocking`                                   [18927]
//!   - `detectIndividualNodeBlockedStatus`                          [18991]
//!   - `getBlockingIndividualNode`                                  [19121]
//!   - `continueIndividualNodeBlock`                                [19139]
//!   - `signatureCachedIndividualNodeBlock`                         [19172]
//!   - `clearBlockingCache`                                         [19193]
//!   - `getAncestorBlockingIndividualNode`                          [19199]
//!   - `getAnywhereBlockingIndividualNode`                          [19251]
//!
//! KONCLUDE-PORT-NOTE[ownership]: pointers become arena ids
//! (`CIndividualProcessNode*` → `NodeId`, `CConceptDescriptor*` → `ConDescId`,
//! `CConcept*` → `ConceptId`, `CRole*` → `RoleId`, `CReapplyConceptLabelSet*` →
//! `LabelSetId`, `CIndividualLinkEdge*` → `EdgeId`,
//! `CIndividualNodeBlockingTestData*` → `IndiBlockDataId`); the `calcAlgContext`
//! pointer becomes a threaded `&mut CalculationAlgorithmContextBase`. Per the W3.5
//! accessor convention a C++ `indi->getX()` resolves to
//! `calc_alg_context.process_context().node(id).get_x()` (read) /
//! `…process_context_mut().node_mut(id).set_x(v)` (mutate); the static
//! `concept->...` resolves through `calc_alg_context.ontology_arenas().concept(id)`;
//! a `CReapplyConceptLabelSet*` resolves through
//! `calc_alg_context.process_context().label_set(id)`; the databox is reached via
//! `calc_alg_context.processing_data_box_mut()`.
//!
//! KONCLUDE-PORT-NOTE[api]: the dynamic-blocking driver hangs off three SATELLITE
//! kinds that are still `process::stubs` markers with no methods —
//! `CIndividualNodeBlockingTestData` (`IndiBlockDataId`),
//! `CSignatureBlockingIndividualNodeConceptExpansionData` (`SigBlockConExpDataId`)
//! and `CBlockingAlternativeData`. Every `blockData->...` /
//! `sigBlockExpData->...` / `blockAltData->...` deref, the `CNodeSwitchHistory`
//! min-tag lookup, and the `CSuccessorRoleIterator` / `CReapplyQueueIterator` /
//! `CRoleSuccessorLinkIterator` / `CReapplyConceptLabelSetIterator` traversals
//! (whose iterator types are W2-DEFER stubs without `hasNext`/`next`) are marked
//! `// W6-DEFER[api]` with a control-flow-preserving placeholder. The branch/loop
//! structure, the node flag ops, the concept-operator dispatch, the label-set
//! count/contains tests, the databox getters and the `self.x(...)` sibling calls
//! are reproduced verbatim. No logic is dropped — only the unported satellite /
//! stub-iterator dereferences are stubbed.
//!
//! PORT-PENDING: the cross-unit Generic-helper siblings are not yet ported
//! (`is_label_concept_sub_set`, `is_label_concept_equal_set`,
//! `is_pairwise_label_concept_equal_set`, `contains_individual_node_concepts`,
//! `has_individuals_link`, `is_individual_node_concept_label_set_modified`) along
//! with the ancestor/successor/up-to-date/localize accessors
//! (`get_ancestor_individual`, `get_successor_individual`,
//! `get_up_to_date_individual{,_by_id}`, `get_localized_individual{,_by_id}`), the
//! saturation/nominal siblings (`detect_individual_node_saturation_cached`,
//! `propagate_individual_node_nominal_connection_status_to_ancestors`), the
//! propagation-binding blocking siblings
//! (`is_nominal_variable_propagation_binding_sub_set`,
//! `is_anonymous_variable_propagation_binding_analogous_path`), the unit-20
//! anywhere/hash search + successor-restriction siblings
//! (`get_anywhere_blocking_individual_node{,_linked_canidate_hashed,_canidate_hashed}`,
//! `propagate_indirect_successor_blocking`, `reactivate_indirect_blocked_successors`,
//! `add_individual_to_blocking_update_review_processing_queue`), and the unit-18
//! `establish_individual_node_signature_blocking`. They are invoked as `self.x(...)`
//! per the port convention with the faithful C++ argument list; the exact ported
//! signatures reconcile when those units land.

#![allow(dead_code)]
#![allow(unused_variables)]
#![allow(unused_mut)]

use super::super::model::op::{
    CCALL, CCAQSOME, CCATLEAST, CCATMOST, CCFS_ALL_AQALL_TYPE, CCFS_AQALL_TYPE, CCFS_AQAND_TYPE,
    CCSELF,
    CCSOME,
};
use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::{ConceptId, RoleId};
use super::super::process::node::IndividualProcessNode;
use super::super::process::reapply_sat::{
    BlockingAltDataId, BlockingAlternativeSignatureBlockingCandidateData,
    IndividualNodeBlockingTestData,
};
use super::super::process::stubs::IndiBlockDataId;
use super::super::process::{ConDescId, LabelSetId, NodeId, TrackPointId};

use super::context::CalculationAlgorithmContextBase;

/// The C++ `CBlockingAlternativeData**` out-parameter; the only concrete
/// subclass currently ported is `CBlockingAlternativeSignatureBlockingCandidateData`.
type BlockingAlternativeDataHandle = BlockingAltDataId;

/// What takes the place of a blocked node `w` in the model.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockModel {
    /// The blocker itself (c-blocking).
    Redirect,
    /// A copy of the blocker and of the tree below it (a-blocking).
    Copy,
    /// A copy per redirected link of everything connected to the blocker
    /// (c-blocking of counted successors that share an image).
    Unravel,
}

/// Such a node is not expanded whether it is blocked or not
/// (`is_individual_node_processing_blocked` returns before it looks at
/// the block), so the model does not use its block.
const NOT_EXPANDED_FOR_ANOTHER_REASON: Cint64 = IndividualProcessNode::PRF_INDIRECTBLOCKED
    | IndividualProcessNode::PRF_SATISFIABLECACHED
    | IndividualProcessNode::PRF_ANCESTORSATISFIABLECACHED
    | IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED
    | IndividualProcessNode::PRF_ANCESTORSIGNATUREBLOCKINGCACHED
    | IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED
    | IndividualProcessNode::PRF_ANCESTORREUSINGINDIVIDUALBLOCKED
    | IndividualProcessNode::PRF_COMPLETIONGRAPHCACHED;

impl super::algorithm::CompletionTaskHandleAlgorithm {
    /// Whether an at-most restriction in the label of the nominal `o`
    /// counts `w_pred` (and so a copy of it): a positive `<=n S.C` or a
    /// negated `>=n S.C` with `w_pred` an `S`-neighbour of `o` and `w_pred`
    /// in `C` (docs/HYBRID-CB-HT.md section 25). A restriction that also
    /// counts `replaced`, the node the copy stands for, is left out: the copy
    /// takes its place in the count.
    fn nominal_bound_counts_copy(
        &mut self,
        o: NodeId,
        w_pred: NodeId,
        replaced: Option<NodeId>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let o_set = {
            let n = calc_alg_context.process_context().node(o);
            if n.use_reapply_con_label_set.is_some() {
                n.use_reapply_con_label_set
            } else {
                n.reapply_con_label_set
            }
        };
        if o_set.is_none() {
            return false;
        }
        let w_set = calc_alg_context.process_context().node(w_pred).use_reapply_con_label_set;
        let mut bounds: Vec<(RoleId, Vec<NegLink<ConceptId>>, bool)> = Vec::new();
        {
            let mut it = calc_alg_context
                .process_context()
                .label_set(o_set)
                .get_concept_label_set_iterator(false, false, false);
            while it.has_next() {
                let con_des = it.next(true, calc_alg_context.process_context());
                if con_des.is_none() {
                    continue;
                }
                let (concept, negated) = {
                    let pc = calc_alg_context.process_context();
                    (pc.con_desc(con_des).get_concept(), pc.con_desc(con_des).is_negated())
                };
                let c = calc_alg_context.ontology_arenas().concept(concept);
                let op = c.get_operator_code();
                if (!negated && op == CCATMOST) || (negated && op == CCATLEAST) {
                    bounds.push((c.get_role(), c.get_operand_list().to_vec(), negated));
                }
            }
        }
        for (role, ops, _) in bounds {
            let mut oo = o;
            let mut wp = w_pred;
            if !self.has_individuals_link(&mut oo, &mut wp, role, false, calc_alg_context) {
                continue;
            }
            if ops.is_empty()
                || !self.contains_individual_node_concepts_label_negated(
                    w_set,
                    &ops,
                    true,
                    calc_alg_context,
                )
            {
                if let Some(w) = replaced {
                    let w_set = calc_alg_context.process_context().node(w).use_reapply_con_label_set;
                    let mut oo = o;
                    let mut ww = w;
                    if self.has_individuals_link(&mut oo, &mut ww, role, false, calc_alg_context)
                        && (ops.is_empty()
                            || self.contains_individual_node_concepts_label_negated(
                                w_set,
                                &ops,
                                false,
                                calc_alg_context,
                            ))
                    {
                        continue;
                    }
                }
                return true;
            }
        }
        false
    }

    /// The count test of B6 for `not (<=n role.C)` at `v`, that is
    /// `>=n+1 role.C` (docs/HYBRID-CB-HT.md section 25). C-blocking `w` by
    /// `w_pred` redirects the edge `v -> w` to `w_pred`. Every
    /// `role`-successor of `v` in `C` then stands for its image: `w_pred` for
    /// `w`, its blocker for a directly blocked successor (counted as
    /// c-blocked, which is the worst case), itself otherwise. The redirects
    /// break the restriction when they merge two counted successors into one
    /// image and leave fewer than `cardinality` images. Fewer counted
    /// successors than `cardinality` means the at-least rule at `v` has not
    /// produced them all yet; each one that it adds and that a block would
    /// merge into an existing image meets this test in its own blocking test.
    fn b6_redirect_collides(
        &mut self,
        v_node: NodeId,
        w_node: NodeId,
        w_pred_node: NodeId,
        role: RoleId,
        op_linker: &[NegLink<ConceptId>],
        cardinality: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (w_id, w_pred_id) = {
            let pc = calc_alg_context.process_context();
            (
                pc.node(w_node).individual_node_id(),
                pc.node(w_pred_node).individual_node_id(),
            )
        };
        let mut images: Vec<Cint64> = Vec::new();
        let mut counted: Cint64 = 0;
        for (_, succ) in self.ht_role_successor_links(v_node, role, calc_alg_context) {
            let succ_con_set = calc_alg_context
                .process_context()
                .node(succ)
                .use_reapply_con_label_set;
            if !self.contains_individual_node_concepts_label_negated(
                succ_con_set,
                op_linker,
                false,
                calc_alg_context,
            ) {
                continue;
            }
            counted += 1;
            let image = {
                let pc = calc_alg_context.process_context();
                let n = pc.node(succ);
                let blocker = n.blocker_individual_node();
                if n.individual_node_id() == w_id {
                    w_pred_id
                } else if n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_DIRECTBLOCKED,
                ) && blocker.is_some()
                {
                    pc.node(blocker).individual_node_id()
                } else {
                    n.individual_node_id()
                }
            };
            if !images.contains(&image) {
                images.push(image);
            }
        }
        let after = images.len() as Cint64;
        after < counted && after < cardinality
    }

    /// Whether `start` and everything connected to it through blockable nodes
    /// may be copied any number of times next to the nominals.
    ///
    /// C-blocking redirects links to the blocker. When two counted successors
    /// of one node get the same image, the graph is no model, but it can be
    /// unravelled: every redirected link leads to its own copy of the
    /// blocker, and every copy has the label and the neighbour counts of its
    /// original. Nominals are not copied, so each copy of a neighbour of a
    /// nominal is one more neighbour of it. The unravelling is a model iff no
    /// at-most restriction at a nominal counts a copied node.
    ///
    /// The nodes copied are those reachable from the blocker over links
    /// between blockable nodes and from a blocked node to its blocker. The
    /// walk has no size limit: a refusal for size alone would come back for
    /// every later block of a graph that only grows, and the search would not
    /// end.
    fn copies_keep_nominal_bounds(
        &mut self,
        start: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context.ontology_arenas().individual_count() == 0 {
            return true;
        }
        if self.nominal_room_connected.as_ref().is_some_and(|known| known.contains(&start)) {
            return true;
        }
        let mut copied: Vec<NodeId> = vec![start];
        let mut seen: crate::fxhash::FxHashSet<NodeId> = copied.iter().copied().collect();
        let mut next = 0;
        while next < copied.len() {
            let node = copied[next];
            next += 1;
            let mut reached = self.ht_live_neighbours(node, calc_alg_context);
            let (direct_blocked, blocker) = {
                let n = calc_alg_context.process_context().node(node);
                (
                    n.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_DIRECTBLOCKED,
                    ),
                    n.blocker_individual_node(),
                )
            };
            if direct_blocked && blocker.is_some() {
                reached.push(self.get_up_to_date_individual(blocker, calc_alg_context));
            }
            for other in reached {
                if other.is_none() {
                    return false;
                }
                if calc_alg_context.process_context().node(other).is_nominal_individual_node() {
                    if self.nominal_bound_counts_copy(other, node, None, calc_alg_context) {
                        return false;
                    }
                } else if !self
                    .nominal_room_connected
                    .as_ref()
                    .is_some_and(|known| known.contains(&other))
                    && seen.insert(other)
                {
                    copied.push(other);
                }
            }
        }
        if let Some(known) = self.nominal_room_connected.as_mut() {
            known.extend(copied);
        }
        true
    }

    /// The nodes of the tree below `root` with `root` itself (first). Live
    /// blockable nodes only; a blocked node of the tree is not followed to its
    /// blocker. The walk leaves out the nodes of `skip` below `root`.
    fn blockable_subtree(
        &mut self,
        root: NodeId,
        skip: Option<&crate::fxhash::FxHashSet<NodeId>>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Vec<NodeId> {
        let mut tree: Vec<NodeId> = vec![root];
        let mut seen: crate::fxhash::FxHashSet<NodeId> = tree.iter().copied().collect();
        let mut next = 0;
        while next < tree.len() {
            let node = tree[next];
            next += 1;
            let depth = calc_alg_context.process_context().node(node).individual_ancestor_depth();
            for other in self.ht_live_neighbours(node, calc_alg_context) {
                let n = calc_alg_context.process_context().node(other);
                if !n.is_nominal_individual_node()
                    && n.individual_ancestor_depth() > depth
                    && !skip.is_some_and(|known| known.contains(&other))
                    && seen.insert(other)
                {
                    tree.push(other);
                }
            }
        }
        tree
    }

    /// Whether the nominal `o` may use `d` as a witness of a some or at-least
    /// restriction and loses it when `d` leaves the model. With `image`, the
    /// node that takes the place of `d`, a link from `o` to the image over
    /// the same role keeps the witness; for a restriction to two or more
    /// neighbours only if the image is a new element (`image_is_copy`),
    /// because otherwise it may have been counted already.
    ///
    /// With `removed`, the nodes that leave the model together with `d`, the
    /// restriction also holds if `o` has as many other witnesses as it needs
    /// among the nodes that stay in the model (`stays_in_model`). Two nodes of
    /// the accepted graph are two elements of the model, so a restriction to
    /// `n` neighbours needs `n` such nodes.
    pub(super) fn nominal_loses_witness(
        &mut self,
        o: NodeId,
        d: NodeId,
        image: Option<NodeId>,
        image_is_copy: bool,
        removed: Option<&crate::fxhash::FxHashSet<NodeId>>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let o_set = calc_alg_context.process_context().node(o).use_reapply_con_label_set;
        if o_set.is_none() {
            return false;
        }
        let d_set = calc_alg_context.process_context().node(d).use_reapply_con_label_set;
        let mut generating: Vec<(RoleId, Vec<NegLink<ConceptId>>, bool, Cint64)> = Vec::new();
        {
            let pc = calc_alg_context.process_context();
            let onto = calc_alg_context.ontology_arenas();
            let mut it = pc.label_set(o_set).get_concept_label_set_iterator(false, false, false);
            while it.has_next() {
                let con_des = it.next(true, pc);
                if con_des.is_none() {
                    continue;
                }
                let negated = pc.con_desc(con_des).is_negated();
                let c = onto.concept(pc.con_desc(con_des).get_concept());
                let (negate_ops, needed) = match (c.get_operator_code(), negated) {
                    (CCSOME | CCAQSOME, false) => (false, 1),
                    (CCALL, true) => (true, 1),
                    (CCATLEAST, false) => (false, c.get_parameter()),
                    (CCATMOST, true) => (false, c.get_parameter() + 1),
                    _ => continue,
                };
                generating.push((c.get_role(), c.get_operand_list().to_vec(), negate_ops, needed));
            }
        }
        for (role, ops, negate_ops, needed) in generating {
            let (mut oo, mut dd) = (o, d);
            if !self.has_individuals_link(&mut oo, &mut dd, role, false, calc_alg_context)
                || !(ops.is_empty()
                    || self.contains_individual_node_concepts_label_negated(
                        d_set,
                        &ops,
                        negate_ops,
                        calc_alg_context,
                    ))
            {
                continue;
            }
            if let Some(image) = image.filter(|_| needed <= 1 || image_is_copy) {
                let (mut oo, mut ii) = (o, image);
                if self.has_individuals_link(&mut oo, &mut ii, role, false, calc_alg_context) {
                    continue;
                }
            }
            if let Some(removed) = removed {
                let mut others: Vec<NodeId> = Vec::new();
                for (_, other) in self.ht_role_successor_links(o, role, calc_alg_context) {
                    let label = calc_alg_context.process_context().node(other).use_reapply_con_label_set;
                    if !removed.contains(&other)
                        && !others.contains(&other)
                        && (ops.is_empty()
                            || self.contains_individual_node_concepts_label_negated(
                                label,
                                &ops,
                                negate_ops,
                                calc_alg_context,
                            ))
                        && self.stays_in_model(other, calc_alg_context)
                    {
                        others.push(other);
                    }
                }
                if others.len() as Cint64 >= needed {
                    self.block_kept_by_other_witnesses = true;
                    continue;
                }
            }
            return true;
        }
        false
    }

    /// Whether `node` is an element of every model that the graph stands for:
    /// a nominal, or a node that neither is blocked or answered from a cache
    /// nor lies below such a node.
    fn stays_in_model(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut node = node;
        loop {
            let n = calc_alg_context.process_context().node(node);
            if n.is_nominal_individual_node() {
                return true;
            }
            if n.has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_DIRECTBLOCKED | NOT_EXPANDED_FOR_ANOTHER_REASON,
            ) {
                return false;
            }
            if !n.has_individual_ancestor() {
                return true;
            }
            let mut child = node;
            let parent = self.get_ancestor_individual(&mut child, calc_alg_context);
            if parent.is_none() {
                return false;
            }
            node = parent;
        }
    }

    /// KM-SOUNDNESS-GATE[nominal-block]: the one condition on nominals that
    /// every accepted block of `w` (child of `v`) by `w_pred` meets. Labels
    /// and the number restrictions of tree nodes are the business of B1-B6.
    ///
    /// The model removes `w` and the tree below it, and puts in place of `w`
    /// (`BlockModel`): `w_pred` itself; a copy of `w_pred` with the tree
    /// below it; or, for shared images, copies of everything connected to
    /// `w_pred`. Nominals stay as they are and are never copied. A nominal
    /// `o` is satisfied in the model if
    ///
    /// 1. no at-most restriction of `o` counts a copied node, except where
    ///    the copy takes the place of a counted `w`;
    /// 2. `o` keeps its witnesses: no removed node is one, except where the
    ///    image of `w` takes its place;
    /// 3. the links of the images to `o` and to `v` respect the role axioms
    ///    (`block_breaks_role_axioms`).
    ///
    /// The condition is decisive on the final graph, where
    /// `ht_refuse_invalid_blocks` tests each block. Before that only the role
    /// axioms are tested here, except for nodes that were refused already.
    /// docs/HYBRID-CB-HT.md section 30.
    fn nominals_allow_block(
        &mut self,
        v: NodeId,
        w: NodeId,
        w_pred: NodeId,
        model: BlockModel,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context.ontology_arenas().individual_count() == 0 {
            return true;
        }
        let (any, cyclic) = self.block_breaks_role_axioms(v, w, w_pred, calc_alg_context);
        if any || (cyclic && model != BlockModel::Copy) {
            return false;
        }
        if super::ht_no_nominal_block_test() || super::ht_no_b4a_nominal_guard() {
            return model != BlockModel::Unravel
                || self.copies_keep_nominal_bounds(w_pred, calc_alg_context);
        }
        // Before the fixpoint a nominal may still have to merge its neighbours
        // or turn them into nominals. A block refused now would let the tree
        // grow, and the deterministic rules that grow it run before the
        // number restriction of the nominal: the tree would grow for ever.
        // So the condition is tested when no rule is left, and from then on
        // for the nodes refused there.
        if !self.strict_nominal_blocks
            && !self
                .nodes_with_refused_block
                .contains(&calc_alg_context.process_context().node(w).individual_node_id())
        {
            return true;
        }
        let removed = self.blockable_subtree(w, None, calc_alg_context);
        let removed_set: crate::fxhash::FxHashSet<NodeId> = removed.iter().copied().collect();
        for d in removed {
            for o in self.ht_live_neighbours(d, calc_alg_context) {
                // The link between `v` and `w` is kept for the image.
                if (d == w && o == v)
                    || !calc_alg_context.process_context().node(o).is_nominal_individual_node()
                {
                    continue;
                }
                let image = (d == w).then_some(w_pred);
                if self.nominal_loses_witness(
                    o,
                    d,
                    image,
                    model != BlockModel::Redirect,
                    Some(&removed_set),
                    calc_alg_context,
                ) {
                    return false;
                }
            }
        }
        match model {
            BlockModel::Redirect => true,
            BlockModel::Unravel => self.copies_keep_nominal_bounds(w_pred, calc_alg_context),
            BlockModel::Copy => {
                let known = self.nominal_room_below.take();
                let copied = self.blockable_subtree(w_pred, known.as_ref(), calc_alg_context);
                self.nominal_room_below = known;
                for &node in &copied {
                    let replaced = (node == w_pred).then_some(w);
                    for o in self.ht_live_neighbours(node, calc_alg_context) {
                        if calc_alg_context.process_context().node(o).is_nominal_individual_node()
                            && self.nominal_bound_counts_copy(o, node, replaced, calc_alg_context)
                        {
                            return false;
                        }
                    }
                }
                if let Some(known) = self.nominal_room_below.as_mut() {
                    // `w_pred` itself was tested against `w`, not alone.
                    known.extend(copied.into_iter().filter(|&node| node != w_pred));
                }
                true
            }
        }
    }

    /// KM-SOUNDNESS-GATE[block-revalidation]: test every direct block again
    /// before a clash-free graph is accepted. Returns whether some block was
    /// refused; its node is then queued and the completion must go on.
    ///
    /// A block next to a nominal can become invalid without a change of the
    /// blocked node, its parent or its blocker: the nominal gains an at-most
    /// restriction that counts the blocker, or a sibling merges into a
    /// nominal and leaves two counted successors with one image. The
    /// modification of a nominal is not propagated to its neighbours, and
    /// doing so would retest most blocks after most steps; at the fixpoint
    /// each block is tested once.
    ///
    /// A refused block is retested by the ordinary detection with the same
    /// criteria, so the node expands or finds another blocker. If the same
    /// blocks are refused at `MAX_EQUAL_REFUSALS` fixpoints of one branch in a
    /// row, the search stops without a verdict.
    pub(super) fn ht_refuse_invalid_blocks(
        &mut self,
        previously_refused: &mut (Vec<(Cint64, Cint64)>, u32),
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        const MAX_EQUAL_REFUSALS: u32 = 8;
        if calc_alg_context.ontology_arenas().individual_count() == 0 {
            return false;
        }
        let (lo, hi) = {
            let v = calc_alg_context.processing_data_box().individual_process_node_vector();
            (v.get_item_min_index(), v.get_item_max_index())
        };
        let base_index = self.blocking_base_index.clone();
        let mut affected: Option<crate::fxhash::FxHashSet<Cint64>> = None;
        let mut refused: Vec<(Cint64, Cint64)> = Vec::new();
        self.nominal_room_connected = Some(Default::default());
        self.nominal_room_below = Some(Default::default());
        for id in lo..=hi {
            let node = calc_alg_context
                .processing_data_box()
                .individual_process_node_vector()
                .get_data(id);
            if node.is_none() {
                continue;
            }
            // Nothing that the test of this base block reads has changed. The
            // node record is that of the base, so the block is the same one.
            let mut known_valid = false;
            if let Some(index) = base_index.as_ref() {
                if let Some(block) = index.valid_block_slot(id).and_then(|slot| slot.get()) {
                    if affected.is_none() {
                        affected = Some(self.ht_nodes_affected_since_base(index, calc_alg_context));
                    }
                    let affected = affected.as_ref().expect("computed above");
                    if block.node == node
                        && ![id, block.blocker_id, block.parent_id]
                            .iter()
                            .any(|id| affected.contains(id))
                    {
                        if !super::ht_verify_base_blocks() {
                            continue;
                        }
                        known_valid = true;
                    }
                }
            }
            let blocker = {
                let n = calc_alg_context.process_context().node(node);
                if !n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_DIRECTBLOCKED,
                ) || n.has_merged_into_individual_node_id()
                    || n.has_purged_blocked_processing_restriction_flags()
                    || n.has_partial_processing_restriction_flags(NOT_EXPANDED_FOR_ANOTHER_REASON)
                {
                    continue;
                }
                n.blocker_individual_node()
            };
            if blocker.is_none() {
                // Blocked by something other than a node of this graph.
                continue;
            }
            let blocker = self.get_up_to_date_individual(blocker, calc_alg_context);
            // A block of the retained base outside the affected region reads
            // the same data as in the base: one test serves every job.
            let mut unchanged_since_base = false;
            let mut parent_id = 0;
            if let Some(index) = base_index.as_ref().filter(|index| {
                blocker.is_some()
                    && node.index() < index.base_node_count
                    && blocker.index() < index.base_node_count
            }) {
                if affected.is_none() {
                    affected = Some(self.ht_nodes_affected_since_base(index, calc_alg_context));
                }
                let affected = affected.as_ref().expect("computed above");
                let mut own = node;
                let parent = self.get_ancestor_individual(&mut own, calc_alg_context);
                let pc = calc_alg_context.process_context();
                parent_id = if parent.is_some() { pc.node(parent).individual_node_id() } else { 0 };
                unchanged_since_base = parent.is_some()
                    && [node, blocker, parent]
                        .into_iter()
                        .all(|n| !affected.contains(&pc.node(n).individual_node_id()));
            }
            let mut alternative: BlockingAlternativeDataHandle = Id::NONE;
            self.strict_nominal_blocks = true;
            self.block_kept_by_other_witnesses = false;
            let valid = blocker.is_some()
                && self.is_individual_node_valid_blocker(blocker, calc_alg_context)
                && self.is_individual_node_blocking(
                    node,
                    blocker,
                    Id::NONE,
                    false,
                    &mut alternative,
                    calc_alg_context,
                );
            self.strict_nominal_blocks = false;
            if calc_alg_context.has_pending_signal() {
                self.nominal_room_connected = None;
                self.nominal_room_below = None;
                return true;
            }
            if known_valid {
                report_base_block_check(valid, id);
                if !valid {
                    std::process::abort();
                }
            }
            if valid {
                if let Some(index) = base_index.as_ref().filter(|_| {
                    unchanged_since_base && !self.block_kept_by_other_witnesses
                }) {
                    let blocker_id =
                        calc_alg_context.process_context().node(blocker).individual_node_id();
                    if let Some(slot) = index.valid_block_slot(id) {
                        let _ = slot.set(super::u20::ValidBaseBlock { node, blocker_id, parent_id });
                    }
                }
                continue;
            }
            let blocker_id = if blocker.is_some() {
                calc_alg_context.process_context().node(blocker).individual_node_id()
            } else {
                Cint64::MIN
            };
            refused.push((id, blocker_id));
            self.nodes_with_refused_block.insert(id);
            if super::block_test_trace_enabled() {
                let pc = calc_alg_context.process_context();
                eprintln!(
                    "BLOCK-REFUSED at fixpoint: node={id} blocker={blocker_id} valid={} flags={:x} blocker_flags={:x} equal={}",
                    self.is_individual_node_valid_blocker(blocker, calc_alg_context),
                    pc.node(node).processing_restriction_flags(),
                    if blocker.is_some() { pc.node(blocker).processing_restriction_flags() } else { 0 },
                    previously_refused.1,
                );
            }
            let localized = self.get_localized_individual(node, true, calc_alg_context);
            if localized != node {
                self.nominal_room_connected = Some(Default::default());
                self.nominal_room_below = Some(Default::default());
            }
            calc_alg_context
                .process_context_mut()
                .node_mut(localized)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED,
                );
            self.add_individual_to_processing_queue(localized, calc_alg_context);
        }
        self.nominal_room_connected = None;
        self.nominal_room_below = None;
        if refused.is_empty() {
            return false;
        }
        if refused == previously_refused.0 {
            previously_refused.1 += 1;
            if previously_refused.1 >= MAX_EQUAL_REFUSALS {
                calc_alg_context.raise_stop(false);
            }
        } else {
            *previously_refused = (refused, 0);
        }
        true
    }

    /// Ids of the nodes whose blocking tests may give another result than in
    /// the retained base. The list of what the test reads, and why this region
    /// covers it: docs/HYBRID-CB-HT.md section 30.2. A change reaches the
    /// neighbours of the changed node, and from a blockable node on also what
    /// is connected to it; it does not pass through a nominal that is itself
    /// unchanged.
    fn ht_nodes_affected_since_base(
        &mut self,
        index: &super::u20::BlockingBaseIndex,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> crate::fxhash::FxHashSet<Cint64> {
        let mut affected: crate::fxhash::FxHashSet<Cint64> = Default::default();
        let mut open: Vec<NodeId> = Vec::new();
        let changed = calc_alg_context.process_context().nodes_changed_since_retained_base(
            &index.owners,
            index.base_node_count,
            index.base_epoch_depth,
        );
        for node in changed {
            let id = calc_alg_context.process_context().node(node).individual_node_id();
            if affected.insert(id) {
                open.push(node);
            }
        }
        while let Some(node) = open.pop() {
            // The record in use now: a job can have replaced the node by a copy.
            let id = calc_alg_context.process_context().node(node).individual_node_id();
            let current = calc_alg_context
                .processing_data_box()
                .individual_process_node_vector()
                .get_data(id);
            let node = if current.is_some() { current } else { node };
            let mut reached = self.ht_live_neighbours(node, calc_alg_context);
            // A node with another block than in the base is itself changed.
            reached.extend(index.blocked_by.get(&id).into_iter().flatten().copied());
            for other in reached {
                let pc = calc_alg_context.process_context();
                if affected.insert(pc.node(other).individual_node_id())
                    && !pc.node(other).is_nominal_individual_node()
                {
                    open.push(other);
                }
            }
        }
        affected
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::hasOptimizedBlockingB2AutomateTransitionOperands`.
    ///
    /// Fully ported: the operand recursion / role match dispatch over `CConcept`
    /// and the `vConSet->containsConcept` test all resolve against the ported
    /// terminology + label-set arenas.
    pub fn has_optimized_blocking_b2_automate_transition_operands(
        &mut self,
        concept: ConceptId,
        role: RoleId,
        v_con_set: LabelSetId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(OPTIMIZEDBLOCKINGB2AUTOMATETRANSACTIONTESTCOUNT,calcAlgContext);
        // cint64 opCode = concept->getOperatorCode();  (computed, unused in C++)
        let _op_code = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_operator_code();
        let con_operator = calc_alg_context
            .ontology_arenas()
            .concept(concept)
            .get_concept_operator();
        if con_operator.has_partial_operator_code_flag(CCFS_AQAND_TYPE) {
            // recursive
            let op_list = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_operand_list()
                .to_vec();
            for op_link in op_list {
                let op_concept = op_link.target;
                if !self.has_optimized_blocking_b2_automate_transition_operands(
                    op_concept,
                    role,
                    v_con_set,
                    calc_alg_context,
                ) {
                    return false;
                }
            }
        } else if con_operator.has_partial_operator_code_flag(CCFS_AQALL_TYPE) {
            let con_role = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_role();
            if con_role == role {
                let op_list = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_operand_list()
                    .to_vec();
                for op_link in op_list {
                    let op_concept = op_link.target;
                    if !self.label_set_contains_concept_resolved(
                        v_con_set,
                        op_concept,
                        false,
                        calc_alg_context,
                    ) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// The blocker's restrictions on `role` that the optimized blocking tests
    /// B2 (universals) and B3/B5 (at-most) read: the entries of its `role`
    /// reapply queue, plus every concept of its label whose role is `role`.
    ///
    /// Konclude reads the reapply queue alone (cpp 18514, 18567). A concept
    /// enters that queue only when its rule is applied, so a blocker whose
    /// universal or at-most restriction was not yet applied (still queued,
    /// or never processed because the node is saturation cached) passed B2
    /// and B3 vacuously and c-blocked a node it may not block. With
    /// `A ⊑ ∃r.Self`, functional `r`, `B ⊑ ∃r.A`, `A ⊑ ∃r⁻.B`, a
    /// saturation-cached `D` node with an empty `r` queue but `≤1 r` in its
    /// label blocked the `D` successor of `B`, and the bridge lost `B ⊑ A`.
    /// The label holds every such restriction, applied or not, so B2 and B3
    /// see them all; the queue entries keep any extended descriptor.
    fn optimized_blocking_blocker_role_restrictions(
        &mut self,
        w_pred_node: NodeId,
        role: RoleId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Vec<ConDescId> {
        let mut out: Vec<ConDescId> = Vec::new();
        let mut reapply_qu_it = calc_alg_context
            .process_context_mut()
            .node_role_reapply_iterator(w_pred_node, role, false);
        while reapply_qu_it.has_next() {
            let reapply_con_des = reapply_qu_it.next(calc_alg_context.process_context(), true);
            if reapply_con_des.is_none() {
                continue;
            }
            out.push(
                calc_alg_context
                    .process_context()
                    .reapply_con_desc(reapply_con_des)
                    .get_concept_descriptor(),
            );
        }
        let label = calc_alg_context
            .process_context()
            .node(w_pred_node)
            .use_reapply_con_label_set;
        if label.is_none() {
            return out;
        }
        let mut seen_set: Option<crate::fxhash::FxHashSet<(ConceptId, bool)>> = None;
        let mut label_it = calc_alg_context
            .process_context()
            .label_set(label)
            .get_concept_label_set_iterator(false, false, false);
        while label_it.has_next() {
            let con_des = label_it.next(true, calc_alg_context.process_context());
            if con_des.is_none() {
                continue;
            }
            let (concept, con_neg) = {
                let d = calc_alg_context.process_context().con_desc(con_des);
                (d.get_concept(), d.is_negated())
            };
            let (c_role, op_code, op) = {
                let c = calc_alg_context.ontology_arenas().concept(concept);
                (c.get_role(), c.get_operator_code(), c.get_concept_operator())
            };
            if c_role != role {
                continue;
            }
            // Only restrictions inspected by B2 (universals / negated-some / AQAND)
            // and B3/B5 (at-most / negated-at-least) can ever affect optimized
            // blocking. Skipping positive CCSOME (e.g. hundreds of ObjectHasValue
            // axioms on one role) avoids quadratic O(K^2) dedup on irrelevant entries.
            let relevant = (!con_neg
                && (op.has_partial_operator_code_flag(CCFS_ALL_AQALL_TYPE | CCFS_AQAND_TYPE)
                    || op_code == CCATMOST))
                || (con_neg && (op_code == CCSOME || op_code == CCATLEAST));
            if !relevant {
                continue;
            }
            let duplicate = if let Some(set) = seen_set.as_mut() {
                !set.insert((concept, con_neg))
            } else {
                let dup = out.iter().any(|&known| {
                    let d = calc_alg_context.process_context().con_desc(known);
                    d.get_concept() == concept && d.is_negated() == con_neg
                });
                if !dup && out.len() >= 16 {
                    let pc = calc_alg_context.process_context();
                    let mut set: crate::fxhash::FxHashSet<(ConceptId, bool)> = out
                        .iter()
                        .map(|&known| {
                            let d = pc.con_desc(known);
                            (d.get_concept(), d.is_negated())
                        })
                        .collect();
                    set.insert((concept, con_neg));
                    seen_set = Some(set);
                }
                dup
            };
            if !duplicate {
                out.push(con_des);
            }
        }
        out
    }

    /// The roles `r` with a disjoint role for which the graph has `a -r-> b`,
    /// links stored at `b` read through the inverse role.
    pub(crate) fn disjointness_roles_between(
        &self,
        a: NodeId,
        b: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<RoleId> {
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let (a_id, b_id) = (pc.node(a).individual_node_id(), pc.node(b).individual_node_id());
        let mut out: Vec<RoleId> = Vec::new();
        for (from, to_id, inverted) in [(a, b_id, false), (b, a_id, true)] {
            let mut it = pc.node_successor_role_iterator(from, to_id);
            while it.has_next() {
                let link = it.next(true);
                if link.is_none() {
                    continue;
                }
                let mut role = pc.edge(link).get_link_role();
                if inverted {
                    role = onto.role(role).get_inverse_role();
                }
                if role.is_some() && onto.role(role).has_disjoint_roles() && !out.contains(&role) {
                    out.push(role);
                }
            }
        }
        out
    }

    /// Whether `node` has a successor, over a role disjoint from one of
    /// `roles`, that is directly blocked by `blocker` (and is not `except`):
    /// the block redirects that link to `blocker`.
    fn has_disjoint_link_redirected_to(
        &self,
        node: NodeId,
        roles: &[RoleId],
        blocker: NodeId,
        except: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        let hash = pc.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return false;
        }
        let node_id = pc.node(node).individual_node_id();
        let blocker_id = pc.node(blocker).individual_node_id();
        let except_id = pc.node(except).individual_node_id();
        for &role in roles {
            for disjoint in onto.role(role).get_disjoint_role_list() {
                let mut it = pc
                    .role_succ_hash(hash)
                    .get_role_successor_link_iterator(pc.edges(), disjoint.target);
                while it.has_next() {
                    let link = it.next(true);
                    if link.is_none() {
                        continue;
                    }
                    let edge = pc.edge(link);
                    let source_id = pc.node(edge.get_source_individual()).individual_node_id();
                    let succ_id = if source_id == node_id {
                        pc.node(edge.get_destination_individual()).individual_node_id()
                    } else {
                        source_id
                    };
                    if succ_id == except_id {
                        continue;
                    }
                    let succ = calc_alg_context
                        .processing_data_box()
                        .individual_process_node_vector()
                        .get_data(succ_id);
                    if succ.is_none() {
                        continue;
                    }
                    let n = pc.node(succ);
                    let succ_blocker = n.blocker_individual_node();
                    if n.has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_DIRECTBLOCKED,
                    ) && succ_blocker.is_some()
                        && pc.node(succ_blocker).individual_node_id() == blocker_id
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Role disjointness, asymmetry and irreflexivity under a block of `w`
    /// (child of `v`) by `w_pred`. Returns `(any, cyclic)`.
    ///
    /// `any`: no block is possible. The model replaces `w` by `w_pred` or by a
    /// copy of it. A nominal `o` is not copied, so either one has every link
    /// of `w_pred` to `o` besides the links `o` has to `w` (`o` may be `v`),
    /// and the union holds two disjoint roles. The same holds between `v`
    /// and the copy when a child of `w_pred` is blocked by `v`.
    ///
    /// `cyclic`: `w` may not be c-blocked. C-blocking redirects `v -> w` to
    /// `w_pred` itself, next to the links between `v` and `w_pred` and the
    /// links of other children of `v` blocked by `w_pred`; for `w_pred == v`
    /// it makes a self link. A-blocking copies the subtree of `w_pred` and
    /// adds no such link.
    ///
    /// Without nominals the c-blocked graph can always be unravelled into a
    /// tree (every link its own neighbour, labels and neighbour counts
    /// unchanged), where these constraints concern single links that the
    /// tableau has checked. With nominals the unravelling could break an
    /// at-most restriction at a nominal, so the redirected links must
    /// themselves be admissible or the stricter a-blocking test B4 decides.
    fn block_breaks_role_axioms(
        &mut self,
        v: NodeId,
        w: NodeId,
        w_pred: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> (bool, bool) {
        let pc = calc_alg_context.process_context();
        let onto = calc_alg_context.ontology_arenas();
        if onto.individual_count() == 0 {
            return (false, false);
        }
        let clash = |left: &[RoleId], right: &[RoleId]| {
            left.iter().any(|&r| right.iter().any(|&s| onto.role(r).has_disjoint_role(s)))
        };
        let same = pc.node(v).individual_node_id() == pc.node(w_pred).individual_node_id();
        let mut cyclic = false;
        // Every install of a link with a disjoint role flags both ends.
        if pc.node(w).has_disjoint_role_connections() {
            let v_id = pc.node(v).individual_node_id();
            for id in pc.node_role_neighbor_ids(w).into_iter().chain([v_id]) {
                let o = calc_alg_context
                    .processing_data_box()
                    .individual_process_node_vector()
                    .get_data(id);
                if o.is_none()
                    || !pc.node(o).is_nominal_individual_node()
                    || pc.node(o).has_merged_into_individual_node_id()
                {
                    continue;
                }
                let to_w = self.disjointness_roles_between(o, w, calc_alg_context);
                if !to_w.is_empty()
                    && clash(&to_w, &self.disjointness_roles_between(o, w_pred, calc_alg_context))
                {
                    return (true, true);
                }
            }
            let to_w = self.disjointness_roles_between(v, w, calc_alg_context);
            if !to_w.is_empty() {
                let from_w: Vec<RoleId> = to_w
                    .iter()
                    .map(|&r| onto.role(r).get_inverse_role())
                    .filter(|r| r.is_some())
                    .collect();
                if self.has_disjoint_link_redirected_to(w_pred, &from_w, v, w, calc_alg_context) {
                    return (true, true);
                }
                let to_pred = self.disjointness_roles_between(v, w_pred, calc_alg_context);
                cyclic = clash(&to_w, &to_pred)
                    || (same && clash(&to_w, &from_w))
                    || self.has_disjoint_link_redirected_to(v, &to_w, w_pred, w, calc_alg_context);
            }
        }
        if same && !cyclic {
            // `not exists r.Self` at `v` with an `r` link between `v` and `w`.
            let (v_id, w_id) = (pc.node(v).individual_node_id(), pc.node(w).individual_node_id());
            let mut roles: Vec<RoleId> = Vec::new();
            for (from, to_id) in [(v, w_id), (w, v_id)] {
                let mut it = pc.node_successor_role_iterator(from, to_id);
                while it.has_next() {
                    let link = it.next(true);
                    if link.is_some() {
                        roles.push(pc.edge(link).get_link_role());
                    }
                }
            }
            let label = pc.node(v).use_reapply_con_label_set;
            if label.is_some() {
                let mut it = pc.label_set(label).get_concept_label_set_iterator(false, false, false);
                while it.has_next() && !cyclic {
                    let con_des = it.next(true, pc);
                    if con_des.is_none() || !pc.con_desc(con_des).is_negated() {
                        continue;
                    }
                    let concept = onto.concept(pc.con_desc(con_des).get_concept());
                    if concept.get_operator_code() != CCSELF {
                        continue;
                    }
                    let role = concept.get_role();
                    cyclic = role.is_some()
                        && (roles.contains(&role)
                            || roles.contains(&onto.role(role).get_inverse_role()));
                }
            }
        }
        (false, cyclic)
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isLabelConceptOptimizedBlocking`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the B2 test now uses the live
    /// `CSuccessorRoleHash` iterator for the ancestor-role traversal and the live
    /// per-role `CReapplyQueueIterator` from the blocker's reapply hash. The B3/B5
    /// blocker-successor cardinality walks use the live `CRoleSuccessorLinkIterator`.
    /// B4a's successor-count subloop remains deferred. The B6 and B4
    /// `CReapplyConceptLabelSetIterator` walks are live through LS-1 / W2.7 and are
    /// reproduced against the ported label/concept arenas; B4a's successor-count
    /// subloop remains deferred with the role-successor-link iterator.
    pub fn is_label_concept_optimized_blocking(
        &mut self,
        test_indi: NodeId,
        blocking_indi: NodeId,
        block_data: IndiBlockDataId,
        test_continue_blocking: bool,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(OPTIMIZEDBLOCKINGTESTCOUNT,calcAlgContext);
        let mut w_node = test_indi;
        let w_pred_node = blocking_indi;

        let w_sub_con_set = calc_alg_context
            .process_context()
            .node(w_node)
            .use_reapply_con_label_set;
        let w_pred_super_con_set = calc_alg_context
            .process_context()
            .node(w_pred_node)
            .use_reapply_con_label_set;
        let mut first_not_entailed_con_des: ConDescId = Id::NONE;
        // B1 test
        let mut equal_set = false;
        let sub_set = self.is_label_concept_sub_set(
            w_sub_con_set,
            w_pred_super_con_set,
            Some(&mut first_not_entailed_con_des),
            Some(&mut equal_set),
            calc_alg_context,
        );
        if !sub_set {
            self.block_test_label_only_fail = true;
            return false;
        }

        let mut v_node = self.get_ancestor_individual(&mut w_node, calc_alg_context);
        // Optimized blocking checks the predecessor label and incoming edge.
        // A query root has no predecessor, so this blocking criterion cannot
        // establish a blocker for it. Continue ordinary expansion instead of
        // indexing the arena with the absent-ancestor sentinel.
        if v_node.is_none() {
            return false;
        }
        let v_con_set = calc_alg_context
            .process_context()
            .node(v_node)
            .use_reapply_con_label_set;
        // B2 test

        let anc_role_hash = calc_alg_context
            .process_context()
            .node(w_node)
            .use_succ_role_hash;
        // KM-SOUNDNESS-GATE[role-axiom-blocking]: Konclude tests no role axiom
        // here (cpp 18488). `block_breaks_role_axioms` is evaluated wherever
        // the other conditions would accept the block.
        if anc_role_hash.is_none() {
            // no inverse roles
            if self.nominals_allow_block(
                v_node,
                w_node,
                w_pred_node,
                BlockModel::Redirect,
                calc_alg_context,
            ) {
                return true;
            }
        }
        // assume blocking is possible
        let mut blocked = true;

        let mut violating_b2_restrictions: Cint64 = 0;
        let mut violating_non_det_b2_restrictions: Cint64 = 0;

        let v_node_individual_id = calc_alg_context
            .process_context()
            .node(v_node)
            .individual_node_id();
        let mut role_restrictions: Vec<(RoleId, Vec<ConDescId>)> = Vec::new();
        let mut anc_role_it1 = calc_alg_context
            .process_context()
            .node_successor_role_iterator(w_node, v_node_individual_id);
        while anc_role_it1.has_next() && blocked {
            let link = anc_role_it1.next(true);
            if link.is_none() {
                continue;
            }
            // from w to v is a edge labeled with r, w is an inv(r)-successor of v
            let role = calc_alg_context
                .process_context()
                .edge(link)
                .get_link_role();
            // B2, (ALL r. C) in w'
            let blocker_restrictions =
                self.optimized_blocking_blocker_role_restrictions(w_pred_node, role, calc_alg_context);
            for &con_des in &blocker_restrictions {
                if !blocked {
                    break;
                }
                let concept = calc_alg_context
                    .process_context()
                    .con_desc(con_des)
                    .get_concept();
                let con_neg = calc_alg_context
                    .process_context()
                    .con_desc(con_des)
                    .is_negated();
                let con_op_code = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_operator_code();
                let con_operator = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_concept_operator();
                if (!con_neg && con_operator.has_partial_operator_code_flag(CCFS_ALL_AQALL_TYPE))
                    || (con_neg && con_op_code == CCSOME)
                {
                    let op_linker = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operand_list()
                        .to_vec();
                    for op_link in op_linker {
                        if !blocked {
                            break;
                        }
                        let op_concept = op_link.target;
                        let op_con_neg = op_link.negated ^ con_neg;
                        if !self.label_set_contains_concept_resolved(
                            v_con_set,
                            op_concept,
                            op_con_neg,
                            calc_alg_context,
                        ) {
                            blocked = false;
                            let dep_track_point = calc_alg_context
                                .process_context()
                                .con_desc(con_des)
                                .get_dependency_track_point();
                            let non_det_dependency = dep_track_point.is_some()
                                && calc_alg_context
                                    .process_context()
                                    .track_point(dep_track_point)
                                    .get_branching_tag()
                                    > 0;
                            violating_b2_restrictions += 1;
                            if non_det_dependency {
                                violating_non_det_b2_restrictions += 1;
                            }
                        }
                    }
                } else if !con_neg
                    && con_operator.has_partial_operator_code_flag(CCFS_AQAND_TYPE)
                    && !self.has_optimized_blocking_b2_automate_transition_operands(
                        concept,
                        role,
                        v_con_set,
                        calc_alg_context,
                    )
                {
                    blocked = false;
                    let dep_track_point = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .get_dependency_track_point();
                    let non_det_dependency = dep_track_point.is_some()
                        && calc_alg_context
                            .process_context()
                            .track_point(dep_track_point)
                            .get_branching_tag()
                            > 0;
                    violating_b2_restrictions += 1;
                    if non_det_dependency {
                        violating_non_det_b2_restrictions += 1;
                    }
                }
            }
            if blocked {
                role_restrictions.push((role, blocker_restrictions));
            }
        }

        if super::block_test_trace_enabled() {
            eprintln!("  OPT after-B2 blocked={} viol={}", blocked, violating_b2_restrictions);
        }
        let w_pred_succ_hash = calc_alg_context
            .process_context()
            .node(w_pred_node)
            .use_reapply_role_succ_hash;
        let mut b6_collide_only = false;
        if blocked {
            // test c-blocked and a-blocked specific parts (B3, B5)
            let mut c_blocked = true;
            let _a_blocked = true;
            for (role, blocker_restrictions) in role_restrictions {
                if !blocked {
                    break;
                }
                for &con_des in &blocker_restrictions {
                    if !blocked {
                        break;
                    }
                    let concept = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .get_concept();
                    let con_neg = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .is_negated();
                    let con_op_code = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operator_code();

                    let mut check_blocker_role_cardinality = false;
                    let mut blocker_min_succ_cardinality: Cint64 = 0;
                    let op_linker = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operand_list()
                        .to_vec();

                    if (!con_neg && con_op_code == CCATMOST)
                        || (con_neg && con_op_code == CCATLEAST)
                    {
                        let mut cardinality = calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_parameter();
                        if con_neg {
                            cardinality -= 1;
                        }

                        if op_linker.is_empty() {
                            c_blocked = false;
                            if !check_blocker_role_cardinality {
                                check_blocker_role_cardinality = true;
                                blocker_min_succ_cardinality = cardinality;
                            }
                        }
                        for op_link in &op_linker {
                            let op_concept = op_link.target;
                            let op_con_neg = op_link.negated;
                            let mut contains_neg = false;
                            if !self.label_set_contains_concept_get_negated_resolved(
                                v_con_set,
                                op_concept,
                                Some(&mut contains_neg),
                                calc_alg_context,
                            ) {
                                c_blocked = false;
                                if !check_blocker_role_cardinality {
                                    check_blocker_role_cardinality = true;
                                    blocker_min_succ_cardinality = cardinality;
                                }
                            } else if contains_neg == op_con_neg {
                                c_blocked = false;
                                if !check_blocker_role_cardinality {
                                    check_blocker_role_cardinality = true;
                                    blocker_min_succ_cardinality = cardinality;
                                }
                            }
                        }
                    }

                    if check_blocker_role_cardinality {
                        let mut min_role_cardinality: Cint64 = 0;
                        if w_pred_succ_hash.is_some() {
                            let mut succ_it = {
                                let pc = calc_alg_context.process_context();
                                pc.role_succ_hash(w_pred_succ_hash)
                                    .get_role_successor_link_iterator(pc.edges(), role)
                            };
                            while succ_it.has_next() && blocked {
                                let succ_link = succ_it.next(true);
                                if succ_link.is_none() {
                                    continue;
                                }
                                let mut pred_node = w_pred_node;
                                let mut succ_indi_node = self.get_successor_individual(
                                    &mut pred_node,
                                    succ_link,
                                    calc_alg_context,
                                );
                                // KM-SOUNDNESS-GATE[self-blocker]: a self link of
                                // the blocker counts as a neighbour. The model
                                // replaces `w` by a copy of `w'`, which keeps
                                // `w'`'s self edges, so the copy's `role`
                                // neighbours are `v`, the copy itself and the
                                // copies of `w'`'s successors. Konclude counts
                                // only the successors (B3/B5, cpp 18635-18705), which lets a
                                // reflexive `role` exceed `≤n role` at the copy
                                // (docs/HYBRID-CB-HT.md section 21, `u6`,
                                // `merge1322`).
                                // Konclude removes the blocker's link to a
                                // node that merged away (`removeIndividualLink`,
                                // cpp 21258-21283); the port keeps it as a
                                // ghost (`ht_role_successor_links` filters it
                                // everywhere else). Counting the ghost here
                                // makes every blocker whose own `∃R⁻` node
                                // merged into its parent violate its `≤1 R⁻`,
                                // so no node of the `C ⊑ ∃R.C ⊓ ∃R⁻.G ⊓ ≤1 R⁻`
                                // chain is ever blocked (KPortW non-termination,
                                // docs/KONCLUDE-RUST-REFINEMENT.md section 7g).
                                let ghost = {
                                    let n = calc_alg_context.process_context().node(succ_indi_node);
                                    n.has_merged_into_individual_node_id()
                                        || n.has_purged_blocked_processing_restriction_flags()
                                };
                                let succ_qualifies = !ghost && {
                                    let pc = calc_alg_context.process_context();
                                    let succ_node = pc.node(succ_indi_node);
                                    succ_indi_node == w_pred_node
                                        || succ_node.is_nominal_individual_node()
                                        || succ_node.nominal_individual().is_some()
                                        || succ_node.individual_ancestor_depth()
                                            > pc.node(w_pred_node).individual_ancestor_depth()
                                };
                                if super::block_test_trace_enabled() {
                                    let pc = calc_alg_context.process_context();
                                    eprintln!(
                                        "  OPT B3 card={} role-succ={} qualifies={} merged={}",
                                        blocker_min_succ_cardinality,
                                        pc.node(succ_indi_node).individual_node_id(),
                                        succ_qualifies,
                                        pc.node(succ_indi_node).has_merged_into_individual_node_id()
                                    );
                                }
                                if succ_qualifies {
                                    // Konclude C++ (cpp 18655): `containsIndividualNodeConcepts(
                                    // succIndiNode, opLinker, false, ...)` — check the qualifier at
                                    // its positive polarity (`negated = false`), NOT the
                                    // polarity-blind `contains_individual_node_concepts` overload
                                    // which also returns true when `¬C` is in the successor's label.
                                    // Under the section 25 negative-control switch
                                    // `KM_HT_NO_SAT578_FIX=1`, restore the legacy polarity-blind
                                    // check so `bridge_satcache` negative control on `sat1096min`
                                    // still reaches the legacy absorption path.
                                    let qualifier_matches = if op_linker.is_empty() {
                                        true
                                    } else if super::no_sat578_fix() {
                                        self.contains_individual_node_concepts(
                                            &mut succ_indi_node,
                                            &op_linker,
                                            calc_alg_context,
                                        )
                                    } else {
                                        self.contains_individual_node_concepts_negated(
                                            &mut succ_indi_node,
                                            &op_linker,
                                            false,
                                            calc_alg_context,
                                        )
                                    };
                                    if qualifier_matches {
                                        min_role_cardinality += 1;
                                        if min_role_cardinality >= blocker_min_succ_cardinality {
                                            blocked = false;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if super::block_test_trace_enabled() {
                eprintln!("  OPT after-B3 blocked={} c_blocked={}", blocked, c_blocked);
            }
            if c_blocked {
                // test whether B6 holds
                let mut v_con_set_it = calc_alg_context
                    .process_context()
                    .label_set(v_con_set)
                    .get_concept_label_set_iterator(false, false, false);
                while c_blocked && v_con_set_it.has_next() {
                    let con_des = v_con_set_it.next(true, calc_alg_context.process_context());
                    if con_des.is_none() {
                        continue;
                    }
                    let concept = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .get_concept();
                    let con_neg = calc_alg_context
                        .process_context()
                        .con_desc(con_des)
                        .is_negated();
                    let con_op_code = calc_alg_context
                        .ontology_arenas()
                        .concept(concept)
                        .get_operator_code();
                    if (!con_neg && con_op_code == CCATLEAST)
                        || (con_neg && con_op_code == CCATMOST)
                    {
                        let cardinality = calc_alg_context
                            .ontology_arenas()
                            .concept(concept)
                            .get_parameter()
                            + if con_neg { 1 } else { 0 };
                        if cardinality > 1 {
                            let role = calc_alg_context
                                .ontology_arenas()
                                .concept(concept)
                                .get_role();
                            let w_dest_id = calc_alg_context
                                .process_context()
                                .node(w_node)
                                .individual_node_id();
                            if calc_alg_context
                                .process_context_mut()
                                .node_has_role_successor_to_individual_id_min_locate(
                                    v_node,
                                    role,
                                    w_dest_id,
                                    true,
                                    64,
                                )
                            {
                                let op_linker = calc_alg_context
                                    .ontology_arenas()
                                    .concept(concept)
                                    .get_operand_list()
                                    .to_vec();
                                if !op_linker.is_empty() {
                                    let keep = self.contains_individual_node_concepts_label_negated(
                                        w_sub_con_set,
                                        &op_linker,
                                        !con_neg,
                                        calc_alg_context,
                                    );
                                    if !keep {
                                        c_blocked = false;
                                        b6_collide_only = false;
                                    } else if con_neg && !super::ht_no_b6_collision_guard() {
                                        if self.b6_redirect_collides(
                                            v_node,
                                            w_node,
                                            w_pred_node,
                                            role,
                                            &op_linker,
                                            cardinality,
                                            calc_alg_context,
                                        ) {
                                            super::sat578_guard_fired();
                                            b6_collide_only = true;
                                        }
                                    }
                                } else {
                                    c_blocked = false;
                                    b6_collide_only = false;
                                }
                            }
                        }
                    }
                }
                if c_blocked {
                    let model = if b6_collide_only {
                        BlockModel::Unravel
                    } else {
                        BlockModel::Redirect
                    };
                    if self.nominals_allow_block(
                        v_node,
                        w_node,
                        w_pred_node,
                        model,
                        calc_alg_context,
                    ) {
                        if !b6_collide_only {
                            return true;
                        }
                    } else {
                        // Not as a shared or redirected node: the stricter
                        // a-blocking test B4 decides.
                        b6_collide_only = false;
                    }
                }
            }
        }

        if blocked {
            // test whether B4 holds
            let mut blocker_con_lab_set_it = calc_alg_context
                .process_context()
                .label_set(w_pred_super_con_set)
                .get_concept_label_set_iterator(false, false, false);
            while blocker_con_lab_set_it.has_next() && blocked {
                let con_des = blocker_con_lab_set_it.next(true, calc_alg_context.process_context());
                if con_des.is_none() {
                    continue;
                }
                let concept = calc_alg_context
                    .process_context()
                    .con_desc(con_des)
                    .get_concept();
                let con_neg = calc_alg_context
                    .process_context()
                    .con_desc(con_des)
                    .is_negated();
                let con_op_code = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_operator_code();
                let role = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_role();
                let mut cardinality = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_parameter();
                let op_linker = calc_alg_context
                    .ontology_arenas()
                    .concept(concept)
                    .get_operand_list()
                    .to_vec();
                let mut needs_restriction_test = false;
                let mut negate_ops = false;
                if (!con_neg && con_op_code == CCATLEAST) || (con_neg && con_op_code == CCATMOST) {
                    if con_neg {
                        cardinality += 1;
                    }
                    needs_restriction_test = true;
                } else if (!con_neg && (con_op_code == CCSOME || con_op_code == CCAQSOME))
                    || (con_neg && con_op_code == CCALL)
                {
                    cardinality = 1;
                    needs_restriction_test = true;
                    negate_ops = con_neg;
                }

                if needs_restriction_test {
                    // B4b + B4a: a single parent `v` connected via `role` and
                    // satisfying the qualification witnesses at most 1 of `w`'s
                    // `≥m role.C` successors (a45 MINOR-4). When `m <= 1`, `v`
                    // discharges the restriction directly; when `m > 1`, `v`
                    // seeds `min_role_cardinality = 1` (and `v` is excluded from
                    // B4a below so a nominal parent is never double-counted),
                    // preserving both soundness for `m >= 2` and termination on
                    // symmetric/inverse `≥2` cycles.
                    let parent_witnesses_one = self.has_individuals_link(
                        &mut w_node,
                        &mut v_node,
                        role,
                        false,
                        calc_alg_context,
                    ) && self.contains_individual_node_concepts_label_negated(
                        v_con_set,
                        &op_linker,
                        negate_ops,
                        calc_alg_context,
                    );
                    let restriction_holds = parent_witnesses_one && cardinality <= 1;
                    if !restriction_holds {
                        // B4a
                        // w' needs m role-successors (counting `v` once if `parent_witnesses_one`).
                        let mut min_role_cardinality: Cint64 = Cint64::from(parent_witnesses_one);
                        let mut counted_self = false;
                        let mut nominal_guard_rejected = false;
                        if w_pred_succ_hash.is_some() {
                            let mut succ_it = {
                                let pc = calc_alg_context.process_context();
                                pc.role_succ_hash(w_pred_succ_hash)
                                    .get_role_successor_link_iterator(pc.edges(), role)
                            };
                            while succ_it.has_next() && min_role_cardinality < cardinality {
                                let succ_link = succ_it.next(true);
                                if succ_link.is_none() {
                                    continue;
                                }
                                let mut pred_node = w_pred_node;
                                let mut succ_indi = self.get_successor_individual(
                                    &mut pred_node,
                                    succ_link,
                                    calc_alg_context,
                                );
                                if parent_witnesses_one && succ_indi == v_node {
                                    continue;
                                }
                                // Konclude removes the link to a node that
                                // merged away and keeps or creates one link
                                // to its merge target instead
                                // (`removeIndividualLink`, cpp 21258-21283).
                                // The port keeps the old link as a ghost.
                                // A ghost that merged into a nominal is not
                                // a tree successor that unravelling could
                                // copy, and the live link to that nominal is
                                // iterated on its own: skip the ghost.
                                // docs/HYBRID-CB-HT.md section 25.
                                let guard = !super::ht_no_b4a_nominal_guard();
                                // Every other ghost (merged into a tree node,
                                // or purged) is skipped as well: the live link
                                // to the merge target is iterated on its own,
                                // and counting the ghost would credit `w'` with
                                // a successor the unravelling cannot copy.
                                if guard {
                                    let n = calc_alg_context.process_context().node(succ_indi);
                                    if n.has_merged_into_individual_node_id()
                                        || n.has_purged_blocked_processing_restriction_flags()
                                    {
                                        let mut target = succ_indi;
                                        for _ in 0..64 {
                                            let (merged, into_id) = {
                                                let n = calc_alg_context.process_context().node(target);
                                                (n.has_merged_into_individual_node_id(), n.merged_into_individual_node_id())
                                            };
                                            if !merged {
                                                break;
                                            }
                                            let next = calc_alg_context.get_up_to_date_individual_by_id(into_id);
                                            if next.is_none() || next == target {
                                                break;
                                            }
                                            target = next;
                                        }
                                        let into_nominal = target != succ_indi
                                            && calc_alg_context.process_context().node(target).is_nominal_individual_node();
                                        if !into_nominal {
                                            continue;
                                        }
                                    }
                                }
                                if guard {
                                    let mut target = succ_indi;
                                    for _ in 0..64 {
                                        let (merged, into_id) = {
                                            let n = calc_alg_context.process_context().node(target);
                                            (
                                                n.has_merged_into_individual_node_id(),
                                                n.merged_into_individual_node_id(),
                                            )
                                        };
                                        if !merged {
                                            break;
                                        }
                                        let next = calc_alg_context.get_up_to_date_individual_by_id(into_id);
                                        if next.is_none() || next == target {
                                            break;
                                        }
                                        target = next;
                                    }
                                    if target != succ_indi
                                        && calc_alg_context
                                            .process_context()
                                            .node(target)
                                            .is_nominal_individual_node()
                                    {
                                        super::sat578_guard_fired();
                                        nominal_guard_rejected = true;
                                        continue;
                                    }
                                }
                                let (mut is_nominal_succ, deeper_than_pred) = {
                                    let pc = calc_alg_context.process_context();
                                    let succ_node = pc.node(succ_indi);
                                    let pred = pc.node(w_pred_node);
                                    (
                                        succ_node.is_nominal_individual_node()
                                            || succ_node.nominal_individual().is_some(),
                                        succ_node.individual_ancestor_depth()
                                            > pred.individual_ancestor_depth(),
                                    )
                                };
                                // A value-singleton carrier (from `DataHasValue` /
                                // `DataOneOf`) represents a single global data
                                // value just like a nominal: `ht_apply_singleton_merges`
                                // merges every subsequent carrier into the earliest
                                // one (whose depth may be <= pred.depth). Treat it
                                // identically to `is_nominal_succ` so that B4 counts
                                // the merged link instead of preventing A-blocking
                                // for good.
                                if !is_nominal_succ
                                    && !deeper_than_pred
                                    && !self.singleton_concepts.is_empty()
                                {
                                    let succ_set = {
                                        let n = calc_alg_context.process_context().node(succ_indi);
                                        if n.use_reapply_con_label_set.is_some() {
                                            n.use_reapply_con_label_set
                                        } else {
                                            n.reapply_con_label_set
                                        }
                                    };
                                    if succ_set.is_some() {
                                        for i in 0..self.singleton_concepts.len() {
                                            let sc = self.singleton_concepts[i];
                                            let mut neg = false;
                                            if self.contains_individual_node_concept_label(
                                                succ_set,
                                                sc,
                                                Some(&mut neg),
                                                calc_alg_context,
                                            ) && !neg
                                            {
                                                is_nominal_succ = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                // Every nominal neighbour of w' counts, as
                                // in Konclude (cpp 18788): the copy of w'
                                // keeps the link. Whether the nominal has
                                // room for one more neighbour is tested once
                                // for the whole block (`nominals_allow_block`).
                                let is_self_loop = succ_indi == w_pred_node;
                                let succ_qualifies = {
                                    // A-blocking unravels `w` as a fresh copy of `w_pred_node`
                                    // that keeps `w_pred_node`'s self-loops (the same self-loop
                                    // unravelling B3 counts at line 682). Count a live self-loop
                                    // `role(w', w')` at most once so `∃r.C` / `≥m r.C` satisfied
                                    // via a reflexive/HasSelf edge does not block A-blocking.
                                    is_nominal_succ
                                        || deeper_than_pred
                                        || (is_self_loop && !counted_self)
                                };
                                if succ_qualifies
                                    && (op_linker.is_empty()
                                        || self.contains_individual_node_concepts_negated(
                                            &mut succ_indi,
                                            &op_linker,
                                            negate_ops,
                                            calc_alg_context,
                                        ))
                                {
                                    if is_self_loop {
                                        counted_self = true;
                                    }
                                    min_role_cardinality += 1;
                                }
                            }
                        }
                        if super::block_test_trace_enabled() {
                            eprintln!(
                                "  OPT B4 concept-tag={} neg={} card={} found={} b6co={} ngr={}",
                                calc_alg_context.ontology_arenas().concept(concept).get_concept_tag(),
                                con_neg,
                                cardinality,
                                min_role_cardinality,
                                b6_collide_only,
                                nominal_guard_rejected
                            );
                        }
                        if min_role_cardinality < cardinality
                            && (!b6_collide_only || nominal_guard_rejected)
                        {
                            blocked = false;
                        }
                    }
                }
            }
        }

        // `b6_collide_only`: the nominals were tested for the unravelled
        // c-block above.
        if blocked
            && !b6_collide_only
            && !self.nominals_allow_block(
                v_node,
                w_node,
                w_pred_node,
                BlockModel::Copy,
                calc_alg_context,
            )
        {
            return false;
        }

        if !blocked
            && self.conf_signature_mirroring_blocking
            && self.opt_signature_mirroring_blocking_in_blocking
        {
            let w_pred_super_count = calc_alg_context
                .process_context()
                .label_set(w_pred_super_con_set)
                .get_concept_count();
            let w_sub_count = calc_alg_context
                .process_context()
                .label_set(w_sub_con_set)
                .get_concept_count();
            let diff_concept_count = w_pred_super_count - w_sub_count;

            let new_score = violating_non_det_b2_restrictions as f64 * 1.2
                + violating_b2_restrictions as f64
                + diff_concept_count as f64 * 0.1;
            if block_alt_data.is_none() {
                let mut sig_block_cand_data =
                    BlockingAlternativeSignatureBlockingCandidateData::new();
                sig_block_cand_data.init_signature_blocking_candidate_data(
                    w_pred_node,
                    violating_b2_restrictions,
                    violating_non_det_b2_restrictions,
                    diff_concept_count,
                );
                *block_alt_data = calc_alg_context
                    .process_context_mut()
                    .alloc_blocking_alt_data(sig_block_cand_data);
            } else {
                let old_score = {
                    let sig_block_cand_data = calc_alg_context
                        .process_context()
                        .blocking_alt_data(*block_alt_data);
                    sig_block_cand_data.get_violated_non_deterministic_restriction_count() as f64
                        * 1.2
                        + sig_block_cand_data.get_violated_restriction_count() as f64
                        + sig_block_cand_data.get_concept_difference_count() as f64 * 0.1
                };
                if new_score > old_score {
                    calc_alg_context
                        .process_context_mut()
                        .blocking_alt_data_mut(*block_alt_data)
                        .init_signature_blocking_candidate_data(
                            w_pred_node,
                            violating_b2_restrictions,
                            violating_non_det_b2_restrictions,
                            diff_concept_count,
                        );
                }
            }
        }

        blocked
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isLabelConceptSubSetBlocking`.
    pub fn is_label_concept_sub_set_blocking(
        &mut self,
        test_indi: NodeId,
        blocking_indi: NodeId,
        block_data: IndiBlockDataId,
        _test_continue_blocking: bool,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(SUBSETBLOCKINGTESTCOUNT,calcAlgContext);
        // Always verify subset containment even on continue-blocking retests:
        // `test_indi` may have gained concepts since the cached block was
        // recorded (e.g. via `PRF_BLOCKINGRETESTDUEDIRECTMODIFIED` or universal
        // propagation), in which case skipping the check would be unsound.
        let sub_con_set = calc_alg_context
            .process_context()
            .node(test_indi)
            .use_reapply_con_label_set;
        let super_con_set = calc_alg_context
            .process_context()
            .node(blocking_indi)
            .use_reapply_con_label_set;
        let mut first_not_entailed_con_des: ConDescId = Id::NONE;
        let sub_set = self.is_label_concept_sub_set(
            sub_con_set,
            super_con_set,
            Some(&mut first_not_entailed_con_des),
            None,
            calc_alg_context,
        );
        sub_set
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isLabelConceptEqualBlocking`.
    pub fn is_label_concept_equal_blocking(
        &mut self,
        test_indi: NodeId,
        blocking_indi: NodeId,
        block_data: IndiBlockDataId,
        test_continue_blocking: bool,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(EQUALSETBLOCKINGTESTCOUNT,calcAlgContext);
        let con_set1 = calc_alg_context
            .process_context()
            .node(test_indi)
            .use_reapply_con_label_set;
        let con_set2 = calc_alg_context
            .process_context()
            .node(blocking_indi)
            .use_reapply_con_label_set;
        self.is_label_concept_equal_set(con_set1, con_set2, calc_alg_context)
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isLabelConceptEqualPairwiseBlocking`.
    pub fn is_label_concept_equal_pairwise_blocking(
        &mut self,
        mut test_indi: NodeId,
        mut blocking_indi: NodeId,
        block_data: IndiBlockDataId,
        test_continue_blocking: bool,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(PAIRWISEEQUALSETBLOCKINGTESTCOUNT,calcAlgContext);
        let anc_test_indi = self.get_ancestor_individual(&mut test_indi, calc_alg_context);
        if anc_test_indi.is_none() {
            return false;
        }
        let anc_blocking_indi = self.get_ancestor_individual(&mut blocking_indi, calc_alg_context);
        if anc_blocking_indi.is_none() {
            return false;
        }
        let test_indi_anc_link = calc_alg_context
            .process_context()
            .node(test_indi)
            .get_ancestor_link();
        // KONCLUDE-PORT-NOTE[unclear]: the C++ reads `testIndi->getAncestorLink()` for BOTH
        // links (an apparent upstream copy/paste — `blockingIndiAncLink` is taken from
        // `testIndi`, not `blockingIndi`); reproduced verbatim for faithfulness.
        let blocking_indi_anc_link = calc_alg_context
            .process_context()
            .node(test_indi)
            .get_ancestor_link();
        if calc_alg_context
            .process_context()
            .edge(test_indi_anc_link)
            .get_link_role()
            != calc_alg_context
                .process_context()
                .edge(blocking_indi_anc_link)
                .get_link_role()
        {
            return false;
        }
        let con_set1 = calc_alg_context
            .process_context()
            .node(test_indi)
            .use_reapply_con_label_set;
        let con_set1_pair = calc_alg_context
            .process_context()
            .node(blocking_indi)
            .use_reapply_con_label_set;
        let con_set2 = calc_alg_context
            .process_context()
            .node(anc_test_indi)
            .use_reapply_con_label_set;
        let con_set2_pair = calc_alg_context
            .process_context()
            .node(anc_blocking_indi)
            .use_reapply_con_label_set;
        self.is_pairwise_label_concept_equal_set(
            con_set1,
            con_set1_pair,
            con_set2,
            con_set2_pair,
            calc_alg_context,
        )
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::isIndividualNodeBlocking`.
    pub fn is_individual_node_blocking(
        &mut self,
        mut test_indi: NodeId,
        mut blocking_indi: NodeId,
        block_data: IndiBlockDataId,
        test_continue_blocking: bool,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(INDINODEBLOCKINGTESTCOUNT,calcAlgContext);
        // TODO (Konclude): check config, first test concept set sizes
        self.block_test_label_only_fail = false;
        if test_indi.is_none() || blocking_indi.is_none() {
            return false;
        }

        let test_con_set = calc_alg_context
            .process_context()
            .node(test_indi)
            .use_reapply_con_label_set;
        let blocking_con_set = calc_alg_context
            .process_context()
            .node(blocking_indi)
            .use_reapply_con_label_set;
        let test_con_set_count = calc_alg_context
            .process_context()
            .label_set(test_con_set)
            .get_concept_count();
        let blocking_con_set_count = calc_alg_context
            .process_context()
            .label_set(blocking_con_set)
            .get_concept_count();
        if test_con_set_count > blocking_con_set_count {
            if super::block_test_trace_enabled() {
                let pc = calc_alg_context.process_context();
                eprintln!(
                    "BLOCK-TEST2 size test={} ({}) blocker={} ({})",
                    pc.node(test_indi).individual_node_id(),
                    test_con_set_count,
                    pc.node(blocking_indi).individual_node_id(),
                    blocking_con_set_count
                );
            }
            self.block_test_label_only_fail = true;
            return false;
        }

        if !test_continue_blocking {
            let init_con_des = calc_alg_context
                .process_context()
                .node(test_indi)
                .individual_initialization_concept();
            if !init_con_des.is_none() {
                let blocking_label_set = calc_alg_context
                    .process_context()
                    .node(blocking_indi)
                    .use_reapply_con_label_set;
                let init_concept = calc_alg_context
                    .process_context()
                    .con_desc(init_con_des)
                    .get_concept();
                let init_negated = calc_alg_context
                    .process_context()
                    .con_desc(init_con_des)
                    .is_negated();
                let init_tag = calc_alg_context
                    .ontology_arenas()
                    .concept(init_concept)
                    .get_concept_tag();
                let mut blocking_init_con_des: ConDescId = Id::NONE;
                let mut blocking_init_dep: TrackPointId = Id::NONE;
                let blocking_contains_init = calc_alg_context
                    .process_context()
                    .label_set(blocking_label_set)
                    .get_concept_descriptor_by_tag(
                        init_tag,
                        &mut blocking_init_con_des,
                        &mut blocking_init_dep,
                    )
                    && calc_alg_context
                        .process_context()
                        .con_desc(blocking_init_con_des)
                        .is_negated()
                        == init_negated;
                if !blocking_contains_init {
                    self.block_test_label_only_fail = true;
                    return false;
                }
            }
        }

        let mut test_processing_blocking = false;
        if self.opt_det_exp_preporcessing {
            test_processing_blocking = true;
        }

        let mut blocking_concepts = false;

        if test_processing_blocking || self.conf_sub_set_blocking {
            if self.is_label_concept_sub_set_blocking(
                test_indi,
                blocking_indi,
                block_data,
                test_continue_blocking,
                block_alt_data,
                calc_alg_context,
            ) {
                blocking_concepts = true;
            }
        } else if self.conf_optimized_sub_set_blocking {
            if self.is_label_concept_optimized_blocking(
                test_indi,
                blocking_indi,
                block_data,
                test_continue_blocking,
                block_alt_data,
                calc_alg_context,
            ) {
                blocking_concepts = true;
            }
        } else if self.conf_equal_set_blocking {
            if self.is_label_concept_equal_blocking(
                test_indi,
                blocking_indi,
                block_data,
                test_continue_blocking,
                block_alt_data,
                calc_alg_context,
            ) {
                blocking_concepts = true;
            }
        } else if self.conf_pairwise_equal_set_blocking {
            if self.is_label_concept_equal_pairwise_blocking(
                test_indi,
                blocking_indi,
                block_data,
                test_continue_blocking,
                block_alt_data,
                calc_alg_context,
            ) {
                blocking_concepts = true;
            }
        }

        let mut blocking_prop_bindings = false;
        if blocking_concepts {
            if self.opt_analogous_propagation_path_blocking {
                blocking_prop_bindings = self
                    .is_anonymous_variable_propagation_binding_analogous_path(
                        &mut test_indi,
                        &mut blocking_indi,
                        block_data,
                        test_continue_blocking,
                        INVALID,
                        calc_alg_context,
                    );
            } else {
                let mut propagation_block_alt_data = INVALID;
                blocking_prop_bindings = self.is_nominal_variable_propagation_binding_sub_set(
                    test_indi,
                    blocking_indi,
                    block_data,
                    test_continue_blocking,
                    &mut propagation_block_alt_data,
                    calc_alg_context,
                );
            }
        }

        if super::block_test_trace_enabled() {
            let lbl = |n: NodeId, c: &CalculationAlgorithmContextBase| -> String {
                let pc = c.process_context();
                let onto = c.ontology_arenas();
                let ls = pc.node(n).use_reapply_con_label_set;
                let mut v: Vec<String> = Vec::new();
                if ls.is_some() {
                    let mut it = pc.label_set(ls).get_concept_label_set_iterator(true, false, false);
                    while it.has_next() {
                        let cd: ConDescId = it.next(true, pc);
                        if cd.is_none() {
                            break;
                        }
                        let des = pc.con_desc(cd);
                        v.push(format!("{}{}", if des.is_negated() { "-" } else { "" }, onto.concept(des.get_concept()).get_concept_tag()));
                    }
                }
                v.sort();
                format!("{} [{}]", pc.node(n).individual_node_id(), v.join(","))
            };
            eprintln!(
                "BLOCK-TEST2 continue={} concepts={} props={} test={} blocker={}",
                test_continue_blocking,
                blocking_concepts,
                blocking_prop_bindings,
                lbl(test_indi, calc_alg_context),
                lbl(blocking_indi, calc_alg_context)
            );
        }
        if super::blocking_scan_trace_enabled() && blocking_concepts && blocking_prop_bindings {
            let pc = calc_alg_context.process_context();
            eprintln!(
                "BLOCK-TEST test={} blocker={} continue={} subset={} optimized={} equal={} pairwise={}",
                pc.node(test_indi).individual_node_id(),
                pc.node(blocking_indi).individual_node_id(),
                test_continue_blocking,
                test_processing_blocking || self.conf_sub_set_blocking,
                self.conf_optimized_sub_set_blocking,
                self.conf_equal_set_blocking,
                self.conf_pairwise_equal_set_blocking
            );
        }
        blocking_concepts && blocking_prop_bindings
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::detectIndividualNodeBlockedStatus`.
    pub fn detect_individual_node_blocked_status(
        &mut self,
        test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // W6-DEFER[api]: STATINC(DETECTINDINODEBLOCKINGSTATUSCOUNT,calcAlgContext);
        let mut previous_processing_blocked = false;
        let previous_blocked = calc_alg_context
            .process_context()
            .node(test_indi)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_DIRECTBLOCKED
                    | IndividualProcessNode::PRF_INDIRECTBLOCKED
                    | IndividualProcessNode::PRF_PROCESSINGBLOCKED,
            );
        let blocking_ineligible = {
            let n = calc_alg_context.process_context().node(test_indi);
            !n.is_blockable_individual()
                || n.has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING
                        | IndividualProcessNode::PRF_CONCRETEDATAINDINODE
                        | IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                )
        };
        if blocking_ineligible {
            if previous_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(test_indi)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_BLOCKINGRELATEDFLAGCOMPINATION,
                    );
                calc_alg_context
                    .process_context_mut()
                    .node_mut(test_indi)
                    .set_blocker_individual_node(Id::NONE);
                self.reactivate_indirect_blocked_successors(test_indi, false, calc_alg_context);
            }
            return false;
        }
        let has_proc_blocked = calc_alg_context
            .process_context()
            .node(test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_PROCESSINGBLOCKED);
        let has_proc_completed = calc_alg_context
            .process_context()
            .node(test_indi)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_BLOCKINGRETESTDUEPROCESSINGCOMPLETED,
            );
        if has_proc_blocked && (!self.opt_det_exp_preporcessing || has_proc_completed) {
            calc_alg_context
                .process_context_mut()
                .node_mut(test_indi)
                .clear_processing_restriction_flags(IndividualProcessNode::PRF_PROCESSINGBLOCKED);
            previous_processing_blocked = true;
        } else if self.opt_det_exp_preporcessing && has_proc_blocked {
            return true;
        } else {
            if super::block_retest_always_enabled() {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(test_indi)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED
                            | IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
                    );
            }
            if !calc_alg_context
                .process_context()
                .node(test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEANCESTORMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEDIRECTMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEPROCESSINGCOMPLETED,
                )
            {
                return previous_blocked;
            }
        }

        let previous_indirect_blocked = calc_alg_context
            .process_context()
            .node(test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_INDIRECTBLOCKED);
        if previous_indirect_blocked {
            if !calc_alg_context
                .process_context()
                .node(test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS,
                )
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(test_indi)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_BLOCKINGRETESTDUEANCESTORMODIFIED
                            | IndividualProcessNode::PRF_BLOCKINGRETESTDUEDIRECTMODIFIED
                            | IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED,
                    );
                return true;
            }
        }

        let _previous_direct_blocked = calc_alg_context
            .process_context()
            .node(test_indi)
            .has_partial_processing_restriction_flags(IndividualProcessNode::PRF_DIRECTBLOCKED);

        let mut anc_test_indi = test_indi;
        let mut blocking_indi: NodeId = Id::NONE;

        let mut block_alt_data: BlockingAlternativeDataHandle = Id::NONE;

        let mut blocked = false;

        let mut blocking_testing = true;
        if !previous_blocked
            && !self.comp_graph_cache_handler.is_none()
            && self.conf_ignore_blocking_completion_graph_cached_non_blocking_nodes
        {
            // W6-DEFER[api]: if mCompGraphCacheHandler->isIndividualNodeCompletionGraphConsistencePresentNonBlocked(testIndi,...): blockingTesting=false;
            let cached_non_blocked = false;
            if cached_non_blocked {
                blocking_testing = false;
            }
        }

        // test each modified ancestor
        while blocking_testing
            && !blocked
            && !anc_test_indi.is_none()
            && calc_alg_context
                .process_context()
                .node(anc_test_indi)
                .is_blockable_individual()
            && !calc_alg_context
                .process_context()
                .node(anc_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_CONCRETEDATAINDINODE
                        | IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                )
            && calc_alg_context
                .process_context()
                .node(anc_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRETESTDUEANCESTORMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEDIRECTMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEBLOCKERMODIFIED
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEINDIRECTBLOCKERLOSS
                        | IndividualProcessNode::PRF_BLOCKINGRETESTDUEPROCESSINGCOMPLETED,
                )
            && !calc_alg_context
                .process_context()
                .node(anc_test_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                )
        {
            // W6-DEFER[api]: STATINC(DETECTANCINDINODEBLOCKINGSTATUSCOUNT,calcAlgContext);
            let mut loc_anc_test_indi =
                self.get_localized_individual(anc_test_indi, false, calc_alg_context);

            // search blocker node
            block_alt_data = Id::NONE;
            blocking_indi = Id::NONE;

            // Konclude's blocking walk can call the cache detector
            // unconditionally because its detector first reconfirms an unchanged
            // label. KM's reconfirmation is intentionally behind the explicit
            // retest/invalidation flags in u21; calling it without either flag
            // falls through to the cache-loss arm and replays every parked
            // generating concept. Only consume a cache retest when one was
            // actually requested.
            if self.conf_saturation_caching_testing_during_blocking_tests
                && calc_alg_context
                    .process_context()
                    .node(loc_anc_test_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDRETESTDUETOMODIFICATION
                            | IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHEDINVALIDATED,
                    )
            {
                self.detect_individual_node_saturation_cached(loc_anc_test_indi, calc_alg_context);
            }

            let mut skip_blocker_search = false;
            debug_assert!(
                !calc_alg_context
                    .process_context()
                    .node(loc_anc_test_indi)
                    .sat_succ_creation_block_disallowed
                    || !calc_alg_context
                        .process_context()
                        .node(loc_anc_test_indi)
                        .has_partial_processing_restriction_flags(
                            IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED,
                        ),
                "sat_succ_creation_block_disallowed set alongside PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED"
            );
            if self.conf_sat_exp_cached_succ_absorp
                && calc_alg_context
                    .process_context()
                    .node(loc_anc_test_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATURATIONBLOCKINGCACHED,
                    )
                && calc_alg_context
                    .process_context()
                    .node(loc_anc_test_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED,
                    )
            {
                skip_blocker_search = true;
            }

            if super::block_test_trace_enabled() {
                let pc = calc_alg_context.process_context();
                eprintln!(
                    "BLOCK-SEARCH node={} skip={}",
                    pc.node(loc_anc_test_indi).individual_node_id(),
                    skip_blocker_search
                );
            }
            if !skip_blocker_search {
                blocking_indi = self.get_blocking_individual_node(
                    loc_anc_test_indi,
                    &mut block_alt_data,
                    calc_alg_context,
                );
            }

            calc_alg_context
                .process_context_mut()
                .node_mut(loc_anc_test_indi)
                .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_BLOCKINGRELATEDFLAGCOMPINATION,
                );

            if blocking_indi.is_none() {
                // W6-DEFER[api]: STATINC(FAILEDBLOCKINGSTATUSDETECTIONCOUNT,calcAlgContext);
                if block_alt_data.is_some() {
                    blocked = self.test_alternative_blocked(
                        loc_anc_test_indi,
                        block_alt_data,
                        calc_alg_context,
                    );
                }
                if !blocked {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc_anc_test_indi)
                        .set_blocker_individual_node(Id::NONE);
                    anc_test_indi =
                        self.get_ancestor_individual(&mut loc_anc_test_indi, calc_alg_context);

                    if !previous_blocked
                        && !self.comp_graph_cache_handler.is_none()
                        && self.conf_ignore_blocking_completion_graph_cached_non_blocking_nodes
                    {
                        // W6-DEFER[api]: if mCompGraphCacheHandler->isIndividualNodeCompletionGraphConsistencePresentNonBlocked(locAncTestIndi,...): blockingTesting=false;
                        let cached_non_blocked = false;
                        if cached_non_blocked {
                            blocking_testing = false;
                        }
                    }
                }
            } else {
                // W6-DEFER[api]: STATINC(SUCCESSBLOCKINGSTATUSDETECTIONCOUNT,calcAlgContext);

                if calc_alg_context
                    .process_context()
                    .node(blocking_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_SUCCESSORNOMINALCONNECTION,
                    )
                {
                    self.propagate_individual_node_nominal_connection_status_to_ancestors(
                        loc_anc_test_indi,
                        blocking_indi,
                        calc_alg_context,
                    );
                }

                let mut test_processing_blocking = false;
                if self.opt_det_exp_preporcessing {
                    test_processing_blocking = true;
                }

                calc_alg_context
                    .process_context_mut()
                    .node_mut(loc_anc_test_indi)
                    .set_blocker_individual_node(blocking_indi);
                // locAncTestIndi->mDebugBlockerLastConceptDes = blockingIndi->getReapplyConceptLabelSet(false)->getAddingSortedConceptDescriptionLinker();
                let blocker_label_set = calc_alg_context
                    .process_context()
                    .node(blocking_indi)
                    .use_reapply_con_label_set;
                let adding_sorted = calc_alg_context
                    .process_context()
                    .label_set(blocker_label_set)
                    .get_adding_sorted_concept_description_linker();
                calc_alg_context
                    .process_context_mut()
                    .node_mut(loc_anc_test_indi)
                    .debug_blocker_last_concept_des = adding_sorted;

                if !test_processing_blocking {
                    let loc_blocking_node =
                        self.get_localized_individual(blocking_indi, false, calc_alg_context);
                    // CXLinker<CIndividualProcessNode*> blockedIndiNodeLinker initLinker(locAncTestIndi);
                    // locBlockingNode->addBlockedIndividualsLinker(blockedIndiNodeLinker);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc_blocking_node)
                        .add_blocked_individuals_linker(vec![loc_anc_test_indi]);
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc_anc_test_indi)
                        .add_processing_restriction_flags(IndividualProcessNode::PRF_DIRECTBLOCKED);
                } else {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc_anc_test_indi)
                        .add_processing_restriction_flags(
                            IndividualProcessNode::PRF_PROCESSINGBLOCKED,
                        );
                    self.add_individual_to_blocking_update_review_processing_queue(
                        blocking_indi,
                        calc_alg_context,
                    );
                }
                self.propagate_indirect_successor_blocking(loc_anc_test_indi, calc_alg_context);
                self.eliminiate_blocked_individuals(loc_anc_test_indi, calc_alg_context);
                blocked = true;
            }
        }

        if blocking_indi.is_none() && previous_blocked {
            self.reactivate_indirect_blocked_successors(test_indi, false, calc_alg_context);
        }
        let _ = previous_processing_blocked;
        blocked
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getBlockingIndividualNode`.
    pub fn get_blocking_individual_node(
        &mut self,
        blocking_test_indi: NodeId,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        let mut blocking_indi: NodeId = Id::NONE;
        if blocking_indi.is_none() && self.conf_anywhere_blocking_linked_candidate_hash_search {
            blocking_indi = self.get_anywhere_blocking_individual_node_linked_canidate_hashed(
                blocking_test_indi,
                *block_alt_data,
                calc_alg_context,
            );
        }
        if blocking_indi.is_none() && self.conf_anywhere_blocking_candidate_hash_search {
            blocking_indi = self.get_anywhere_blocking_individual_node_canidate_hashed(
                blocking_test_indi,
                *block_alt_data,
                calc_alg_context,
            );
        }
        if blocking_indi.is_none() && self.conf_anywhere_blocking_search {
            blocking_indi = self.get_anywhere_blocking_individual_node(
                blocking_test_indi,
                block_alt_data,
                calc_alg_context,
            );
        }
        if blocking_indi.is_none() && self.conf_ancestor_blocking_search {
            blocking_indi = self.get_ancestor_blocking_individual_node(
                blocking_test_indi,
                block_alt_data,
                calc_alg_context,
            );
        }
        blocking_indi
    }

    /// Return `true` if `candidate` is `test_indi` itself or a tree descendant
    /// of `test_indi`. Neither may ever block `test_indi` (doing so would
    /// introduce a blocking cycle or self-block).
    pub(super) fn is_same_or_descendant_of(
        &mut self,
        candidate: NodeId,
        test_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let (cand_id, cand_depth, test_id, test_depth) = {
            let pc = calc_alg_context.process_context();
            let c = pc.node(candidate);
            let t = pc.node(test_indi);
            (
                c.individual_node_id(),
                c.individual_ancestor_depth(),
                t.individual_node_id(),
                t.individual_ancestor_depth(),
            )
        };
        if cand_id == test_id {
            return true;
        }
        if cand_depth < test_depth {
            return false;
        }
        let mut anc = candidate;
        while !anc.is_none()
            && calc_alg_context
                .process_context()
                .node(anc)
                .individual_ancestor_depth()
                >= test_depth
        {
            if calc_alg_context
                .process_context()
                .node(anc)
                .individual_node_id()
                == test_id
            {
                return true;
            }
            anc = self.get_ancestor_individual(&mut anc, calc_alg_context);
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::continueIndividualNodeBlock`.
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: the C++ `CIndividualProcessNode*& blockerIndiNode`
    /// out-reference becomes a `&mut NodeId` out-parameter.
    pub fn continue_individual_node_block(
        &mut self,
        indi: NodeId,
        block_data: IndiBlockDataId,
        blocker_indi_node: &mut NodeId,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let mut blocking_indi_node: NodeId = Id::NONE;
        self.block_continue_predicate_ran = false;
        if !block_data.is_none() {
            // blockingIndiNode = blockData->getBlockingIndividualNode();
            blocking_indi_node = calc_alg_context
                .process_context()
                .blocking_test_data(block_data)
                .get_blocking_individual_node();
            if !blocking_indi_node.is_none() {
                // W6-DEFER[api]: STATINC(CONTINUEBLOCKINGTESTCOUNT,calcAlgContext);
                blocking_indi_node =
                    self.get_up_to_date_individual(blocking_indi_node, calc_alg_context);
                if blocking_indi_node.is_none() {
                    calc_alg_context.raise_stop(false);
                    return false;
                }
                if calc_alg_context
                    .process_context()
                    .node(blocking_indi_node)
                    .is_blockable_individual()
                    && self.is_individual_node_valid_blocker(blocking_indi_node, calc_alg_context)
                    && !self.is_same_or_descendant_of(blocking_indi_node, indi, calc_alg_context)
                {
                    self.block_continue_predicate_ran = true;
                    if self.is_individual_node_blocking(
                        indi,
                        blocking_indi_node,
                        block_data,
                        true,
                        block_alt_data,
                        calc_alg_context,
                    ) {
                        *blocker_indi_node = blocking_indi_node;
                        return true;
                    }
                } else if calc_alg_context
                    .process_context()
                    .node(blocking_indi_node)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_DIRECTBLOCKED,
                    )
                {
                    let candidate_block_data = calc_alg_context
                        .process_context()
                        .node(blocking_indi_node)
                        .individual_block_data(false);
                    if !candidate_block_data.is_none() {
                        // candidateBlockingIndiNode = candidateBlockData->getBlockingIndividualNode();
                        let raw_candidate: NodeId = calc_alg_context
                            .process_context()
                            .blocking_test_data(candidate_block_data)
                            .get_blocking_individual_node();
                        if !raw_candidate.is_none() {
                            let candidate_blocking_indi_node =
                                self.get_up_to_date_individual(raw_candidate, calc_alg_context);
                            if candidate_blocking_indi_node.is_none() {
                                calc_alg_context.raise_stop(false);
                                return false;
                            }
                            if calc_alg_context
                                .process_context()
                                .node(candidate_blocking_indi_node)
                                .is_blockable_individual()
                                && self.is_individual_node_valid_blocker(
                                    candidate_blocking_indi_node,
                                    calc_alg_context,
                                )
                                && !self.is_same_or_descendant_of(
                                    candidate_blocking_indi_node,
                                    indi,
                                    calc_alg_context,
                                )
                            {
                                if self.is_individual_node_blocking(
                                    indi,
                                    candidate_blocking_indi_node,
                                    block_data,
                                    false,
                                    block_alt_data,
                                    calc_alg_context,
                                ) {
                                    *blocker_indi_node = candidate_blocking_indi_node;
                                    // blockData->setBlockingIndividualNode(candidateBlockingIndiNode);
                                    calc_alg_context
                                        .process_context_mut()
                                        .blocking_test_data_mut(block_data)
                                        .set_blocking_individual_node(candidate_blocking_indi_node);
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::signatureCachedIndividualNodeBlock`.
    pub fn signature_cached_individual_node_block(
        &mut self,
        indi: NodeId,
        block_data: IndiBlockDataId,
        blocker_indi_node: &mut NodeId,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context
            .process_context()
            .node(indi)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SIGNATUREBLOCKINGCACHED,
            )
        {
            let sig_block_exp_data = calc_alg_context
                .process_context()
                .node(indi)
                .signature_blocking_individual_node_concept_expansion_data(false);
            if !sig_block_exp_data.is_none() {
                // blockingIndiNode = sigBlockExpData->getBlockerIndividualNode();
                let mut blocking_indi_node: NodeId = calc_alg_context
                    .process_context()
                    .sig_block_con_exp_data(sig_block_exp_data)
                    .get_blocker_individual_node();
                if !blocking_indi_node.is_none() {
                    blocking_indi_node =
                        self.get_up_to_date_individual(blocking_indi_node, calc_alg_context);
                    if blocking_indi_node.is_none() {
                        calc_alg_context.raise_stop(false);
                        return false;
                    }
                    if calc_alg_context
                        .process_context()
                        .node(blocking_indi_node)
                        .is_blockable_individual()
                        && self
                            .is_individual_node_valid_blocker(blocking_indi_node, calc_alg_context)
                        && !self.is_same_or_descendant_of(
                            blocking_indi_node,
                            indi,
                            calc_alg_context,
                        )
                    {
                        if self.is_individual_node_blocking(
                            indi,
                            blocking_indi_node,
                            block_data,
                            false,
                            block_alt_data,
                            calc_alg_context,
                        ) {
                            *blocker_indi_node = blocking_indi_node;
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::clearBlockingCache`.
    pub fn clear_blocking_cache(
        &mut self,
        _calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        self.cached_indi_associated_concept_set_hash.clear();
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAncestorBlockingIndividualNode`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: the `CIndividualNodeBlockingTestData` block-data
    /// allocation/init, its node-switch / concept-label-set-modification tags and
    /// the `CNodeSwitchHistory` min-tag lookup are stubs; deferred to their neutral
    /// values (tags `0`, min bounds `0`) so the ancestor-chain blocker search runs
    /// over the full chain. The sibling-driven search loop is reproduced verbatim.
    pub fn get_ancestor_blocking_individual_node(
        &mut self,
        mut blocking_test_indi: NodeId,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        self.clear_blocking_cache(calc_alg_context);
        // W6-DEFER[memory-pool]: taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
        let mut blocker_node: NodeId = Id::NONE;
        let node_switch_history = calc_alg_context
            .processing_data_box_mut()
            .node_switch_history(false);
        let block_data = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(false);
        let mut loc_block_data = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(true);
        if loc_block_data.is_none() {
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
        let prev_node_switch_tag = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_node_switch_tag();
        let prev_node_concept_label_mod_tag = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_concept_label_set_modification_tag();
        let mut min_test_indi_node_id: Cint64 = 0;
        let mut min_test_anc_indi_depth: Cint64 = 0;
        let (current_node_switch_tag, current_label_mod_tag) = {
            let tagger = calc_alg_context.process_context().used_process_tagger();
            (
                tagger.get_current_node_switch_tag(),
                tagger.get_current_concept_label_set_modification_tag(),
            )
        };
        {
            let loc_block_data_ref = calc_alg_context
                .process_context_mut()
                .blocking_test_data_mut(loc_block_data);
            loc_block_data_ref.update_node_switch_tag(current_node_switch_tag);
            loc_block_data_ref.update_concept_label_set_modification_tag(current_label_mod_tag);
        }

        let mut continue_blocking_indi_node: NodeId = Id::NONE;
        if self.continue_individual_node_block(
            blocking_test_indi,
            loc_block_data,
            &mut continue_blocking_indi_node,
            block_alt_data,
            calc_alg_context,
        ) {
            blocker_node = continue_blocking_indi_node;
        } else {
            // locBlockData->clearBlockingIndividualNode();
            calc_alg_context
                .process_context_mut()
                .blocking_test_data_mut(loc_block_data)
                .clear_blocking_individual_node();
            if self.signature_cached_individual_node_block(
                blocking_test_indi,
                loc_block_data,
                &mut continue_blocking_indi_node,
                block_alt_data,
                calc_alg_context,
            ) {
                blocker_node = continue_blocking_indi_node;
            } else {
                if node_switch_history.is_some()
                    && loc_block_data.is_some()
                    && prev_node_switch_tag > 0
                {
                    (min_test_indi_node_id, min_test_anc_indi_depth) = calc_alg_context
                        .node_switch_history_min_bounds(
                            node_switch_history,
                            prev_node_switch_tag,
                            0,
                            0,
                        );
                }
                let mut anc_indi_node =
                    self.get_ancestor_individual(&mut blocking_test_indi, calc_alg_context);
                while blocker_node.is_none()
                    && !anc_indi_node.is_none()
                    && self.is_individual_node_valid_blocker(anc_indi_node, calc_alg_context)
                    && calc_alg_context
                        .process_context()
                        .node(anc_indi_node)
                        .individual_ancestor_depth()
                        >= min_test_anc_indi_depth
                {
                    if continue_blocking_indi_node != anc_indi_node {
                        // W6-DEFER[api]: STATINC(ANCESTORBLOCKINGSEARCHINDINODECOUNT,calcAlgContext);
                        if self.is_individual_node_concept_label_set_modified(
                            &mut anc_indi_node,
                            prev_node_concept_label_mod_tag,
                            calc_alg_context,
                        ) && self.is_individual_node_blocking(
                            blocking_test_indi,
                            anc_indi_node,
                            loc_block_data,
                            false,
                            block_alt_data,
                            calc_alg_context,
                        ) {
                            blocker_node = anc_indi_node;
                        }
                    }
                    if blocker_node.is_none() {
                        anc_indi_node =
                            self.get_ancestor_individual(&mut anc_indi_node, calc_alg_context);
                    }
                }
            }
        }
        // locBlockData->setBlockingIndividualNode(blockerNode);
        calc_alg_context
            .process_context_mut()
            .blocking_test_data_mut(loc_block_data)
            .set_blocking_individual_node(blocker_node);
        let _ = min_test_indi_node_id;
        blocker_node
    }

    /// Port of `CCalculationTableauCompletionTaskHandleAlgorithm::getAnywhereBlockingIndividualNode`.
    ///
    /// KONCLUDE-PORT-NOTE[api]: as `getAncestorBlockingIndividualNode`, the
    /// block-data + node-switch-history satellites are stubs and deferred to their
    /// neutral values; the descending-id anywhere blocker search (with the
    /// descendant-exclusion ancestor walk) is reproduced over the ported node arena.
    pub fn get_anywhere_blocking_individual_node(
        &mut self,
        blocking_test_indi: NodeId,
        block_alt_data: &mut BlockingAlternativeDataHandle,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        self.clear_blocking_cache(calc_alg_context);
        // W6-DEFER[memory-pool]: taskMemMan = calcAlgContext->getUsedProcessTaskMemoryAllocationManager();
        let mut blocker_node: NodeId = Id::NONE;
        let node_switch_history = calc_alg_context
            .processing_data_box_mut()
            .node_switch_history(false);
        let block_data = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(false);
        let mut loc_block_data = calc_alg_context
            .process_context()
            .node(blocking_test_indi)
            .individual_block_data(true);
        if loc_block_data.is_none() {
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
        let prev_node_switch_tag = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_node_switch_tag();
        let prev_node_concept_label_mod_tag = calc_alg_context
            .process_context()
            .blocking_test_data(loc_block_data)
            .get_concept_label_set_modification_tag();
        let mut min_test_indi_node_id: Cint64 = 0;
        let mut min_test_anc_indi_depth: Cint64 = 0;
        let (current_node_switch_tag, current_label_mod_tag) = {
            let tagger = calc_alg_context.process_context().used_process_tagger();
            (
                tagger.get_current_node_switch_tag(),
                tagger.get_current_concept_label_set_modification_tag(),
            )
        };
        {
            let loc_block_data_ref = calc_alg_context
                .process_context_mut()
                .blocking_test_data_mut(loc_block_data);
            loc_block_data_ref.update_node_switch_tag(current_node_switch_tag);
            loc_block_data_ref.update_concept_label_set_modification_tag(current_label_mod_tag);
        }

        let mut continue_blocking_indi_node: NodeId = Id::NONE;
        if self.continue_individual_node_block(
            blocking_test_indi,
            loc_block_data,
            &mut continue_blocking_indi_node,
            block_alt_data,
            calc_alg_context,
        ) {
            blocker_node = continue_blocking_indi_node;
        } else {
            // W6-DEFER[api]: locBlockData->clearBlockingIndividualNode();
            if self.signature_cached_individual_node_block(
                blocking_test_indi,
                loc_block_data,
                &mut continue_blocking_indi_node,
                block_alt_data,
                calc_alg_context,
            ) {
                blocker_node = continue_blocking_indi_node;
            } else {
                // W6-DEFER[api]: lastContinueTestedBlockingIndiNodeID = locBlockData->getBlockingIndividualNode()
                //   ? ...->getIndividualNodeID() : -1;
                let last_continue_tested_blocking_indi_node_id: Cint64 = -1;
                if node_switch_history.is_some()
                    && loc_block_data.is_some()
                    && prev_node_switch_tag > 0
                {
                    (min_test_indi_node_id, min_test_anc_indi_depth) = calc_alg_context
                        .node_switch_history_min_bounds(
                            node_switch_history,
                            prev_node_switch_tag,
                            0,
                            0,
                        );
                }
                let mut prev_indi_id = calc_alg_context
                    .process_context()
                    .node(blocking_test_indi)
                    .individual_node_id()
                    - 1;
                while blocker_node.is_none()
                    && prev_indi_id > 0
                    && prev_indi_id >= min_test_indi_node_id
                {
                    if prev_indi_id != last_continue_tested_blocking_indi_node_id {
                        let mut prev_indi_node =
                            self.get_up_to_date_individual_by_id(prev_indi_id, calc_alg_context);
                        if !prev_indi_node.is_none()
                            && self
                                .is_individual_node_valid_blocker(prev_indi_node, calc_alg_context)
                            && self.is_individual_node_concept_label_set_modified(
                                &mut prev_indi_node,
                                prev_node_concept_label_mod_tag,
                                calc_alg_context,
                            )
                        {
                            let mut invalid_descendant = false;
                            if calc_alg_context
                                .process_context()
                                .node(prev_indi_node)
                                .individual_ancestor_depth()
                                >= calc_alg_context
                                    .process_context()
                                    .node(blocking_test_indi)
                                    .individual_ancestor_depth()
                            {
                                // make sure the candidate is not a descendant
                                let mut anc_prev_indi_node = prev_indi_node;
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
                                // W6-DEFER[api]: STATINC(ANYWHEREBLOCKINGSEARCHINDINODECOUNT,calcAlgContext);
                                if self.is_individual_node_blocking(
                                    blocking_test_indi,
                                    prev_indi_node,
                                    loc_block_data,
                                    false,
                                    block_alt_data,
                                    calc_alg_context,
                                ) {
                                    blocker_node = prev_indi_node;
                                }
                            }
                        }
                    }
                    prev_indi_id -= 1;
                }
            }
        }
        calc_alg_context
            .process_context_mut()
            .blocking_test_data_mut(loc_block_data)
            .set_blocking_individual_node(blocker_node);
        blocker_node
    }
}

/// Report one check made under `KM_HT_VERIFY_BASE_BLOCKS`. Worker processes of the default route
/// discard their messages, so `KM_HT_VERIFY_LOG=<file>` additionally appends the running count
/// (every 1,000 checks and at each power of two) and every disagreement to a file.
fn report_base_block_check(valid: bool, id: i64) {
    use std::io::Write;
    use std::sync::atomic::{AtomicU64, Ordering};
    static CHECKS: AtomicU64 = AtomicU64::new(0);
    let count = CHECKS.fetch_add(1, Ordering::Relaxed) + 1;
    eprintln!("BASE-BLOCK-VERIFY valid={valid}");
    if !valid {
        eprintln!("BASE-BLOCK-VERIFY differs: node={id}");
    }
    if valid && count % 1000 != 0 && !count.is_power_of_two() {
        return;
    }
    if let Some(path) = super::ht_verify_log() {
        if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
            let line = format!("pid={} checks={count} valid={valid}\n", std::process::id());
            let _ = file.write_all(line.as_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::algorithm::CompletionTaskHandleAlgorithm;
    use super::super::context::CalculationAlgorithmContextBase;
    use super::super::super::model::concept::Concept;
    use super::super::super::model::op::{CCALL, CCATOM, CCATMOST, CCSOME};
    use super::super::super::model::role::Role;
    use super::super::super::model::substrate::{Id, INVALID};
    use super::super::super::process::edge::IndividualLinkEdge;
    use super::super::super::process::node::{IndividualProcessNode, IndividualType};
    use super::super::super::process::reapply_sat::IndividualNodeBlockingTestData;
    use super::super::super::process::descriptor::ConceptDescriptor;
    use super::super::super::process::satellites::ReapplyConceptLabelSet;
    use super::super::super::process::{ConDescId, LabelSetId, NodeId, TrackPointId};
    use super::BlockingAlternativeDataHandle;

    fn make_label_set(ctx: &mut CalculationAlgorithmContextBase, descs: &[ConDescId]) -> LabelSetId {
        let mut set = ReapplyConceptLabelSet::new(INVALID);
        let mut prev = ConDescId::NONE;
        for &d in descs {
            ctx.process_context_mut().con_desc_mut(d).set_next(prev);
            set.insert_concept_get_clash_in_context(
                ctx.process_context(),
                ctx.ontology_arenas(),
                d,
                TrackPointId::NONE,
                None,
                None,
                None,
            );
            prev = d;
        }
        ctx.process_context_mut().alloc_label_set(set)
    }

    #[test]
    fn u19_optimized_blocking_role_restrictions_keeps_ccatmost_and_drops_positive_ccsome() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let role = ctx.ontology_arenas_mut().alloc_role(Role::new());
        let alloc_desc = |ctx: &mut CalculationAlgorithmContextBase, tag: i64, op: i64, neg: bool| {
            let mut c = Concept::new();
            c.set_concept_tag(tag);
            c.set_operator_code(op);
            c.set_role(role);
            let cid = ctx.ontology_arenas_mut().alloc_concept(c);
            let mut d = ConceptDescriptor::new();
            d.concept = cid;
            d.negated = neg;
            ctx.process_context_mut().alloc_con_desc(d)
        };
        let d_atmost = alloc_desc(&mut ctx, 3001, CCATMOST, false);
        let d_all = alloc_desc(&mut ctx, 3002, CCALL, false);
        let d_some_pos = alloc_desc(&mut ctx, 3003, CCSOME, false);
        let d_some_neg = alloc_desc(&mut ctx, 3004, CCSOME, true);

        let ls = make_label_set(&mut ctx, &[d_atmost, d_all, d_some_pos, d_some_neg]);
        let node = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut().node_mut(node).use_reapply_con_label_set = ls;

        let kept = algo.optimized_blocking_blocker_role_restrictions(node, role, &mut ctx);
        assert!(kept.contains(&d_atmost), "M4: positive CCATMOST must be retained");
        assert!(kept.contains(&d_all), "positive CCALL must be retained");
        assert!(kept.contains(&d_some_neg), "negated CCSOME must be retained");
        assert!(!kept.contains(&d_some_pos), "positive CCSOME must be filtered out");
    }

    #[test]
    fn u19_subset_blocking_verifies_containment_when_continue_blocking_is_true() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let mut c_a = Concept::new();
        c_a.set_concept_tag(3101);
        c_a.set_operator_code(CCATOM);
        let cid_a = ctx.ontology_arenas_mut().alloc_concept(c_a);
        let mut d_a = ConceptDescriptor::new();
        d_a.concept = cid_a;
        let d_a = ctx.process_context_mut().alloc_con_desc(d_a);

        let ls_with_a = make_label_set(&mut ctx, &[d_a]);
        let ls_empty = make_label_set(&mut ctx, &[]);

        let test_indi = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let blocking_indi = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut().node_mut(test_indi).use_reapply_con_label_set = ls_with_a;
        ctx.process_context_mut().node_mut(blocking_indi).use_reapply_con_label_set = ls_empty;

        let mut alt: BlockingAlternativeDataHandle = Id::NONE;
        assert!(
            !algo.is_label_concept_sub_set_blocking(
                test_indi,
                blocking_indi,
                Id::NONE,
                true,
                &mut alt,
                &mut ctx,
            ),
            "M5: continue-blocking retest must still reject non-subset labels"
        );
        ctx.process_context_mut().node_mut(blocking_indi).use_reapply_con_label_set = ls_with_a;
        assert!(algo.is_label_concept_sub_set_blocking(
            test_indi,
            blocking_indi,
            Id::NONE,
            true,
            &mut alt,
            &mut ctx,
        ));
    }

    #[test]
    fn u19_continue_blocking_refuses_self_and_descendant_cycle() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        algo.conf_sub_set_blocking = true;
        algo.conf_optimized_sub_set_blocking = false;
        let mut ctx = CalculationAlgorithmContextBase::new();

        let mut c_a = Concept::new();
        c_a.set_concept_tag(3201);
        c_a.set_operator_code(CCATOM);
        let cid_a = ctx.ontology_arenas_mut().alloc_concept(c_a);
        let mut d_a = ConceptDescriptor::new();
        d_a.concept = cid_a;
        let d_a = ctx.process_context_mut().alloc_con_desc(d_a);
        let ls = make_label_set(&mut ctx, &[d_a]);

        let indi = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let desc = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut()
            .node_mut(indi)
            .set_individual_node_id(1)
            .set_individual_type(IndividualType::Blockable)
            .use_reapply_con_label_set = ls;
        ctx.process_context_mut()
            .node_mut(desc)
            .set_individual_node_id(2)
            .set_individual_type(IndividualType::Blockable)
            .use_reapply_con_label_set = ls;

        let mut anc_edge = IndividualLinkEdge::new();
        anc_edge
            .set_source_individual(indi)
            .set_destination_individual(desc);
        let anc_edge_id = ctx.process_context_mut().alloc_edge(anc_edge);
        ctx.process_context_mut()
            .node_mut(desc)
            .set_ancestor_link(anc_edge_id);

        // Descendant cycle: cached blocker is `desc` (child of `indi`).
        let mut bdata = IndividualNodeBlockingTestData::new();
        bdata.set_blocking_individual_node(desc);
        let bdata_id = ctx.process_context_mut().alloc_blocking_test_data(bdata);
        let mut out_blocker: NodeId = Id::NONE;
        let mut alt: BlockingAlternativeDataHandle = Id::NONE;
        assert!(
            !algo.continue_individual_node_block(indi, bdata_id, &mut out_blocker, &mut alt, &mut ctx),
            "M6: continue_individual_node_block must refuse blocking indi by its own descendant"
        );

        // Self cycle: cached blocker is `indi` itself.
        ctx.process_context_mut()
            .blocking_test_data_mut(bdata_id)
            .set_blocking_individual_node(indi);
        assert!(
            !algo.continue_individual_node_block(indi, bdata_id, &mut out_blocker, &mut alt, &mut ctx),
            "M6: continue_individual_node_block must refuse self-blocking"
        );
    }
}
