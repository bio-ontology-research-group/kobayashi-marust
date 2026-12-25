//! Lazy / semi-naive DL-safe rule execution inside `konclude_ht`.
//!
//! Rules are compiled from `NativeRuleJson` into `CompiledNativeRule`s whose
//! atoms reference `OntologyArenas` `ConceptId` / `RoleId` handles and native
//! individual tags (`Cint64`). At candidate fixpoint (and once after initial
//! deterministic expansion before opening the first nondeterministic branch),
//! `CompletionTaskHandleAlgorithm::ht_apply_native_dl_safe_rules` builds sparse
//! nominal-only indexes over the live named-individual representatives, runs a
//! selectivity-ordered indexed backtracking join, folds exact premise
//! `TrackPointId`s via `create_merged_link_dependency_node`, and fires missing
//! head atoms (`Class`, `Role`, `Same`, `Diff`, or empty-head clash).
//!
//! Without the Unique Name Assumption, a body `DifferentIndividualsAtom(x, y)`
//! is satisfied only when `¬{nom(y)} ∈ L(u)` or `¬{nom(x)} ∈ L(v)` (carrying
//! that negative nominal's `TrackPointId` into the conclusion dependency). When
//! `u != v` are neither merged nor proven distinct and the remaining body
//! matches an unsatisfied head, the engine opens a level-0 tautology branch
//! `{nom(v)} ⊔ ¬{nom(v)}` on `u`: branch 0 merges `u = v` (making `Diff` false),
//! while branch 1 adds `¬{nom(v)}` (enabling deterministic rule firing).

use smallvec::SmallVec;

use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::{ConceptId, RoleId};
use super::super::process::dependency::BranchTreeNode;
use super::super::process::node::IndividualProcessNode;
use super::super::process::{BranchNodeId, ConDescId, DependencyId, EdgeId, NodeId, TrackPointId};
use super::algorithm::{BranchKind, CompletionTaskHandleAlgorithm, OrBranchPoint};
use super::context::CalculationAlgorithmContextBase;
use crate::fxhash::{FxHashMap as HashMap, FxHashSet as HashSet};
use crate::orchestrate::cb_to_ht::NATIVE_RULE_MAX_VARS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompiledRuleTerm {
    Var(usize),
    Ind(Cint64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompiledRuleAtom {
    Class {
        concept: ConceptId,
        term: CompiledRuleTerm,
    },
    Role {
        role: RoleId,
        source: CompiledRuleTerm,
        target: CompiledRuleTerm,
    },
    Same {
        left: CompiledRuleTerm,
        right: CompiledRuleTerm,
    },
    Diff {
        left: CompiledRuleTerm,
        right: CompiledRuleTerm,
    },
}

#[derive(Clone, Debug)]
pub struct CompiledNativeRule {
    pub num_vars: usize,
    pub body: Vec<CompiledRuleAtom>,
    pub head: Vec<CompiledRuleAtom>,
    /// Variables appearing only in `head` (or dropped `owl:Thing` body atoms)
    /// that must still be enumerated over `N_I(O)`.
    pub free_vars: Vec<usize>,
}

/// Live nominal-graph snapshot built for one rule-firing pass.
struct LiveNominalIndex {
    /// All live representatives of named individuals in `N_I(O)` (bindable by
    /// rule variables), paired with the optional merge dependency required to
    /// witness that a named individual merged into this node (`NONE` when the
    /// node itself is a named individual).
    bindable_nodes: Vec<(NodeId, TrackPointId)>,
    /// Map from live `NodeId` -> bind dependency (`NONE` for native named nodes).
    bindable_dep: HashMap<NodeId, TrackPointId>,
    /// Map from original individual tag -> `(live_rep, merge_chain_dep)`.
    ind_rep: HashMap<Cint64, (NodeId, TrackPointId)>,
    /// All live representatives (bindable + any constant rep).
    live_nodes: Vec<NodeId>,
    live_set: HashSet<NodeId>,
    /// For each live representative: its primary nominal concept (at level 0 if
    /// possible), plus all `(nominal_concept, merge_dep)` identities carried by
    /// this node for complete `Diff` lookup under merges.
    rep_nominals: HashMap<NodeId, SmallVec<[(ConceptId, TrackPointId); 2]>>,
    /// Body-only class index: `concept -> Vec<(node, dep_tp)>`.
    class_members: HashMap<ConceptId, Vec<(NodeId, TrackPointId)>>,
    /// Body-only class lookup: `(node, concept) -> dep_tp`.
    class_lookup: HashMap<(NodeId, ConceptId), TrackPointId>,
    /// Body-only role indexes:
    /// - `role_fwd[role][u] -> Vec<(v, edge_tp, target_merge_tp)>`
    /// - `role_rev[role][v] -> Vec<(u, edge_tp, target_merge_tp)>`
    /// - `role_edges[role] -> Vec<(u, v, edge_tp, target_merge_tp)>`
    role_fwd: HashMap<RoleId, HashMap<NodeId, Vec<(NodeId, TrackPointId, TrackPointId)>>>,
    role_rev: HashMap<RoleId, HashMap<NodeId, Vec<(NodeId, TrackPointId, TrackPointId)>>>,
    role_edges: HashMap<RoleId, Vec<(NodeId, NodeId, TrackPointId, TrackPointId)>>,
}

/// One queued head action to fire after the read-only join yields a binding.
enum PendingAction {
    Clash {
        node: NodeId,
        deps: SmallVec<[TrackPointId; 8]>,
    },
    AddClass {
        node: NodeId,
        concept: ConceptId,
        deps: SmallVec<[TrackPointId; 8]>,
    },
    AddRole {
        source: NodeId,
        role: RoleId,
        target: NodeId,
        deps: SmallVec<[TrackPointId; 8]>,
    },
    MergeSame {
        left: NodeId,
        right: NodeId,
        right_nom: ConceptId,
        deps: SmallVec<[TrackPointId; 8]>,
    },
    AssertDiff {
        left: NodeId,
        right: NodeId,
        left_nom: ConceptId,
        right_nom: ConceptId,
        deps: SmallVec<[TrackPointId; 8]>,
    },
}

#[derive(Clone, Copy)]
struct Assignment {
    nodes: [NodeId; NATIVE_RULE_MAX_VARS],
    bound: u16,
}

impl Assignment {
    fn empty() -> Self {
        Self {
            nodes: [NodeId::NONE; NATIVE_RULE_MAX_VARS],
            bound: 0,
        }
    }

    #[inline]
    fn is_bound(&self, v: usize) -> bool {
        (self.bound & (1u16 << v)) != 0
    }

    #[inline]
    fn set(&mut self, v: usize, node: NodeId) {
        self.nodes[v] = node;
        self.bound |= 1u16 << v;
    }

    #[inline]
    fn resolve(
        &self,
        term: CompiledRuleTerm,
        index: &LiveNominalIndex,
    ) -> Option<(NodeId, TrackPointId)> {
        match term {
            CompiledRuleTerm::Var(v) => {
                if self.is_bound(v) {
                    let n = self.nodes[v];
                    let bind_tp = index
                        .bindable_dep
                        .get(&n)
                        .copied()
                        .unwrap_or(TrackPointId::NONE);
                    Some((n, bind_tp))
                } else {
                    None
                }
            }
            CompiledRuleTerm::Ind(tag) => index.ind_rep.get(&tag).copied(),
        }
    }
}

#[inline]
fn label_concept_dep(
    calc_alg_context: &CalculationAlgorithmContextBase,
    node: NodeId,
    concept: ConceptId,
    negated: bool,
) -> Option<TrackPointId> {
    let pc = calc_alg_context.process_context();
    let onto = calc_alg_context.ontology_arenas();
    if node.is_none() || node.index() >= pc.node_count() || concept.is_none() {
        return None;
    }
    let ls = pc.node(node).reapply_con_label_set;
    if ls.is_none() {
        return None;
    }
    let tag = onto.concept(concept).get_concept_tag();
    let mut con_des = ConDescId::NONE;
    let mut dep_tp = TrackPointId::NONE;
    let found = pc
        .label_set(ls)
        .get_concept_descriptor_by_tag_in_context(pc, tag, &mut con_des, &mut dep_tp);
    if !found || con_des.is_none() {
        return None;
    }
    (pc.con_desc(con_des).is_negated() == negated).then_some(dep_tp)
}

#[inline]
fn push_dep(deps: &mut SmallVec<[TrackPointId; 8]>, tp: TrackPointId) {
    if tp.is_some() && !deps.contains(&tp) {
        deps.push(tp);
    }
}

fn node_distinct_deps(
    calc_alg_context: &CalculationAlgorithmContextBase,
    index: &LiveNominalIndex,
    u: NodeId,
    v: NodeId,
) -> Option<(TrackPointId, TrackPointId)> {
    if let Some(v_noms) = index.rep_nominals.get(&v) {
        for &(nom_v, v_merge_tp) in v_noms {
            if let Some(neg_tp) = label_concept_dep(calc_alg_context, u, nom_v, true) {
                return Some((neg_tp, v_merge_tp));
            }
        }
    }
    if let Some(u_noms) = index.rep_nominals.get(&u) {
        for &(nom_u, u_merge_tp) in u_noms {
            if let Some(neg_tp) = label_concept_dep(calc_alg_context, v, nom_u, true) {
                return Some((neg_tp, u_merge_tp));
            }
        }
    }
    None
}

impl CompletionTaskHandleAlgorithm {
    /// Fold a list of premise `TrackPointId`s into a single DDB-tracked
    /// `TrackPointId` using `create_merged_link_dependency_node`.
    fn combine_native_rule_deps(
        &self,
        deps: &[TrackPointId],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> TrackPointId {
        let mut uniq: SmallVec<[TrackPointId; 8]> = SmallVec::new();
        for &tp in deps {
            if tp.is_some() && !uniq.contains(&tp) {
                uniq.push(tp);
            }
        }
        if uniq.is_empty() {
            return calc_alg_context.get_or_create_base_dependency_track_point();
        }
        let mut acc = uniq[0];
        for &next in &uniq[1..] {
            let mut merged = TrackPointId::NONE;
            calc_alg_context
                .process_context_mut()
                .create_merged_link_dependency_node(&mut merged, acc, next);
            if merged.is_some() {
                acc = merged;
            }
        }
        acc
    }

    /// Install a direct rule-derived object-property edge `role(source, target)`
    /// with full indirect super-role / inverse / domain / range / disjoint /
    /// reapply propagation and DDB dependency tracking. Returns `true` iff a
    /// new link was installed or a clash/stop was raised.
    fn ht_install_rule_role_edge(
        &mut self,
        mut source: NodeId,
        role: RoleId,
        mut target: NodeId,
        dep_tp: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if source.is_none() || target.is_none() || role.is_none() {
            return false;
        }
        if self.has_individuals_link(&mut source, &mut target, role, true, calc_alg_context) {
            return false;
        }
        // Clear any backend blocking flags on both endpoints before adding the
        // new edge so domain/range/inverse/cardinality/∀ reapply observes it.
        let native_blocking_flags = IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED;
        for endpoint in [source, target] {
            self.invalidate_native_nominal_backend_blocking(endpoint, calc_alg_context);
            if calc_alg_context
                .process_context()
                .node(endpoint)
                .has_partial_processing_restriction_flags(native_blocking_flags)
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(endpoint)
                    .clear_processing_restriction_flags(native_blocking_flags);
            }
        }
        let mut super_roles = calc_alg_context
            .ontology_arenas()
            .role(role)
            .get_indirect_super_role_list()
            .to_vec();
        if !super_roles
            .iter()
            .any(|link| link.target == role && !link.negated)
        {
            super_roles.push(NegLink {
                target: role,
                negated: false,
            });
        }
        let edges_before = calc_alg_context.process_context().edges().len();
        let link: EdgeId = self.create_new_individuals_links_reapplyed(
            source,
            target,
            &super_roles,
            role,
            dep_tp,
            true,
            calc_alg_context,
        );
        if calc_alg_context.has_pending_signal() {
            return true;
        }
        if link.is_some() || calc_alg_context.process_context().edges().len() > edges_before {
            self.retest_native_nominal_after_new_links(source, calc_alg_context);
            self.propagate_individual_node_modified(&mut source, calc_alg_context);
            self.add_individual_to_processing_queue(source, calc_alg_context);
            if target != source && !calc_alg_context.has_pending_signal() {
                self.retest_native_nominal_after_new_links(target, calc_alg_context);
                self.propagate_individual_node_modified(&mut target, calc_alg_context);
                self.add_individual_to_processing_queue(target, calc_alg_context);
            }
            return true;
        }
        false
    }

    /// Open a tautology branch `{nom_v} ⊔ ¬{nom_v}` on `u` to decide an
    /// undecided `DifferentIndividualsAtom(u, v)` without assuming UNA.
    fn open_native_rule_diff_branch(
        &mut self,
        u: NodeId,
        nom_v: ConceptId,
        premise_deps: &[TrackPointId],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if u.is_none() || nom_v.is_none() {
            return false;
        }
        if label_concept_dep(calc_alg_context, u, nom_v, false).is_some()
            || label_concept_dep(calc_alg_context, u, nom_v, true).is_some()
        {
            return false;
        }
        if self.defer_or_branching {
            self.drain_aborted = true;
            return false;
        }
        if !self.branch_epoch_within_budget(calc_alg_context) {
            return false;
        }
        let base_tp = self.combine_native_rule_deps(premise_deps, calc_alg_context);
        let operands = vec![
            NegLink {
                target: nom_v,
                negated: false,
            },
            NegLink {
                target: nom_v,
                negated: true,
            },
        ];
        let parent_branch: BranchNodeId = self
            .or_branch_stack
            .last()
            .map(|bp| bp.branch_node)
            .unwrap_or(BranchNodeId::NONE);
        let root_branch: BranchNodeId = self
            .or_branch_stack
            .first()
            .map(|bp| bp.branch_node)
            .unwrap_or(BranchNodeId::NONE);
        let or_dependency_node: DependencyId = if self.conf_build_dependencies {
            let mut u_mut = u;
            self.create_or_dependency(&mut u_mut, ConDescId::NONE, base_tp, calc_alg_context)
        } else {
            calc_alg_context
                .process_context_mut()
                .alloc_or_dependency_node()
        };
        let parent_used_branch_node = calc_alg_context.base.used_branch_tree_node;
        let alt_track_points = self.ht_mint_alternative_track_points(
            or_dependency_node,
            2,
            parent_used_branch_node,
            calc_alg_context,
        );
        let branch_node: BranchNodeId =
            calc_alg_context
                .process_context_mut()
                .alloc_branch_node(BranchTreeNode {
                    process_tag: 0,
                    parent_node: parent_branch,
                    root_node: root_branch,
                    branched_dep_track_point: Id::NONE,
                    sat_calc_task: INVALID,
                });
        let node_count_at_push = calc_alg_context.process_context().node_count();
        let first_alt_tp = alt_track_points.first().copied().unwrap_or(Id::NONE);
        calc_alg_context.push_branch_epoch();
        super::branch_census::note(super::branch_census::KIND_NATIVE_RULE, None, calc_alg_context.databox_epoch_stack.len());
        self.record_or_branch_open(u, calc_alg_context);
        self.or_branch_stack.push(OrBranchPoint {
            node: u,
            disjuncts: operands,
            alternative_order: vec![0, 1],
            current_alt: 0,
            branching_concept: ConceptId::NONE,
            negate: false,
            next_alt: 1,
            dep_track_point: base_tp,
            branch_node,
            or_dependency_node,
            alt_track_points,
            parent_used_branch_node,
            node_label_snapshot: Default::default(),
            node_queue_snapshot: Default::default(),
            node_count_at_push,
            kind: BranchKind::Disjunction,
            own_epoch: true,
        });
        let add_tp = if first_alt_tp.is_some() {
            calc_alg_context.base.used_branch_tree_node = calc_alg_context
                .process_context()
                .track_point(first_alt_tp)
                .get_branch_node();
            first_alt_tp
        } else {
            base_tp
        };
        let mut u_mut = u;
        self.add_concept_to_individual(
            nom_v,
            false,
            &mut u_mut,
            add_tp,
            true,
            true,
            calc_alg_context,
        );
        if !calc_alg_context.has_pending_signal() {
            self.add_individual_to_processing_queue(u_mut, calc_alg_context);
        }
        true
    }

    /// Build the live nominal index covering all bindable named individuals and
    /// any constant individual referenced in `native_dl_safe_rules`.
    fn build_live_nominal_index(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> LiveNominalIndex {
        let mut body_concepts: HashSet<ConceptId> = HashSet::default();
        let mut body_roles: HashSet<RoleId> = HashSet::default();
        let mut constant_tags: HashSet<Cint64> = HashSet::default();
        for rule in self.native_dl_safe_rules.iter() {
            for atom in &rule.body {
                match *atom {
                    CompiledRuleAtom::Class { concept, term } => {
                        body_concepts.insert(concept);
                        if let CompiledRuleTerm::Ind(t) = term {
                            constant_tags.insert(t);
                        }
                    }
                    CompiledRuleAtom::Role {
                        role,
                        source,
                        target,
                    } => {
                        body_roles.insert(role);
                        if let CompiledRuleTerm::Ind(t) = source {
                            constant_tags.insert(t);
                        }
                        if let CompiledRuleTerm::Ind(t) = target {
                            constant_tags.insert(t);
                        }
                    }
                    CompiledRuleAtom::Same { left, right }
                    | CompiledRuleAtom::Diff { left, right } => {
                        if let CompiledRuleTerm::Ind(t) = left {
                            constant_tags.insert(t);
                        }
                        if let CompiledRuleTerm::Ind(t) = right {
                            constant_tags.insert(t);
                        }
                    }
                }
            }
            for atom in &rule.head {
                match *atom {
                    CompiledRuleAtom::Class { term, .. } => {
                        if let CompiledRuleTerm::Ind(t) = term {
                            constant_tags.insert(t);
                        }
                    }
                    CompiledRuleAtom::Role { source, target, .. } => {
                        if let CompiledRuleTerm::Ind(t) = source {
                            constant_tags.insert(t);
                        }
                        if let CompiledRuleTerm::Ind(t) = target {
                            constant_tags.insert(t);
                        }
                    }
                    CompiledRuleAtom::Same { left, right }
                    | CompiledRuleAtom::Diff { left, right } => {
                        if let CompiledRuleTerm::Ind(t) = left {
                            constant_tags.insert(t);
                        }
                        if let CompiledRuleTerm::Ind(t) = right {
                            constant_tags.insert(t);
                        }
                    }
                }
            }
        }

        let bindable_tags: Vec<Cint64> = self.native_rule_bindable_tags.as_ref().clone();
        let nom_by_tag = std::sync::Arc::clone(&self.native_rule_nominal_concept_by_tag);
        let mut all_tags: Vec<(Cint64, bool)> =
            Vec::with_capacity(bindable_tags.len() + constant_tags.len());
        let mut seen_tags: HashSet<Cint64> = HashSet::default();
        for tag in bindable_tags {
            if seen_tags.insert(tag) {
                all_tags.push((tag, true));
            }
        }
        for tag in constant_tags {
            if seen_tags.insert(tag) {
                all_tags.push((tag, false));
            }
        }

        let mut ind_rep: HashMap<Cint64, (NodeId, TrackPointId)> = HashMap::default();
        let mut bindable_dep: HashMap<NodeId, TrackPointId> = HashMap::default();
        let mut live_set: HashSet<NodeId> = HashSet::default();
        let mut live_nodes: Vec<NodeId> = Vec::new();
        let mut rep_nominals: HashMap<NodeId, SmallVec<[(ConceptId, TrackPointId); 2]>> =
            HashMap::default();

        for (tag, is_bindable) in all_tags {
            let raw = calc_alg_context
                .processing_data_box()
                .individual_process_node_vector()
                .get_data(-tag);
            if raw.is_none() || raw.index() >= calc_alg_context.process_context().node_count() {
                continue;
            }
            let Some((rep, merge_tp, _det)) =
                self.resolve_native_merge_chain(raw, calc_alg_context)
            else {
                continue;
            };
            if rep.is_none() || rep.index() >= calc_alg_context.process_context().node_count() {
                continue;
            }
            if calc_alg_context
                .process_context()
                .node(rep)
                .has_purged_blocked_processing_restriction_flags()
            {
                continue;
            }
            ind_rep.insert(tag, (rep, merge_tp));
            if live_set.insert(rep) {
                live_nodes.push(rep);
            }
            if is_bindable {
                // Prefer NONE (native named node, unconditional) over a merge
                // dependency from another named individual merging into `rep`.
                bindable_dep
                    .entry(rep)
                    .and_modify(|existing| {
                        if merge_tp.is_none() {
                            *existing = TrackPointId::NONE;
                        }
                    })
                    .or_insert(merge_tp);
            }
            if let Some(&nom_c) = nom_by_tag.get(&tag) {
                let entry = rep_nominals.entry(rep).or_default();
                if merge_tp.is_none() {
                    // Put the unconditional primary nominal concept first.
                    entry.insert(0, (nom_c, TrackPointId::NONE));
                } else if !entry.iter().any(|&(c, _)| c == nom_c) {
                    entry.push((nom_c, merge_tp));
                }
            }
        }

        // Also ensure every live rep has its own native nominal concept if it
        // wasn't among `all_tags` (e.g., an anonymous individual into which a
        // named individual merged).
        for &rep in &live_nodes {
            if let Some(own_tag) = self.native_nominal_tag_for_node(rep, calc_alg_context) {
                if let Some(&nom_c) = nom_by_tag.get(&own_tag) {
                    let entry = rep_nominals.entry(rep).or_default();
                    if !entry.iter().any(|&(c, _)| c == nom_c) {
                        entry.insert(0, (nom_c, TrackPointId::NONE));
                    }
                }
            }
        }

        let bindable_nodes: Vec<(NodeId, TrackPointId)> = live_nodes
            .iter()
            .filter_map(|&n| bindable_dep.get(&n).map(|&tp| (n, tp)))
            .collect();

        // Build body-class index ONLY for concepts appearing in rule bodies.
        let mut class_members: HashMap<ConceptId, Vec<(NodeId, TrackPointId)>> = HashMap::default();
        let mut class_lookup: HashMap<(NodeId, ConceptId), TrackPointId> = HashMap::default();
        if !body_concepts.is_empty() {
            for &c in &body_concepts {
                let mut members = Vec::new();
                for &node in &live_nodes {
                    if let Some(dep_tp) = label_concept_dep(calc_alg_context, node, c, false) {
                        members.push((node, dep_tp));
                        class_lookup.insert((node, c), dep_tp);
                    }
                }
                class_members.insert(c, members);
            }
        }

        // Build body-role index ONLY for roles appearing in rule bodies, using a
        // single forward pass per live nominal node plus its ancestor link.
        let mut role_fwd: HashMap<RoleId, HashMap<NodeId, Vec<(NodeId, TrackPointId, TrackPointId)>>> =
            HashMap::default();
        let mut role_rev: HashMap<RoleId, HashMap<NodeId, Vec<(NodeId, TrackPointId, TrackPointId)>>> =
            HashMap::default();
        let mut role_edges: HashMap<RoleId, Vec<(NodeId, NodeId, TrackPointId, TrackPointId)>> =
            HashMap::default();
        if !body_roles.is_empty() {
            let mut role_dispatch: HashMap<RoleId, SmallVec<[(RoleId, bool); 4]>> =
                HashMap::default();
            let role_count = calc_alg_context.ontology_arenas().role_count();
            for r_idx in 0..role_count {
                let edge_role = RoleId::new(r_idx);
                let mut matched: SmallVec<[(RoleId, bool); 4]> = SmallVec::new();
                for &body_r in &body_roles {
                    if self.ht_signed_role_matches(edge_role, body_r, false, calc_alg_context) {
                        matched.push((body_r, false));
                    }
                    if self.ht_signed_role_matches(edge_role, body_r, true, calc_alg_context) {
                        matched.push((body_r, true));
                    }
                }
                if !matched.is_empty() {
                    role_dispatch.insert(edge_role, matched);
                }
            }

            let mut seen_triples: HashSet<(RoleId, NodeId, NodeId)> = HashSet::default();
            let mut push_body_edge = |body_r: RoleId,
                                      src: NodeId,
                                      dst: NodeId,
                                      edge_tp: TrackPointId,
                                      merge_tp: TrackPointId| {
                if seen_triples.insert((body_r, src, dst)) {
                    role_fwd
                        .entry(body_r)
                        .or_default()
                        .entry(src)
                        .or_default()
                        .push((dst, edge_tp, merge_tp));
                    role_rev
                        .entry(body_r)
                        .or_default()
                        .entry(dst)
                        .or_default()
                        .push((src, edge_tp, merge_tp));
                    role_edges
                        .entry(body_r)
                        .or_default()
                        .push((src, dst, edge_tp, merge_tp));
                }
            };

            for &u in &live_nodes {
                // Collect raw `(succ_id, raw_target)` pairs once per live node.
                let mut raw_succs: SmallVec<[(Cint64, NodeId); 8]> = SmallVec::new();
                {
                    let pc = calc_alg_context.process_context();
                    let nv = calc_alg_context
                        .processing_data_box()
                        .individual_process_node_vector();
                    let mut it = pc.node_successor_iterator(u);
                    while it.has_next() {
                        let first = it.next_link(false);
                        let succ_id = it.next_individual_id(true);
                        if first.is_none() {
                            continue;
                        }
                        let raw_target = nv.get_data(succ_id);
                        if raw_target.is_some() {
                            raw_succs.push((succ_id, raw_target));
                        }
                    }
                }
                for (succ_id, raw_target) in raw_succs {
                    let Some((v, target_merge_tp, _)) =
                        self.resolve_native_merge_chain(raw_target, calc_alg_context)
                    else {
                        continue;
                    };
                    if !live_set.contains(&v) {
                        continue;
                    }
                    let pc = calc_alg_context.process_context();
                    let mut rit = pc.node_successor_role_iterator(u, succ_id);
                    while rit.has_next() {
                        let edge = rit.next(true);
                        if edge.is_none() {
                            continue;
                        }
                        let e = pc.edge(edge);
                        let edge_role = e.get_link_role();
                        if let Some(matches) = role_dispatch.get(&edge_role) {
                            let edge_tp = e.get_dependency_track_point();
                            for &(body_r, inv) in matches {
                                if !inv {
                                    push_body_edge(body_r, u, v, edge_tp, target_merge_tp);
                                } else {
                                    push_body_edge(body_r, v, u, edge_tp, target_merge_tp);
                                }
                            }
                        }
                    }
                }
                // Also inspect `u`'s ancestor link if present (e.g., if not
                // mirrored in the opposite endpoint's successor table).
                let anc = calc_alg_context.process_context().node(u).get_ancestor_link();
                if anc.is_some() {
                    let (edge_role, edge_tp, es, ed) = {
                        let e = calc_alg_context.process_context().edge(anc);
                        (
                            e.get_link_role(),
                            e.get_dependency_track_point(),
                            e.get_source_individual(),
                            e.get_destination_individual(),
                        )
                    };
                    if let Some(matches) = role_dispatch.get(&edge_role) {
                        if es.is_some() && ed.is_some() {
                            if let (Some((su, su_tp, _)), Some((dv, dv_tp, _))) = (
                                self.resolve_native_merge_chain(es, calc_alg_context),
                                self.resolve_native_merge_chain(ed, calc_alg_context),
                            ) {
                                if live_set.contains(&su) && live_set.contains(&dv) {
                                    let merge_tp = if su_tp.is_some() && dv_tp.is_some() {
                                        self.combine_native_rule_deps(
                                            &[su_tp, dv_tp],
                                            calc_alg_context,
                                        )
                                    } else if su_tp.is_some() {
                                        su_tp
                                    } else {
                                        dv_tp
                                    };
                                    for &(body_r, inv) in matches {
                                        if !inv {
                                            push_body_edge(body_r, su, dv, edge_tp, merge_tp);
                                        } else {
                                            push_body_edge(body_r, dv, su, edge_tp, merge_tp);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        LiveNominalIndex {
            bindable_nodes,
            bindable_dep,
            ind_rep,
            live_nodes,
            live_set,
            rep_nominals,
            class_members,
            class_lookup,
            role_fwd,
            role_rev,
            role_edges,
        }
    }

    /// Evaluate all compiled DL-safe rules over the current completion graph.
    ///
    /// - When `allow_diff_branch` is `true` (at candidate fixpoint): fires
    ///   deterministic missing head atoms, or if none are ready and an
    ///   undecided `Diff(u, v)` guards an unsatisfied head, opens a level-0
    ///   tautology branch `{nom(v)} ⊔ ¬{nom(v)}` on `u`.
    /// - When `allow_diff_branch` is `false` (pre-NonDet deterministic pass):
    ///   fires only fully decided deterministic rule heads without opening any
    ///   branch.
    ///
    /// Returns `true` iff any concept/edge/merge/clash/branch was applied.
    pub fn ht_apply_native_dl_safe_rules(
        &mut self,
        allow_diff_branch: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if self.native_dl_safe_rules.is_empty() || calc_alg_context.has_pending_signal() {
            return false;
        }
        let rules = std::sync::Arc::clone(&self.native_dl_safe_rules);
        let index = self.build_live_nominal_index(calc_alg_context);
        if index.live_nodes.is_empty() {
            return false;
        }

        let mut actions: Vec<PendingAction> = Vec::new();
        let mut seen_class_adds: HashSet<(NodeId, ConceptId)> = HashSet::default();
        let mut seen_role_adds: HashSet<(NodeId, RoleId, NodeId)> = HashSet::default();
        let mut seen_same_adds: HashSet<(NodeId, NodeId)> = HashSet::default();
        let mut seen_diff_adds: HashSet<(NodeId, NodeId)> = HashSet::default();
        let mut first_undecided_diff: Option<(NodeId, NodeId)> = None;
        let mut stop_on_immediate = false;

        for rule in rules.iter() {
            if stop_on_immediate {
                break;
            }
            // Fast short-circuit: if any body class/role has 0 live instances,
            // the rule cannot match anything.
            let empty_relation = rule.body.iter().any(|atom| match atom {
                CompiledRuleAtom::Class { concept, .. } => index
                    .class_members
                    .get(concept)
                    .is_none_or(Vec::is_empty),
                CompiledRuleAtom::Role { role, .. } => {
                    index.role_edges.get(role).is_none_or(Vec::is_empty)
                }
                _ => false,
            });
            if empty_relation {
                continue;
            }
            if !rule.free_vars.is_empty() && index.bindable_nodes.is_empty() {
                continue;
            }

            let mut used_mask: u64 = 0;
            let mut deps: SmallVec<[TrackPointId; 8]> = SmallVec::new();
            let assign = Assignment::empty();
            #[allow(clippy::too_many_arguments)]
            fn eval_rule(
                algo: &CompletionTaskHandleAlgorithm,
                ctx: &CalculationAlgorithmContextBase,
                index: &LiveNominalIndex,
                rule: &CompiledNativeRule,
                used_mask: u64,
                assign: Assignment,
                deps: &mut SmallVec<[TrackPointId; 8]>,
                undecided_diff: Option<(NodeId, NodeId)>,
                free_idx: usize,
                actions: &mut Vec<PendingAction>,
                seen_class_adds: &mut HashSet<(NodeId, ConceptId)>,
                seen_role_adds: &mut HashSet<(NodeId, RoleId, NodeId)>,
                seen_same_adds: &mut HashSet<(NodeId, NodeId)>,
                seen_diff_adds: &mut HashSet<(NodeId, NodeId)>,
                first_undecided_diff: &mut Option<(NodeId, NodeId)>,
                stop_on_immediate: &mut bool,
            ) {
                if *stop_on_immediate {
                    return;
                }
                // Pick the next un-evaluated body atom with smallest estimated
                // branching factor (fully bound atoms first: score 0).
                let mut best_atom: Option<usize> = None;
                let mut best_cost: usize = usize::MAX;
                for (i, atom) in rule.body.iter().enumerate() {
                    if i < 64 && (used_mask & (1u64 << i)) != 0 {
                        continue;
                    }
                    let cost = match *atom {
                        CompiledRuleAtom::Class { concept, term } => {
                            if assign.resolve(term, index).is_some() {
                                0
                            } else {
                                2 + index
                                    .class_members
                                    .get(&concept)
                                    .map_or(0, Vec::len)
                            }
                        }
                        CompiledRuleAtom::Role {
                            role,
                            source,
                            target,
                        } => {
                            let sb = assign.resolve(source, index);
                            let tb = assign.resolve(target, index);
                            match (sb, tb) {
                                (Some(_), Some(_)) => 0,
                                (Some((u, _)), None) => {
                                    1 + index
                                        .role_fwd
                                        .get(&role)
                                        .and_then(|m| m.get(&u))
                                        .map_or(0, Vec::len)
                                }
                                (None, Some((v, _))) => {
                                    1 + index
                                        .role_rev
                                        .get(&role)
                                        .and_then(|m| m.get(&v))
                                        .map_or(0, Vec::len)
                                }
                                (None, None) => {
                                    2 + index.role_edges.get(&role).map_or(0, Vec::len)
                                }
                            }
                        }
                        CompiledRuleAtom::Same { left, right } => {
                            let lb = assign.resolve(left, index).is_some();
                            let rb = assign.resolve(right, index).is_some();
                            if lb && rb {
                                0
                            } else if lb || rb {
                                1
                            } else {
                                3 + index.bindable_nodes.len()
                            }
                        }
                        CompiledRuleAtom::Diff { left, right } => {
                            let lb = assign.resolve(left, index).is_some();
                            let rb = assign.resolve(right, index).is_some();
                            if lb && rb {
                                0
                            } else {
                                4 + index.bindable_nodes.len()
                            }
                        }
                    };
                    if cost < best_cost {
                        best_cost = cost;
                        best_atom = Some(i);
                        if cost == 0 {
                            break;
                        }
                    }
                }

                if let Some(atom_idx) = best_atom {
                    let next_mask = used_mask | (1u64 << atom_idx);
                    let saved_deps_len = deps.len();
                    match rule.body[atom_idx] {
                        CompiledRuleAtom::Class { concept, term } => {
                            if let Some((u, term_tp)) = assign.resolve(term, index) {
                                if let Some(&c_tp) = index.class_lookup.get(&(u, concept)) {
                                    push_dep(deps, term_tp);
                                    push_dep(deps, c_tp);
                                    eval_rule(
                                        algo,
                                        ctx,
                                        index,
                                        rule,
                                        next_mask,
                                        assign,
                                        deps,
                                        undecided_diff,
                                        free_idx,
                                        actions,
                                        seen_class_adds,
                                        seen_role_adds,
                                        seen_same_adds,
                                        seen_diff_adds,
                                        first_undecided_diff,
                                        stop_on_immediate,
                                    );
                                    deps.truncate(saved_deps_len);
                                }
                            } else if let CompiledRuleTerm::Var(v) = term {
                                if let Some(members) = index.class_members.get(&concept) {
                                    for &(u, c_tp) in members {
                                        let Some(&bind_tp) = index.bindable_dep.get(&u) else {
                                            continue;
                                        };
                                        let mut next_assign = assign;
                                        next_assign.set(v, u);
                                        push_dep(deps, bind_tp);
                                        push_dep(deps, c_tp);
                                        eval_rule(
                                            algo,
                                            ctx,
                                            index,
                                            rule,
                                            next_mask,
                                            next_assign,
                                            deps,
                                            undecided_diff,
                                            free_idx,
                                            actions,
                                            seen_class_adds,
                                            seen_role_adds,
                                            seen_same_adds,
                                            seen_diff_adds,
                                            first_undecided_diff,
                                            stop_on_immediate,
                                        );
                                        deps.truncate(saved_deps_len);
                                        if *stop_on_immediate {
                                            return;
                                        }
                                    }
                                }
                            }
                        }
                        CompiledRuleAtom::Role {
                            role,
                            source,
                            target,
                        } => {
                            let sb = assign.resolve(source, index);
                            let tb = assign.resolve(target, index);
                            match (sb, tb) {
                                (Some((u, s_tp)), Some((v, t_tp))) => {
                                    if let Some(nbrs) =
                                        index.role_fwd.get(&role).and_then(|m| m.get(&u))
                                    {
                                        if let Some(&(_, e_tp, tm_tp)) =
                                            nbrs.iter().find(|&&(dst, _, _)| dst == v)
                                        {
                                            push_dep(deps, s_tp);
                                            push_dep(deps, t_tp);
                                            push_dep(deps, e_tp);
                                            push_dep(deps, tm_tp);
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                assign,
                                                deps,
                                                undecided_diff,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                        }
                                    }
                                }
                                (Some((u, s_tp)), None) => {
                                    if let CompiledRuleTerm::Var(tv) = target {
                                        if let Some(nbrs) =
                                            index.role_fwd.get(&role).and_then(|m| m.get(&u))
                                        {
                                            for &(v, e_tp, tm_tp) in nbrs {
                                                let Some(&bind_tp) = index.bindable_dep.get(&v)
                                                else {
                                                    continue;
                                                };
                                                let mut next_assign = assign;
                                                next_assign.set(tv, v);
                                                push_dep(deps, s_tp);
                                                push_dep(deps, bind_tp);
                                                push_dep(deps, e_tp);
                                                push_dep(deps, tm_tp);
                                                eval_rule(
                                                    algo,
                                                    ctx,
                                                    index,
                                                    rule,
                                                    next_mask,
                                                    next_assign,
                                                    deps,
                                                    undecided_diff,
                                                    free_idx,
                                                    actions,
                                                    seen_class_adds,
                                                    seen_role_adds,
                                                    seen_same_adds,
                                                    seen_diff_adds,
                                                    first_undecided_diff,
                                                    stop_on_immediate,
                                                );
                                                deps.truncate(saved_deps_len);
                                                if *stop_on_immediate {
                                                    return;
                                                }
                                            }
                                        }
                                    }
                                }
                                (None, Some((v, t_tp))) => {
                                    if let CompiledRuleTerm::Var(sv) = source {
                                        if let Some(preds) =
                                            index.role_rev.get(&role).and_then(|m| m.get(&v))
                                        {
                                            for &(u, e_tp, tm_tp) in preds {
                                                let Some(&bind_tp) = index.bindable_dep.get(&u)
                                                else {
                                                    continue;
                                                };
                                                let mut next_assign = assign;
                                                next_assign.set(sv, u);
                                                push_dep(deps, bind_tp);
                                                push_dep(deps, t_tp);
                                                push_dep(deps, e_tp);
                                                push_dep(deps, tm_tp);
                                                eval_rule(
                                                    algo,
                                                    ctx,
                                                    index,
                                                    rule,
                                                    next_mask,
                                                    next_assign,
                                                    deps,
                                                    undecided_diff,
                                                    free_idx,
                                                    actions,
                                                    seen_class_adds,
                                                    seen_role_adds,
                                                    seen_same_adds,
                                                    seen_diff_adds,
                                                    first_undecided_diff,
                                                    stop_on_immediate,
                                                );
                                                deps.truncate(saved_deps_len);
                                                if *stop_on_immediate {
                                                    return;
                                                }
                                            }
                                        }
                                    }
                                }
                                (None, None) => {
                                    if let (CompiledRuleTerm::Var(sv), CompiledRuleTerm::Var(tv)) =
                                        (source, target)
                                    {
                                        if let Some(edges) = index.role_edges.get(&role) {
                                            for &(u, v, e_tp, tm_tp) in edges {
                                                if sv == tv && u != v {
                                                    continue;
                                                }
                                                let (Some(&u_tp), Some(&v_tp)) = (
                                                    index.bindable_dep.get(&u),
                                                    index.bindable_dep.get(&v),
                                                ) else {
                                                    continue;
                                                };
                                                let mut next_assign = assign;
                                                next_assign.set(sv, u);
                                                next_assign.set(tv, v);
                                                push_dep(deps, u_tp);
                                                push_dep(deps, v_tp);
                                                push_dep(deps, e_tp);
                                                push_dep(deps, tm_tp);
                                                eval_rule(
                                                    algo,
                                                    ctx,
                                                    index,
                                                    rule,
                                                    next_mask,
                                                    next_assign,
                                                    deps,
                                                    undecided_diff,
                                                    free_idx,
                                                    actions,
                                                    seen_class_adds,
                                                    seen_role_adds,
                                                    seen_same_adds,
                                                    seen_diff_adds,
                                                    first_undecided_diff,
                                                    stop_on_immediate,
                                                );
                                                deps.truncate(saved_deps_len);
                                                if *stop_on_immediate {
                                                    return;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        CompiledRuleAtom::Same { left, right } => {
                            let lb = assign.resolve(left, index);
                            let rb = assign.resolve(right, index);
                            match (lb, rb) {
                                (Some((u, l_tp)), Some((v, r_tp))) => {
                                    if u == v {
                                        push_dep(deps, l_tp);
                                        push_dep(deps, r_tp);
                                        eval_rule(
                                            algo,
                                            ctx,
                                            index,
                                            rule,
                                            next_mask,
                                            assign,
                                            deps,
                                            undecided_diff,
                                            free_idx,
                                            actions,
                                            seen_class_adds,
                                            seen_role_adds,
                                            seen_same_adds,
                                            seen_diff_adds,
                                            first_undecided_diff,
                                            stop_on_immediate,
                                        );
                                        deps.truncate(saved_deps_len);
                                    }
                                }
                                (Some((u, l_tp)), None) => {
                                    if let CompiledRuleTerm::Var(rv) = right {
                                        if let Some(&bind_tp) = index.bindable_dep.get(&u) {
                                            let mut next_assign = assign;
                                            next_assign.set(rv, u);
                                            push_dep(deps, l_tp);
                                            push_dep(deps, bind_tp);
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                next_assign,
                                                deps,
                                                undecided_diff,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                        }
                                    }
                                }
                                (None, Some((v, r_tp))) => {
                                    if let CompiledRuleTerm::Var(lv) = left {
                                        if let Some(&bind_tp) = index.bindable_dep.get(&v) {
                                            let mut next_assign = assign;
                                            next_assign.set(lv, v);
                                            push_dep(deps, bind_tp);
                                            push_dep(deps, r_tp);
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                next_assign,
                                                deps,
                                                undecided_diff,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                        }
                                    }
                                }
                                (None, None) => {
                                    if let (CompiledRuleTerm::Var(lv), CompiledRuleTerm::Var(rv)) =
                                        (left, right)
                                    {
                                        for &(u, u_tp) in &index.bindable_nodes {
                                            let mut next_assign = assign;
                                            next_assign.set(lv, u);
                                            next_assign.set(rv, u);
                                            push_dep(deps, u_tp);
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                next_assign,
                                                deps,
                                                undecided_diff,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                            if *stop_on_immediate {
                                                return;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        CompiledRuleAtom::Diff { left, right } => {
                            let lb = assign.resolve(left, index);
                            let rb = assign.resolve(right, index);
                            match (lb, rb) {
                                (Some((u, l_tp)), Some((v, r_tp))) => {
                                    if u == v {
                                        return;
                                    }
                                    push_dep(deps, l_tp);
                                    push_dep(deps, r_tp);
                                    let next_undecided = if let Some((neg_tp, merge_tp)) =
                                        node_distinct_deps(ctx, index, u, v)
                                    {
                                        push_dep(deps, neg_tp);
                                        push_dep(deps, merge_tp);
                                        undecided_diff
                                    } else {
                                        undecided_diff.or(Some((u, v)))
                                    };
                                    eval_rule(
                                        algo,
                                        ctx,
                                        index,
                                        rule,
                                        next_mask,
                                        assign,
                                        deps,
                                        next_undecided,
                                        free_idx,
                                        actions,
                                        seen_class_adds,
                                        seen_role_adds,
                                        seen_same_adds,
                                        seen_diff_adds,
                                        first_undecided_diff,
                                        stop_on_immediate,
                                    );
                                    deps.truncate(saved_deps_len);
                                }
                                (Some((u, l_tp)), None) => {
                                    if let CompiledRuleTerm::Var(rv) = right {
                                        for &(v, v_tp) in &index.bindable_nodes {
                                            if u == v {
                                                continue;
                                            }
                                            let mut next_assign = assign;
                                            next_assign.set(rv, v);
                                            push_dep(deps, l_tp);
                                            push_dep(deps, v_tp);
                                            let next_undecided = if let Some((neg_tp, merge_tp)) =
                                                node_distinct_deps(ctx, index, u, v)
                                            {
                                                push_dep(deps, neg_tp);
                                                push_dep(deps, merge_tp);
                                                undecided_diff
                                            } else {
                                                undecided_diff.or(Some((u, v)))
                                            };
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                next_assign,
                                                deps,
                                                next_undecided,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                            if *stop_on_immediate {
                                                return;
                                            }
                                        }
                                    }
                                }
                                (None, Some((v, r_tp))) => {
                                    if let CompiledRuleTerm::Var(lv) = left {
                                        for &(u, u_tp) in &index.bindable_nodes {
                                            if u == v {
                                                continue;
                                            }
                                            let mut next_assign = assign;
                                            next_assign.set(lv, u);
                                            push_dep(deps, u_tp);
                                            push_dep(deps, r_tp);
                                            let next_undecided = if let Some((neg_tp, merge_tp)) =
                                                node_distinct_deps(ctx, index, u, v)
                                            {
                                                push_dep(deps, neg_tp);
                                                push_dep(deps, merge_tp);
                                                undecided_diff
                                            } else {
                                                undecided_diff.or(Some((u, v)))
                                            };
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                next_mask,
                                                next_assign,
                                                deps,
                                                next_undecided,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                            if *stop_on_immediate {
                                                return;
                                            }
                                        }
                                    }
                                }
                                (None, None) => {
                                    if let (CompiledRuleTerm::Var(lv), CompiledRuleTerm::Var(rv)) =
                                        (left, right)
                                    {
                                        if lv == rv {
                                            return;
                                        }
                                        for &(u, u_tp) in &index.bindable_nodes {
                                            let mut next_assign = assign;
                                            next_assign.set(lv, u);
                                            push_dep(deps, u_tp);
                                            // Leave atom in `used_mask` unset so
                                            // the next recursion binds `rv`.
                                            eval_rule(
                                                algo,
                                                ctx,
                                                index,
                                                rule,
                                                used_mask,
                                                next_assign,
                                                deps,
                                                undecided_diff,
                                                free_idx,
                                                actions,
                                                seen_class_adds,
                                                seen_role_adds,
                                                seen_same_adds,
                                                seen_diff_adds,
                                                first_undecided_diff,
                                                stop_on_immediate,
                                            );
                                            deps.truncate(saved_deps_len);
                                            if *stop_on_immediate {
                                                return;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    return;
                }

                // Bind any free (head-only or dropped-owl:Thing) variables over
                // `N_I(O)` before evaluating head atoms.
                if free_idx < rule.free_vars.len() {
                    let var = rule.free_vars[free_idx];
                    if assign.is_bound(var) {
                        eval_rule(
                            algo,
                            ctx,
                            index,
                            rule,
                            used_mask,
                            assign,
                            deps,
                            undecided_diff,
                            free_idx + 1,
                            actions,
                            seen_class_adds,
                            seen_role_adds,
                            seen_same_adds,
                            seen_diff_adds,
                            first_undecided_diff,
                            stop_on_immediate,
                        );
                        return;
                    }
                    let saved_deps_len = deps.len();
                    for &(u, u_tp) in &index.bindable_nodes {
                        let mut next_assign = assign;
                        next_assign.set(var, u);
                        push_dep(deps, u_tp);
                        eval_rule(
                            algo,
                            ctx,
                            index,
                            rule,
                            used_mask,
                            next_assign,
                            deps,
                            undecided_diff,
                            free_idx + 1,
                            actions,
                            seen_class_adds,
                            seen_role_adds,
                            seen_same_adds,
                            seen_diff_adds,
                            first_undecided_diff,
                            stop_on_immediate,
                        );
                        deps.truncate(saved_deps_len);
                        if *stop_on_immediate {
                            return;
                        }
                    }
                    return;
                }

                // All body atoms matched! Check whether every head atom is
                // already satisfied on the current graph.
                if rule.head.is_empty() {
                    if let Some(pair) = undecided_diff {
                        if first_undecided_diff.is_none() {
                            *first_undecided_diff = Some(pair);
                        }
                        return;
                    }
                    let witness_node = index.live_nodes[0];
                    actions.push(PendingAction::Clash {
                        node: witness_node,
                        deps: deps.clone(),
                    });
                    *stop_on_immediate = true;
                    return;
                }

                let mut head_unsatisfied = false;
                let mut local_actions: SmallVec<[PendingAction; 2]> = SmallVec::new();
                for head_atom in &rule.head {
                    match *head_atom {
                        CompiledRuleAtom::Class { concept, term } => {
                            let Some((u, t_tp)) = assign.resolve(term, index) else {
                                return;
                            };
                            if label_concept_dep(ctx, u, concept, false).is_some() {
                                continue;
                            }
                            head_unsatisfied = true;
                            if undecided_diff.is_none() && seen_class_adds.insert((u, concept)) {
                                let mut d = deps.clone();
                                push_dep(&mut d, t_tp);
                                local_actions.push(PendingAction::AddClass {
                                    node: u,
                                    concept,
                                    deps: d,
                                });
                            }
                        }
                        CompiledRuleAtom::Role {
                            role,
                            source,
                            target,
                        } => {
                            let (Some((u, s_tp)), Some((v, t_tp))) = (
                                assign.resolve(source, index),
                                assign.resolve(target, index),
                            ) else {
                                return;
                            };
                            let v_id = ctx.process_context().node(v).individual_node_id();
                            let has_edge = {
                                // Check whether a direct link of `role` from `u`
                                // to `v` already exists.
                                let pc = ctx.process_context();
                                let mut it = pc.node_successor_role_iterator(u, v_id);
                                let mut found = false;
                                while it.has_next() {
                                    let e = it.next(true);
                                    if e.is_some() && pc.edge(e).get_link_role() == role {
                                        found = true;
                                        break;
                                    }
                                }
                                found
                            };
                            if has_edge {
                                continue;
                            }
                            head_unsatisfied = true;
                            if undecided_diff.is_none() && seen_role_adds.insert((u, role, v)) {
                                let mut d = deps.clone();
                                push_dep(&mut d, s_tp);
                                push_dep(&mut d, t_tp);
                                local_actions.push(PendingAction::AddRole {
                                    source: u,
                                    role,
                                    target: v,
                                    deps: d,
                                });
                            }
                        }
                        CompiledRuleAtom::Same { left, right } => {
                            let (Some((u, l_tp)), Some((v, r_tp))) = (
                                assign.resolve(left, index),
                                assign.resolve(right, index),
                            ) else {
                                return;
                            };
                            if u == v {
                                continue;
                            }
                            let Some(&(right_nom, right_nom_tp)) =
                                index.rep_nominals.get(&v).and_then(|list| list.first())
                            else {
                                return;
                            };
                            if label_concept_dep(ctx, u, right_nom, false).is_some() {
                                continue;
                            }
                            head_unsatisfied = true;
                            if undecided_diff.is_none() {
                                let key = if u.raw <= v.raw { (u, v) } else { (v, u) };
                                if seen_same_adds.insert(key) {
                                    let mut d = deps.clone();
                                    push_dep(&mut d, l_tp);
                                    push_dep(&mut d, r_tp);
                                    push_dep(&mut d, right_nom_tp);
                                    local_actions.push(PendingAction::MergeSame {
                                        left: u,
                                        right: v,
                                        right_nom,
                                        deps: d,
                                    });
                                }
                            }
                        }
                        CompiledRuleAtom::Diff { left, right } => {
                            let (Some((u, l_tp)), Some((v, r_tp))) = (
                                assign.resolve(left, index),
                                assign.resolve(right, index),
                            ) else {
                                return;
                            };
                            if u == v {
                                head_unsatisfied = true;
                                if undecided_diff.is_none() {
                                    let mut d = deps.clone();
                                    push_dep(&mut d, l_tp);
                                    push_dep(&mut d, r_tp);
                                    local_actions.push(PendingAction::Clash { node: u, deps: d });
                                    *stop_on_immediate = true;
                                }
                                break;
                            }
                            if node_distinct_deps(ctx, index, u, v).is_some() {
                                continue;
                            }
                            let (Some(&(left_nom, left_nom_tp)), Some(&(right_nom, right_nom_tp))) = (
                                index.rep_nominals.get(&u).and_then(|list| list.first()),
                                index.rep_nominals.get(&v).and_then(|list| list.first()),
                            ) else {
                                return;
                            };
                            head_unsatisfied = true;
                            if undecided_diff.is_none() {
                                let key = if u.raw <= v.raw { (u, v) } else { (v, u) };
                                if seen_diff_adds.insert(key) {
                                    let mut d = deps.clone();
                                    push_dep(&mut d, l_tp);
                                    push_dep(&mut d, r_tp);
                                    push_dep(&mut d, left_nom_tp);
                                    push_dep(&mut d, right_nom_tp);
                                    local_actions.push(PendingAction::AssertDiff {
                                        left: u,
                                        right: v,
                                        left_nom,
                                        right_nom,
                                        deps: d,
                                    });
                                }
                            }
                        }
                    }
                }

                if head_unsatisfied {
                    if let Some(pair) = undecided_diff {
                        if first_undecided_diff.is_none() {
                            *first_undecided_diff = Some(pair);
                        }
                    } else {
                        for action in local_actions {
                            let is_merge_or_clash = matches!(
                                action,
                                PendingAction::Clash { .. } | PendingAction::MergeSame { .. }
                            );
                            actions.push(action);
                            if is_merge_or_clash {
                                *stop_on_immediate = true;
                                break;
                            }
                        }
                    }
                }
            }

            eval_rule(
                self,
                calc_alg_context,
                &index,
                rule,
                used_mask,
                assign,
                &mut deps,
                None,
                0,
                &mut actions,
                &mut seen_class_adds,
                &mut seen_role_adds,
                &mut seen_same_adds,
                &mut seen_diff_adds,
                &mut first_undecided_diff,
                &mut stop_on_immediate,
            );
        }

        // Execute queued deterministic rule conclusions.
        if !actions.is_empty() {
            let mut any_fired = false;
            for action in actions {
                if calc_alg_context.has_pending_signal() {
                    return true;
                }
                match action {
                    PendingAction::Clash { mut node, deps } => {
                        let dep_tp = self.combine_native_rule_deps(&deps, calc_alg_context);
                        let top = calc_alg_context
                            .processing_data_box()
                            .ontology_top_concept();
                        self.add_concept_to_individual(
                            top,
                            true,
                            &mut node,
                            dep_tp,
                            true,
                            false,
                            calc_alg_context,
                        );
                        return true;
                    }
                    PendingAction::AddClass {
                        mut node,
                        concept,
                        deps,
                    } => {
                        if label_concept_dep(calc_alg_context, node, concept, false).is_some() {
                            continue;
                        }
                        let dep_tp = self.combine_native_rule_deps(&deps, calc_alg_context);
                        self.invalidate_native_nominal_backend_blocking(node, calc_alg_context);
                        self.add_concept_to_individual(
                            concept,
                            false,
                            &mut node,
                            dep_tp,
                            true,
                            false,
                            calc_alg_context,
                        );
                        if !calc_alg_context.has_pending_signal() {
                            self.add_individual_to_processing_queue(node, calc_alg_context);
                        }
                        any_fired = true;
                    }
                    PendingAction::AddRole {
                        source,
                        role,
                        target,
                        deps,
                    } => {
                        let dep_tp = self.combine_native_rule_deps(&deps, calc_alg_context);
                        if self.ht_install_rule_role_edge(
                            source,
                            role,
                            target,
                            dep_tp,
                            calc_alg_context,
                        ) {
                            any_fired = true;
                        }
                    }
                    PendingAction::MergeSame {
                        mut left,
                        right: _,
                        right_nom,
                        deps,
                    } => {
                        if label_concept_dep(calc_alg_context, left, right_nom, false).is_some() {
                            continue;
                        }
                        let dep_tp = self.combine_native_rule_deps(&deps, calc_alg_context);
                        self.invalidate_native_nominal_backend_blocking(left, calc_alg_context);
                        self.add_concept_to_individual(
                            right_nom,
                            false,
                            &mut left,
                            dep_tp,
                            true,
                            false,
                            calc_alg_context,
                        );
                        if !calc_alg_context.has_pending_signal() {
                            self.add_individual_to_processing_queue(left, calc_alg_context);
                        }
                        // Return immediately after a merge trigger so the next
                        // pass re-indexes merged representatives cleanly.
                        return true;
                    }
                    PendingAction::AssertDiff {
                        mut left,
                        mut right,
                        left_nom,
                        right_nom,
                        deps,
                    } => {
                        let dep_tp = self.combine_native_rule_deps(&deps, calc_alg_context);
                        if label_concept_dep(calc_alg_context, left, right_nom, true).is_none() {
                            self.invalidate_native_nominal_backend_blocking(left, calc_alg_context);
                            self.add_concept_to_individual(
                                right_nom,
                                true,
                                &mut left,
                                dep_tp,
                                true,
                                false,
                                calc_alg_context,
                            );
                            if !calc_alg_context.has_pending_signal() {
                                self.add_individual_to_processing_queue(left, calc_alg_context);
                            }
                            any_fired = true;
                        }
                        if !calc_alg_context.has_pending_signal()
                            && label_concept_dep(calc_alg_context, right, left_nom, true).is_none()
                        {
                            self.invalidate_native_nominal_backend_blocking(
                                right,
                                calc_alg_context,
                            );
                            self.add_concept_to_individual(
                                left_nom,
                                true,
                                &mut right,
                                dep_tp,
                                true,
                                false,
                                calc_alg_context,
                            );
                            if !calc_alg_context.has_pending_signal() {
                                self.add_individual_to_processing_queue(right, calc_alg_context);
                            }
                            any_fired = true;
                        }
                    }
                }
            }
            if any_fired || calc_alg_context.has_pending_signal() {
                return true;
            }
        }

        self.native_rule_last_scan_had_undecided_diff = first_undecided_diff.is_some();
        // No deterministic head ready: if an undecided `Diff(u, v)` guards an
        // unsatisfied head and branching is permitted, split on
        // `{nom(v)} ⊔ ¬{nom(v)}` at `u`.
        if allow_diff_branch {
            if let Some((u, v)) = first_undecided_diff {
                if let Some(&(nom_v, nom_v_tp)) =
                    index.rep_nominals.get(&v).and_then(|list| list.first())
                {
                    let u_tp = index
                        .bindable_dep
                        .get(&u)
                        .copied()
                        .unwrap_or(TrackPointId::NONE);
                    return self.open_native_rule_diff_branch(
                        u,
                        nom_v,
                        &[u_tp, nom_v_tp],
                        calc_alg_context,
                    );
                }
            }
        }
        false
    }
}
