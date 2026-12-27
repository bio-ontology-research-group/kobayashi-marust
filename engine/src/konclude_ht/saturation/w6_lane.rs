//! Lane mode 3 (`KM_SAT_W6=3`): the role-chain automaton part of a saturation
//! node is processed as one set.
//!
//! The ordinary rules treat an automaton state (AND) and an automaton
//! transition (ALL) one concept at a time: insert it, queue it, add every
//! operand to every linked predecessor, register it per role, add every
//! operand to the extension map of every successor. Here
//!
//! - inserting a state inserts everything the AND rule derives from it
//!   (`SatLane::closed`), so states need no rule application;
//! - a node with new members is queued once (`SatLane::marker`), and one
//!   `lane_step` handles all of them: per group of transitions with the same
//!   role and the same bookkeeping, the union of their operands
//!   (`SatLane::image_of`, memoised per shared subtree) goes along each link;
//! - the extension map of a successor holds the automaton part as one set,
//!   and that set is one key when the extension is resolved to a node;
//! - the critical-universal test compares sets.
//!
//! Every rule here is the union of the ordinary rule over the members of a
//! set, and the rules only add; the labels at the fixpoint are the same.
//! Operands outside the automaton family take the ordinary paths.

use super::super::completion::context::CalculationAlgorithmContextBase;
use super::super::model::substrate::Cint64;
use super::super::model::{ConceptId, NegLink};
use super::super::process::context::ProcessContext;
use super::super::process::sat_node::{
    IndividualSaturationProcessNode, IndividualSaturationProcessNodeStatusFlags,
};
use super::super::process::stubs::{
    CriticalSaturationConceptTypeQueuesId, ReapplyConceptSaturationLabelSetId,
};
use super::super::process::SatNodeId;
use super::satellites::{
    BackwardSaturationPropagationLinkId, ConceptSaturationDescriptorId,
    ConceptSaturationProcessLinkerId, RoleBackwardSaturationPropagationHashData,
    SaturationIndividualNodeExtensionResolveData, SaturationIndividualNodeExtensionResolveDataId,
    SaturationSuccessorAllConceptExtensionDataId,
};

impl super::algorithm::SaturationTaskHandleAlgorithm {
    /// Mode 3 relies on every operand being inserted as it is
    /// (`conf_force_all_concept_insertion`); otherwise mode 2 is used.
    pub(super) fn w6_effective_mode(&self) -> u8 {
        if self.w6_mode >= 3 && (!self.conf_force_all_concept_insertion || self.w4_bounce) {
            2
        } else {
            self.w6_mode
        }
    }

    pub(super) fn w6_init_steps(
        &mut self,
        family: &[(usize, ConceptId)],
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let (process_context, ontology) = calc_alg_context.process_context_mut_and_ontology();
        process_context.sat_lane_init_steps(ontology, family);
    }

    /// Adds a closed set (family concepts and ids of `SatLane::other_ops`) to
    /// a node: the counterpart of `add_concept_to_individual` for each member.
    pub(super) fn lane_add_set(
        &mut self,
        set: u32,
        node: SatNodeId,
        label_set: ReapplyConceptSaturationLabelSetId,
        update_copy_depended_individual: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let mut node = node;
        let (family, operands) = calc_alg_context.process_context().sat_lane_split(set);
        let (added, queue, ordinary) = if family == 0 {
            (0, false, Vec::new())
        } else {
            calc_alg_context
                .process_context_mut()
                .sat_label_lane_insert_set(label_set, family)
        };
        if added != 0 {
            if calc_alg_context
                .process_context()
                .reapply_con_sat_label_set(label_set)
                .has_modified_update_linkers()
            {
                let linker = calc_alg_context
                    .process_context()
                    .reapply_con_sat_label_set(label_set)
                    .get_modified_update_linker();
                self.process_modification_update_linkers(
                    &mut node,
                    label_set,
                    linker,
                    calc_alg_context,
                );
            }
            if queue {
                let marker = calc_alg_context
                    .process_context()
                    .sat_lane
                    .marker
                    .expect("lane mode 3 has a marker");
                let payload = self.create_concept_saturation_process_linker(calc_alg_context);
                let linker = ConceptSaturationProcessLinkerId::new(payload.raw);
                calc_alg_context
                    .process_context_mut()
                    .con_sat_proc_linker_mut(linker)
                    .init_concept_saturation_process_linker(marker);
                calc_alg_context
                    .process_context_mut()
                    .sat_node_add_concept_saturation_process_linker(node, linker);
                self.add_individual_to_processing_queue(&mut node, calc_alg_context);
            }
            if update_copy_depended_individual {
                let copies: Vec<SatNodeId> = calc_alg_context
                    .process_context()
                    .sat_node(node)
                    .depending_indi_node_linker
                    .iter()
                    .map(|link| link.target)
                    .collect();
                if !copies.is_empty() {
                    let other = calc_alg_context.process_context().sat_lane.sets.split_high(set).1;
                    let forwarded = calc_alg_context
                        .process_context_mut()
                        .sat_lane
                        .sets
                        .union(added, other);
                    for copy in copies {
                        let copy_label = calc_alg_context
                            .process_context()
                            .sat_node(copy)
                            .reapply_con_sat_label_set;
                        self.lane_add_set(forwarded, copy, copy_label, true, calc_alg_context);
                    }
                }
            }
        }
        for tag in ordinary {
            let descriptor = calc_alg_context.process_context().sat_lane.desc_by_tag[tag as usize];
            let concept = calc_alg_context
                .process_context()
                .con_sat_desc(descriptor)
                .get_concept();
            self.add_concept_to_individual(
                concept,
                false,
                &mut node,
                label_set,
                update_copy_depended_individual,
                calc_alg_context,
            );
        }
        for NegLink { target, negated } in operands {
            self.add_concept_filtered_to_individual_label_set(
                target,
                negated,
                &mut node,
                label_set,
                update_copy_depended_individual,
                calc_alg_context,
            );
        }
    }

    /// Adds the operands of the transitions in `set` to `target`.
    pub(super) fn lane_add_image(
        &mut self,
        set: u32,
        target: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let image = {
            let lane = &mut calc_alg_context.process_context_mut().sat_lane;
            lane.sets.image_of_table(set, &lane.image_of)
        };
        let label_set = calc_alg_context
            .process_context_mut()
            .sat_node_reapply_concept_saturation_label_set(target, true);
        self.lane_add_set(image, target, label_set, true, calc_alg_context);
    }

    /// The ALL rule (`apply_all_rule`) for every transition of the node that
    /// was added since the last step.
    pub(super) fn lane_step(
        &mut self,
        node: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let label_set = calc_alg_context
            .process_context()
            .sat_node(node)
            .reapply_con_sat_label_set;
        if label_set.is_none() {
            return;
        }
        let pending = calc_alg_context
            .process_context_mut()
            .sat_label_lane_take_pending(label_set);
        if pending == 0 {
            return;
        }
        calc_alg_context.process_context_mut().sat_lane.steps += 1;
        let groups = calc_alg_context.process_context_mut().sat_lane_groups(pending);
        if groups.is_empty() {
            return;
        }
        let mut node = node;
        let back_prop_hash = calc_alg_context
            .process_context_mut()
            .sat_node_role_backward_propagation_hash(node, true);
        let mut critical = 0u32;
        let mut unregistered = false;
        for (group, transitions) in groups {
            let role = group.role;
            // register: a link or a successor that appears later reads the
            // set of the role
            let old = calc_alg_context
                .process_context()
                .role_backward_sat_prop_hash(back_prop_hash)
                .role_back_prop_data_hash
                .get(&role)
                .map_or(0, |data| data.reapply_set);
            let new = calc_alg_context
                .process_context_mut()
                .sat_lane
                .sets
                .union(old, transitions);
            let mut link = {
                let data = calc_alg_context
                    .process_context_mut()
                    .role_backward_sat_prop_hash_mut(back_prop_hash)
                    .role_back_prop_data_hash
                    .entry(role)
                    .or_insert_with(RoleBackwardSaturationPropagationHashData::new);
                data.reapply_set = new;
                data.link_linker
            };
            while link != BackwardSaturationPropagationLinkId::NONE {
                let source = calc_alg_context
                    .process_context()
                    .backward_sat_prop_link(link)
                    .get_source_individual();
                self.lane_add_image(transitions, source, calc_alg_context);
                link = calc_alg_context
                    .process_context()
                    .backward_sat_prop_link(link)
                    .get_next();
            }
            if group.critical {
                let mut data = calc_alg_context
                    .process_context()
                    .role_backward_sat_prop_hash(back_prop_hash)
                    .role_back_prop_data_hash
                    .get(&role)
                    .cloned()
                    .unwrap_or_else(RoleBackwardSaturationPropagationHashData::new);
                self.add_all_concept_extension_processing_role(
                    role,
                    &mut data,
                    &mut node,
                    calc_alg_context,
                );
                calc_alg_context
                    .process_context_mut()
                    .role_backward_sat_prop_hash_mut(back_prop_hash)
                    .role_back_prop_data_hash
                    .insert(role, data);
                critical = calc_alg_context
                    .process_context_mut()
                    .sat_lane
                    .sets
                    .union(critical, transitions);
            }
            unregistered |= group.unregistered;
        }
        if critical != 0 {
            self.update_direct_adding_individual_status_flags(
                node,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGCRITICAL,
                calc_alg_context,
            );
            self.lane_add_critical_forall(critical, node, calc_alg_context);
        }
        if unregistered {
            self.update_direct_adding_individual_status_flags(
                node,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGUNREGISTEREDPROPAGATION,
                calc_alg_context,
            );
        }
    }

    /// `add_critical_concept_descriptor(.., CCT_FORALL, ..)` for every
    /// transition of the set.
    fn lane_add_critical_forall(
        &mut self,
        set: u32,
        node: SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if self.track_critical_concepts {
            self.has_critical_forall = true;
            for (group, _) in calc_alg_context.process_context_mut().sat_lane_groups(set) {
                if calc_alg_context.ontology_arenas().role(group.role).is_data_role() {
                    self.has_critical_data_forall = true;
                } else {
                    self.critical_forall_roles.insert(group.role);
                }
            }
        }
        if self.conf_add_critical_concepts_to_queues {
            let queues = calc_alg_context
                .process_context_mut()
                .sat_node_ext_critical_concept_type_queues(node, true);
            let (old, tested, queued) = {
                let queues = calc_alg_context
                    .process_context()
                    .critical_sat_concept_type_queues(queues);
                (queues.forall_lane, queues.forall_lane_tested, queues.is_process_node_queued())
            };
            let new = calc_alg_context.process_context_mut().sat_lane.sets.union(old, set);
            calc_alg_context
                .process_context_mut()
                .critical_sat_concept_type_queues_mut(queues)
                .forall_lane = new;
            if new != tested && !queued {
                let processing_queue =
                    calc_alg_context.saturation_critical_individual_node_processing_queue(true);
                let individual_id = calc_alg_context
                    .process_context()
                    .sat_node(node)
                    .get_individual_id();
                calc_alg_context
                    .process_context_mut()
                    .sat_critical_ind_node_proc_queue_mut(processing_queue)
                    .insert_process_individual(node, individual_id);
                calc_alg_context
                    .process_context_mut()
                    .critical_sat_concept_type_queues_mut(queues)
                    .set_process_node_queued(true);
            }
        }
        if self.conf_directly_critical_to_insufficient {
            self.update_direct_adding_individual_status_flags(
                node,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                calc_alg_context,
            );
            self.set_insufficient_node_occured(calc_alg_context);
        }
    }

    /// The critical-universal test (s09, section 1 of the critical concept
    /// check) for the transitions registered as a set.
    pub(super) fn lane_test_critical_forall(
        &mut self,
        node: &mut SatNodeId,
        queues: CriticalSaturationConceptTypeQueuesId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let (registered, tested) = {
            let queues = calc_alg_context
                .process_context()
                .critical_sat_concept_type_queues(queues);
            (queues.forall_lane, queues.forall_lane_tested)
        };
        if registered == tested {
            return;
        }
        let flags = calc_alg_context.process_context().sat_node(*node).indirect_status_flags;
        if flags.has_insufficient_flag() || flags.has_clashed_flag() {
            return;
        }
        let pending = calc_alg_context
            .process_context_mut()
            .sat_lane
            .sets
            .difference(registered, tested);
        if self.lane_critical_forall_insufficient(pending, node, calc_alg_context) {
            self.update_direct_adding_individual_status_flags(
                *node,
                IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                calc_alg_context,
            );
            if calc_alg_context
                .process_context()
                .sat_node(*node)
                .is_abox_individual_representation_node()
            {
                self.update_direct_adding_individual_status_flags(
                    *node,
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGPROPAGATIONINCOMPLETE,
                    calc_alg_context,
                );
            }
            self.set_insufficient_node_occured(calc_alg_context);
            self.insufficient_all_count += 1;
            return;
        }
        let tested = calc_alg_context.process_context_mut().sat_lane.sets.union(tested, pending);
        calc_alg_context
            .process_context_mut()
            .critical_sat_concept_type_queues_mut(queues)
            .forall_lane_tested = tested;
        // `add_critical_concept_for_dependent_nodes`
        let copies: Vec<SatNodeId> = calc_alg_context
            .process_context()
            .sat_node(*node)
            .get_copy_depending_individual_node_linker()
            .iter()
            .map(|link| link.target)
            .collect();
        for copy in copies {
            if !calc_alg_context
                .process_context()
                .sat_node(copy)
                .indirect_status_flags
                .has_flags_code(
                    IndividualSaturationProcessNodeStatusFlags::INDSATFLAGINSUFFICIENT,
                    false,
                )
            {
                self.lane_add_critical_forall(pending, copy, calc_alg_context);
            }
        }
    }

    /// Whether `is_critical_all_concept_descriptor_insufficient` holds for
    /// some transition of the set.
    fn lane_critical_forall_insufficient(
        &mut self,
        set: u32,
        node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context
            .process_context()
            .sat_node(*node)
            .has_substitute_individual_node()
        {
            return false;
        }
        let groups = calc_alg_context.process_context_mut().sat_lane_groups(set);
        if groups
            .iter()
            .any(|(group, _)| calc_alg_context.ontology_arenas().role(group.role).is_data_role())
        {
            return true;
        }
        self.collect_linked_successor_nodes(
            node,
            calc_alg_context,
            super::super::model::substrate::INVALID,
        );
        let linked = IndividualSaturationProcessNode::get_linked_role_successor_hash_in_context(
            calc_alg_context.process_context_mut(),
            *node,
            false,
        );
        if linked.is_none() {
            return false;
        }
        for (group, transitions) in groups {
            let successor_data = calc_alg_context
                .process_context()
                .linked_role_sat_succ_hash(linked)
                .role_succ_data_hash
                .get(&group.role)
                .copied()
                .filter(|data| data.is_some());
            let Some(successor_data) = successor_data else {
                continue;
            };
            let successors: Vec<(bool, SatNodeId)> = {
                let pc = calc_alg_context.process_context();
                pc.linked_role_sat_succ_data(successor_data)
                    .succ_node_data_map
                    .values()
                    .map(|data| pc.sat_succ_data(*data))
                    .filter(|data| data.active_count >= 1)
                    .map(|data| (data.value_nominal_connection, data.get_successor_individual_node()))
                    .collect()
            };
            if successors.is_empty() {
                continue;
            }
            let (family, operands) =
                calc_alg_context.process_context_mut().sat_lane_image(transitions);
            for (value_nominal_connection, successor) in successors {
                if value_nominal_connection {
                    return true;
                }
                let label = calc_alg_context
                    .process_context()
                    .sat_node(successor)
                    .reapply_con_sat_label_set;
                if label.is_none() {
                    return true;
                }
                let complete = operands.iter().all(|operand| {
                    Self::sat_label_set_contains_concept_get_negation(
                        label,
                        operand.target,
                        calc_alg_context,
                    ) == Some(operand.negated)
                }) && calc_alg_context
                    .process_context_mut()
                    .sat_lane_missing(label, family)
                    == 0;
                if !complete {
                    // The image also holds what the AND rule adds to the
                    // successor. The test asks for the operands alone: let
                    // it decide for each transition.
                    let descriptors: Vec<ConceptSaturationDescriptorId> = calc_alg_context
                        .process_context()
                        .sat_lane_set_descriptors(transitions);
                    if descriptors.into_iter().any(|descriptor| {
                        self.is_critical_all_concept_descriptor_insufficient(
                            descriptor,
                            node,
                            calc_alg_context,
                        )
                    }) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether the critical-universal test found this transition sufficient
    /// at `node` as a member of a set.
    pub(super) fn lane_critical_forall_tested(
        node: SatNodeId,
        con_des: ConceptSaturationDescriptorId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let pc: &ProcessContext = calc_alg_context.process_context();
        if pc.sat_lane.mode < 3 {
            return false;
        }
        let extension = pc.sat_node(node).indi_extension_data;
        if extension.is_none() {
            return false;
        }
        let queues = pc.indi_sat_node_ext_data(extension).critical_concept_type_queues;
        if queues.is_none() {
            return false;
        }
        let tested = pc.critical_sat_concept_type_queues(queues).forall_lane_tested;
        let tag: Cint64 = calc_alg_context
            .ontology_arenas()
            .concept(pc.con_sat_desc(con_des).get_concept())
            .get_concept_tag();
        tested != 0 && pc.sat_lane.family_desc(tag) == con_des && pc.sat_lane.sets.contains(tested, tag as u32)
    }

    /// `add_successor_extensions_all_concept` for every transition of the
    /// set. Returns whether the extension has unresolved additions.
    pub(super) fn lane_extend_successor(
        &mut self,
        set: u32,
        extension: SaturationSuccessorAllConceptExtensionDataId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if set == 0 {
            return false;
        }
        let (family, operands) = calc_alg_context.process_context_mut().sat_lane_image(set);
        let map = calc_alg_context
            .process_context()
            .sat_successor_all_concept_ext_data(extension)
            .get_successor_concept_extension_map();
        let mut modified = false;
        for operand in operands {
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(operand.target)
                .get_concept_tag();
            modified |= calc_alg_context
                .process_context_mut()
                .sat_successor_concept_extension_map_mut(map)
                .add_extension_concept(operand.target, operand.negated, tag);
        }
        let old = calc_alg_context
            .process_context()
            .sat_successor_concept_extension_map(map)
            .lane_set;
        let new = calc_alg_context.process_context_mut().sat_lane.sets.union(old, family);
        if new != old {
            calc_alg_context
                .process_context_mut()
                .sat_successor_concept_extension_map_mut(map)
                .lane_set = new;
            modified = true;
        }
        if modified {
            calc_alg_context
                .process_context_mut()
                .sat_successor_all_concept_ext_data_mut(extension)
                .concepts_updated_flag = true;
        }
        calc_alg_context
            .process_context()
            .sat_successor_all_concept_ext_data(extension)
            .concepts_updated_flag
    }

    /// `get_resolved_individual_node_extension` for the automaton part of an
    /// extension: the members that the node to copy lacks are one key.
    pub(super) fn lane_resolve_extension(
        &mut self,
        resolve_data: SaturationIndividualNodeExtensionResolveDataId,
        set: u32,
        copy_node: &mut SatNodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> SaturationIndividualNodeExtensionResolveDataId {
        let mut key = set;
        if copy_node.is_some() {
            if calc_alg_context
                .process_context()
                .sat_node(*copy_node)
                .direct_status_flags
                .has_clashed_flag()
            {
                return resolve_data;
            }
            let label = calc_alg_context
                .process_context_mut()
                .sat_node_reapply_concept_saturation_label_set(*copy_node, false);
            if label.is_some() {
                key = calc_alg_context.process_context_mut().sat_lane_missing(label, set);
            }
        }
        if key == 0 {
            return resolve_data;
        }
        let hash = calc_alg_context
            .process_context_mut()
            .sat_extension_resolve_hash(resolve_data, true);
        let found = calc_alg_context
            .process_context()
            .sat_indi_node_ext_resolve_hash(hash)
            .lane_resolve_hash
            .as_ref()
            .and_then(|children| children.get(&key).copied());
        let child = if let Some(child) = found {
            child
        } else {
            let id = calc_alg_context
                .next_saturation_resolved_successor_extension_individual_node_id(true);
            let mut data = SaturationIndividualNodeExtensionResolveData::new();
            data.init_extension_resolve_data_for_id(id);
            let child = calc_alg_context
                .process_context_mut()
                .alloc_sat_indi_node_ext_resolve_data(data);
            calc_alg_context
                .process_context_mut()
                .sat_indi_node_ext_resolve_hash_mut(hash)
                .lane_resolve_hash
                .get_or_insert_with(Default::default)
                .insert(key, child);
            child
        };
        if calc_alg_context
            .process_context()
            .sat_indi_node_ext_resolve_data(child)
            .has_processing_individual_node()
        {
            *copy_node = calc_alg_context
                .process_context()
                .sat_indi_node_ext_resolve_data(child)
                .get_processing_individual_node();
        }
        child
    }
}
