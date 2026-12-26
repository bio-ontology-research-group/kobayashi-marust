//! `completion::u36` — Generic helpers / accessors / label tests family, batch
//! (port unit #36 of 36 — the LAST completion unit).
//!
//! Faithful port of the 19 methods the manifest (`01-completion-methods.md`,
//! "Unit 36") groups under the individual-node localisation accessors + the
//! concept-adding helpers + the concept-descriptor pool of Konclude
//! `Source/Reasoner/Kernel/Algorithm/CCalculationTableauCompletionTaskHandleAlgorithm.cpp`.
//! cpp source line ranges (1-based) are noted on each item.
//!
//! Methods (cpp order):
//!   * `getUpToDateIndividual(cint64 indiID,…)`                  [22506–22583]
//!   * `getPropagationSteeringController`                        [25707–25723]
//!   * `getLocalizedIndividual(cint64 indiID,…)`                 [26412–26414]
//!   * `getLocalizedIndividual(CIndividualProcessNode*,bool,…)`  [26416–26444]
//!   * `getSuccessorIndividual`                                  [26446–26461]
//!   * `getLocalizedSuccessorIndividual`                         [26464–26477]
//!   * `getAncestorIndividual`                                   [26480–26488]
//!   * `addConceptToIndividual`                                  [26725–26753]
//!   * `addConceptToIndividualReturnConceptDescriptor`           [26757–26782]
//!   * `setIndividualNodeAncestorConnectionModified`            [26786–26788]
//!   * `setIndividualNodeConceptLabelSetModified`               [26790–26796]
//!   * `isIndividualNodeConceptLabelSetModified`                [26800–26802]
//!   * `createConceptDescriptor`                                 [26809–26817]
//!   * `releaseConceptDescriptor`                               [26820–26824]
//!   * `addConceptsToIndividual(CSortedNegLinker<CConcept*>*,…)` [26829–26869]
//!   * `insertConceptsToIndividualConceptSet`                   [26925–27021]
//!   * `addConceptsToIndividual(CConceptAssertionLinker*,…)`     [27026–27064]
//!   * `addConceptsToIndividual(CXNegLinker<CConcept*>*,…)`      [27068–27106]
//!   * `addConceptsToIndividual(CXSortedNegLinker<CConcept*>*,…)`[27110–27148]
//!
//! KONCLUDE-PORT-NOTE[ownership]: each method is a member of
//! `CCalculationTableauCompletionTaskHandleAlgorithm`, so it becomes `&mut self`
//! plus the threaded per-thread context `calc_alg_context: &mut
//! CalculationAlgorithmContextBase`. C++ `CIndividualProcessNode*&` in/out
//! pointer-references become `&mut NodeId`; a plain `CIndividualProcessNode*`
//! value parameter becomes `NodeId`; `CConcept*` → `ConceptId` (resolved against
//! `calc_alg_context.ontology_arenas()`); `CIndividualLinkEdge*` → `EdgeId`;
//! `CConceptDescriptor*` → `ConDescId`; `CDependencyTrackPoint*` → `TrackPointId`.
//! The per-test arenas are reached through the context as
//! `calc_alg_context.process_context()` / `_mut()`, the databox as
//! `calc_alg_context.processing_data_box{,_mut}()`.
//!
//! KONCLUDE-PORT-NOTE[overload]: C++ overloads the same name on parameter type;
//! Rust cannot, so the port disambiguates by an explicit suffix while keeping the
//! C++ name as the anchor in each doc-comment:
//!   * `getUpToDateIndividual(cint64)`  → `get_up_to_date_individual_by_id`
//!     (the `CIndividualProcessNode*` overload, cpp 22485, is a sibling of another
//!     unit: `get_up_to_date_individual(node, ctx)`);
//!   * `getLocalizedIndividual(cint64)` → `get_localized_individual_by_id`;
//!   * `getLocalizedIndividual(node,bool)` → `get_localized_individual`;
//!   * the four `addConceptsToIndividual` linker overloads collapse to the same
//!     port representation `&[NegLink<ConceptId>]` (every Konclude concept-linker
//!     chain — `CSortedNegLinker`/`CConceptAssertionLinker`/`CXNegLinker`/
//!     `CXSortedNegLinker` — exposes `getData()`/`isNegated()`/`getNext()`, so
//!     they flatten to one slice, the u06/u14 convention) and are distinguished by
//!     the `…_from_*_linker` suffix. The primary `CSortedNegLinker` overload keeps
//!     the bare name `add_concepts_to_individual` (the name the existing u08/u34
//!     call sites use).
//!
//! Deferral landscape. Two leaf subsystems gate the localisation accessors:
//!   * the LOCALISATION tag protocol — `CIndividualProcessNode::isLocalizationTagUpToDate`
//!     / `CIndividualLinkEdge::isLocalizationTagUpToDate` /
//!     `…->getOppositeIndividual(indi)` / `…->getOppositeIndividualID(indi)` and the
//!     `CProcessTagger::getCurrentLocalizationTag` reader are NOT yet ported (the
//!     edge accessors + the tagger stub have no methods); and
//!   * the databox `getIndividualProcessNodeVector()` / `getIndividualVector()`
//!     trackers + their `getData()/setLocalData()` are process-layer stubs (no
//!     arena lookup yet).
//! So `getSuccessorIndividual`, `getLocalizedSuccessorIndividual`,
//! `getLocalizedIndividual(node,bool)` and `getUpToDateIndividual(cint64)` are kept
//! `// PORT-PENDING` with the faithful structural transcription + the C++ default
//! return; `getAncestorIndividual` and `getLocalizedIndividual(cint64)` ARE live
//! (pure delegation onto the in-unit siblings).
//!
//! The concept-adding helpers ARE substrate-portable in their decisive control
//! flow (the create-descriptor / insert / not-contained / release loop), calling
//! the in-unit siblings (`create_concept_descriptor`, `release_concept_descriptor`,
//! `insert_concepts_to_individual_concept_set`, `set_individual_node_concept_label_set_modified`)
//! and the cross-unit siblings (`add_blocking_core_concept`,
//! `add_concept_preprocessed_to_processing_queue`, `apply_reapply_queue_concepts`)
//! via `self.x(...)`; only the genuine leaves stay deferred: `STATINC` (W3-DEFER[macro]),
//! the `CConceptDescriptor::initConceptDescriptor` derived init (W2 descriptor
//! method — set the public fields directly), and the
//! `throw CCalculationClashProcessingException` channel
//! (W3-DEFER[exceptions], not yet established at this layer). Logic is documented,
//! never silently dropped.

#![allow(dead_code)]
#![allow(unused_variables)]

use crate::fxhash::FxHashSet as HashSet;

use super::super::model::individual::{ReverseRoleAssertion, RoleAssertion};
use super::super::model::substrate::{Cint64, Id, NegLink, INVALID};
use super::super::model::op::{CCF_ATLEAST, CCF_ATMOST};
use super::super::model::{ConceptId, IndividualId, RoleId};
use super::super::process::descriptor::ClashDescriptor;
use super::super::process::marker_hash::MarkerIndividualNodeHash;
use super::super::process::node::{IndividualProcessNode, IndividualType};
use super::super::process::reapply_sat::CondensedReapplyQueueIterator;
use super::super::process::satellites::ReapplyConceptLabelSet;
use super::super::process::{ConDescId, EdgeId, LabelSetId, NodeId, TrackPointId};
use super::context::CalculationAlgorithmContextBase;

/// KONCLUDE-PORT-NOTE[api]: `CAnsweringPropagationSteeringController*` is a Task /
/// answerer-message subsystem class (W6) — until it lands the steering controller
/// is an opaque `Cint64` handle (`INVALID` == `nullptr`).
type PropagationSteeringController = Cint64;

impl super::algorithm::CompletionTaskHandleAlgorithm {
    pub(crate) fn native_nominal_tag_for_node(
        &self,
        node: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<Cint64> {
        if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
            return None;
        }
        let individual = calc_alg_context
            .process_context()
            .node(node)
            .nominal_individual();
        if individual.is_none()
            || individual.index() >= calc_alg_context.ontology_arenas().individual_count() as usize
        {
            return None;
        }
        Some(
            calc_alg_context
                .ontology_arenas()
                .individual(individual)
                .get_individual_id(),
        )
    }

    // =======================================================================
    // Typed `mBackendCacheHandler` accessors for the native-ABox association.
    //
    // The generic representative-memory cache (`CBackendRepresentativeMemory*`)
    // is not ported; the bridge installs one immutable
    // `NativeNominalBackendReplay` per ontology individual instead. These four
    // methods are the exact typed counterparts of the four backend-cache-handler
    // queries that the neighbour-expansion family issues, so u20/u24/u27 can run
    // their faithful Konclude control flow against real data. The association
    // HANDLE is the nominal individual tag (Konclude's
    // `CBackendRepresentativeMemoryCacheIndividualAssociationData*`).
    // =======================================================================

    /// Typed `mBackendCacheHandler->getIndividualAssociationData(indiID, ctx)`:
    /// the nominal tag of `node` iff a replay association is installed for it.
    pub(crate) fn native_association_tag(
        &self,
        node: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Option<Cint64> {
        let tag = self.native_nominal_tag_for_node(node, calc_alg_context)?;
        self.native_nominal_backend_replay
            .get(&tag)
            .filter(|replay| replay.association_present)
            .map(|_| tag)
    }

    /// Typed `mBackendCacheHandler->hasConceptInAssociatedFullConceptSetLabel(
    /// assocData, FULL_CONCEPT_SET_LABEL, concept, negation, deterministic, ctx)`.
    ///
    /// The trailing C++ flag selects the label PARTITION, not "at least
    /// deterministic": `canExpandDirectlyInfluencedNeighbourWithPropagation`
    /// queries `true` and then, for a non-deterministic expansion, `false`, which
    /// is only meaningful if the two searches address the deterministic and the
    /// non-deterministic cache values respectively. The typed cache value carries
    /// that bit explicitly, so the test is exact membership of the triple.
    pub(crate) fn native_has_concept_in_full_concept_set_label(
        &self,
        assoc_tag: Cint64,
        concept: ConceptId,
        negated: bool,
        deterministic: bool,
    ) -> bool {
        self.native_nominal_backend_replay
            .get(&assoc_tag)
            .is_some_and(|replay| {
                replay
                    .cached_concept_values
                    .binary_search_by_key(
                        &(concept.raw, negated, deterministic),
                        |(cached_concept, cached_negated, cached_deterministic)| {
                            (cached_concept.raw, *cached_negated, *cached_deterministic)
                        },
                    )
                    .is_ok()
            })
    }

    /// Typed `mBackendCacheHandler->hasRoleInAssociatedCompinationRoleSetLabel(
    /// assocData, {DETERMINISTIC,NONDETERMINISTIC}_COMBINED_NEIGHBOUR_INSTANTIATED_ROLE_SET_LABEL,
    /// role, inversed)` (spelled `…CombinedNeigbourRoleSetLabel` at the sibling
    /// call site — the same predicate).
    ///
    /// The two combined labels are the determinism partition of the per-neighbour
    /// role sets, so the typed test scans the cached neighbour-role values for a
    /// matching `(role, inversed, deterministic)` triple.
    pub(crate) fn native_has_role_in_combined_neighbour_role_set_label(
        &self,
        assoc_tag: Cint64,
        role: RoleId,
        deterministic: bool,
        inversed: bool,
    ) -> bool {
        self.native_nominal_backend_replay
            .get(&assoc_tag)
            .is_some_and(|replay| {
                replay.cached_neighbour_roles.iter().any(
                    |&(_, cached_role, cached_inversed, cached_deterministic)| {
                        cached_role == role
                            && cached_inversed == inversed
                            && cached_deterministic == deterministic
                    },
                )
            })
    }

    /// Typed `mBackendCacheHandler->visitNeighbourArrayIdsForRole` followed by
    /// `visitNeighbourIndividualIdsForNeighbourArrayIdFromCursor`.
    ///
    /// The typed association stores one neighbour-role-set label per neighbour, so
    /// a role's neighbour array IS its neighbour list and no cursor is needed; the
    /// per-neighbour `isNeighbourPossiblyInfluenced()` bit on the localized
    /// backend-sync data still supplies Konclude's re-visit suppression.
    /// Non-inversed values only: an inversed cached value is the neighbour's
    /// outgoing edge, expanded from the neighbour's own association.
    pub(crate) fn native_neighbour_ids_for_role(
        &self,
        assoc_tag: Cint64,
        role: RoleId,
    ) -> Vec<(Cint64, bool)> {
        let Some(replay) = self.native_nominal_backend_replay.get(&assoc_tag) else {
            return Vec::new();
        };
        // One entry per neighbour. A neighbour that carries the role both
        // deterministically and non-deterministically is reported deterministic:
        // that is the value the replay may install on the base dependency.
        let mut neighbours: Vec<(Cint64, bool)> = Vec::new();
        for &(neighbour, cached_role, inversed, deterministic) in &replay.cached_neighbour_roles {
            if cached_role != role || inversed {
                continue;
            }
            match neighbours
                .iter_mut()
                .find(|(existing, _)| *existing == neighbour)
            {
                Some(entry) => entry.1 |= deterministic,
                None => neighbours.push((neighbour, deterministic)),
            }
        }
        neighbours
    }

    /// Typed `mBackendCacheHandler->getIndividualAssociationData(neighbourIndiId, …)`
    /// as an opaque handle: the individual tag itself when an association is
    /// installed, `INVALID` (the C++ `nullptr`) otherwise.
    pub(crate) fn native_association_handle_for_individual(
        &self,
        individual_tag: Cint64,
    ) -> Cint64 {
        if self
            .native_nominal_backend_replay
            .get(&individual_tag)
            .is_some_and(|replay| replay.association_present)
        {
            individual_tag
        } else {
            INVALID
        }
    }

    /// Typed `assocData->getNeighbourRoleSetHash()->getNeighbourRoleSetLabel(
    /// neighbourNodeId)`: the `(role, deterministic)` values of one neighbour's
    /// role-set label, non-inversed only.
    pub(crate) fn native_neighbour_role_set_label_roles(
        &self,
        assoc_tag: Cint64,
        neighbour_tag: Cint64,
    ) -> Vec<(RoleId, bool)> {
        let Some(replay) = self.native_nominal_backend_replay.get(&assoc_tag) else {
            return Vec::new();
        };
        replay
            .cached_neighbour_roles
            .iter()
            .filter(|(cached_neighbour, _, inversed, _)| {
                *cached_neighbour == neighbour_tag && !*inversed
            })
            .map(|(_, role, _, deterministic)| (*role, *deterministic))
            .collect()
    }

    /// Is `role(indiNode, neighbourTag)` one of `indi_node`'s ASSERTED ABox role
    /// assertions?
    ///
    /// The typed representative association marks a neighbour-role value
    /// NON-deterministic whenever either endpoint was merged non-deterministically
    /// (`bridge::native_completion_role_metadata`'s
    /// `edge_deterministic = source_merge_deterministic && target_merge_deterministic`).
    /// That says nothing about the edge itself: an ABox role assertion holds in
    /// EVERY model, so its cache marking cannot make it branch-dependent. The raw
    /// replay fallback (`materialize_native_role_assertion_vectors`) installs
    /// exactly this edge from exactly this chain on the task's base dependency, so
    /// the cache-backed route may install it there too.
    ///
    /// Used to keep the per-neighbour decline of the selective expansion (u27) from
    /// degenerating into a per-NODE cache loss.
    pub(crate) fn native_asserted_role_edge(
        &self,
        indi_node: NodeId,
        role: RoleId,
        neighbour_tag: Cint64,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if indi_node.is_none()
            || indi_node.index() >= calc_alg_context.process_context().node_count()
            || role.is_none()
        {
            return false;
        }
        let onto = calc_alg_context.ontology_arenas();
        let role_implies = |asserted_role: RoleId, target_negated: bool| -> bool {
            if asserted_role.is_none() || asserted_role.index() >= onto.role_count() as usize {
                return false;
            }
            (!target_negated && asserted_role == role)
                || onto
                    .role(asserted_role)
                    .get_indirect_super_role_list()
                    .iter()
                    .any(|link| link.target == role && link.negated == target_negated)
        };
        let node_ref = calc_alg_context.process_context().node(indi_node);
        let asserted_on_node = node_ref.assertion_role_assertions().iter().any(|assertion| {
            assertion.individual.is_some()
                && assertion.individual.index() < onto.individual_count() as usize
                && onto
                    .individual(assertion.individual)
                    .get_individual_id()
                    == neighbour_tag
                && role_implies(assertion.role, false)
        }) || node_ref
            .reverse_assertion_role_assertions()
            .iter()
            .any(|assertion| {
                assertion.individual.is_some()
                    && assertion.individual.index() < onto.individual_count() as usize
                    && onto
                        .individual(assertion.individual)
                        .get_individual_id()
                        == neighbour_tag
                    && role_implies(assertion.role, true)
            });
        if asserted_on_node {
            return true;
        }
        // A lazily materialized node copies the same chain, but the bridge's typed
        // replay journal is the authoritative record when
        // `direct_native_role_assertions` owns the edges.
        self.native_nominal_tag_for_node(indi_node, calc_alg_context)
            .and_then(|tag| self.native_nominal_backend_replay.get(&tag))
            .is_some_and(|replay| {
                replay
                    .role_assertions
                    .iter()
                    .any(|&(asserted_role, target)| {
                        target == neighbour_tag && role_implies(asserted_role, false)
                    })
            })
    }

    /// May a NON-deterministic cached neighbour-role value be installed on the
    /// task's base dependency?
    ///
    /// Only when the edge is an asserted ABox role assertion — see
    /// `native_asserted_role_edge`. A merely DERIVED non-deterministic value
    /// is not entailed and the raw replay fallback would not install it either
    /// (`materialize_native_role_assertion_vectors` replays the assertion chains
    /// only), so skipping it installs exactly the same edge set while keeping the
    /// node's association block.
    pub(crate) fn native_cached_role_value_installable(
        &self,
        indi_node: NodeId,
        role: RoleId,
        neighbour_tag: Cint64,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        self.conf_native_selective_neighbour_per_value_decline
            && self.native_asserted_role_edge(indi_node, role, neighbour_tag, calc_alg_context)
    }

    /// `assocData->isCompletelyPropagated()` on the typed association.
    pub(crate) fn native_association_completely_propagated(&self, assoc_tag: Cint64) -> bool {
        self.native_nominal_backend_replay
            .get(&assoc_tag)
            .is_some_and(|replay| replay.completely_propagated)
    }

    /// The `nonDeterministicConsequencesMissingExpansion` test of
    /// `initializeNeighbourExpansionWithPropagation` (cpp 25620–25626): the
    /// neighbour's FULL_CONCEPT_SET label must carry a cardinality extension
    /// (`CARDINALITY_HASH`) or a non-deterministic element.
    pub(crate) fn native_label_has_nondeterministic_consequences(&self, assoc_tag: Cint64) -> bool {
        self.native_nominal_backend_replay
            .get(&assoc_tag)
            .is_some_and(|replay| {
                !replay.cached_at_most_cardinalities.is_empty()
                    || !replay.cached_existential_max_cardinalities.is_empty()
                    || replay
                        .cached_concept_values
                        .iter()
                        .any(|(_, _, deterministic)| !*deterministic)
            })
    }

    fn native_cached_neighbour_role_matches(
        &self,
        node: NodeId,
        neighbour_tag: Cint64,
        role: RoleId,
        inversed: bool,
        deterministic: bool,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        let Some(tag) = self.native_nominal_tag_for_node(node, calc_alg_context) else {
            return false;
        };
        self.native_nominal_backend_replay
            .get(&tag)
            .filter(|replay| replay.neighbour_expansion_blocking_candidate)
            .is_some_and(|replay| {
                replay
                    .cached_neighbour_roles
                    .binary_search_by_key(
                        &(neighbour_tag, role.raw, inversed, deterministic),
                        |(cached_neighbour, cached_role, cached_inversed, cached_deterministic)| {
                            (
                                *cached_neighbour,
                                cached_role.raw,
                                *cached_inversed,
                                *cached_deterministic,
                            )
                        },
                    )
                    .is_ok()
            })
    }

    /// Materialize the value-backed forward and reverse assertion chains that
    /// `getUpToDateIndividual` copied from the ontology individual. The two
    /// initialized bits are set before recursive named-neighbour loading so a
    /// cyclic ABox cannot recursively replay the same assertion.
    pub(crate) fn materialize_native_role_assertion_vectors(
        &mut self,
        node: NodeId,
        dependency_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
            return false;
        }
        let (
            role_assertions_initialized,
            reverse_role_assertions_initialized,
            role_assertions,
            reverse_role_assertions,
            own_tag,
        ): (
            bool,
            bool,
            Vec<RoleAssertion>,
            Vec<ReverseRoleAssertion>,
            Cint64,
        ) = {
            let process_context = calc_alg_context.process_context();
            let node_ref = process_context.node(node);
            let Some(own_tag) = self.native_nominal_tag_for_node(node, calc_alg_context) else {
                return false;
            };
            (
                node_ref.has_role_assertions_initialized(),
                node_ref.has_reverse_role_assertions_initialized(),
                node_ref.assertion_role_assertions().to_vec(),
                node_ref.reverse_assertion_role_assertions().to_vec(),
                own_tag,
            )
        };
        if role_assertions_initialized && reverse_role_assertions_initialized {
            return true;
        }
        calc_alg_context
            .process_context_mut()
            .node_mut(node)
            .set_role_assertions_initialized(true)
            .set_reverse_role_assertions_initialized(true);

        if !role_assertions_initialized {
            for assertion in role_assertions {
                if assertion.individual.is_none()
                    || assertion.individual.index()
                        >= calc_alg_context.ontology_arenas().individual_count() as usize
                {
                    return false;
                }
                let target_tag = calc_alg_context
                    .ontology_arenas()
                    .individual(assertion.individual)
                    .get_individual_id();
                if !self.install_native_role_assertion_edge(
                    node,
                    assertion.role,
                    target_tag,
                    dependency_track_point,
                    calc_alg_context,
                ) {
                    return false;
                }
                if calc_alg_context.has_pending_signal() {
                    return true;
                }
            }
        }
        if !reverse_role_assertions_initialized {
            for assertion in reverse_role_assertions {
                if assertion.individual.is_none()
                    || assertion.individual.index()
                        >= calc_alg_context.ontology_arenas().individual_count() as usize
                {
                    return false;
                }
                let source_tag = calc_alg_context
                    .ontology_arenas()
                    .individual(assertion.individual)
                    .get_individual_id();
                let source = self.get_up_to_date_individual_by_id(-source_tag, calc_alg_context);
                if source.is_none()
                    || !self.install_native_role_assertion_edge(
                        source,
                        assertion.role,
                        own_tag,
                        dependency_track_point,
                        calc_alg_context,
                    )
                {
                    return false;
                }
                if calc_alg_context.has_pending_signal() {
                    return true;
                }
            }
        }
        true
    }

    /// True iff `node` is a native nominal with a backend replay association
    /// whose raw forward or reverse ABox role assertions have not all been
    /// materialized into the completion graph yet.
    pub(crate) fn has_unmaterialized_native_role_assertions(
        &self,
        node: NodeId,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> bool {
        if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
            return false;
        }
        if self.native_association_tag(node, calc_alg_context).is_none() {
            return false;
        }
        let n = calc_alg_context.process_context().node(node);
        (!n.has_role_assertions_initialized() && !n.assertion_role_assertions().is_empty())
            || (!n.has_reverse_role_assertions_initialized()
                && !n.reverse_assertion_role_assertions().is_empty())
    }

    /// Decline backend neighbour-expansion blocking on `node` and materialize
    /// its raw forward and reverse ABox role assertions before an edge-level
    /// conflict check (disjoint/asymmetric/negation role links) inspects
    /// `successor_role_hash`. No-op when all native assertions of `node` are
    /// already materialized or when `node` carries no backend replay entry.
    pub(crate) fn ensure_native_role_assertions_materialized(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if !self.has_unmaterialized_native_role_assertions(node, calc_alg_context) {
            return;
        }
        let native_blocking_flags = IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED
            | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED;
        calc_alg_context
            .process_context_mut()
            .node_mut(node)
            .clear_processing_restriction_flags(native_blocking_flags);
        calc_alg_context
            .process_context_mut()
            .node_mut(node)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDFULLEXPANSION
                    | IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
            );
        let dependency_track_point = {
            let point = calc_alg_context
                .process_context()
                .node(node)
                .dependency_track_point();
            if point.is_some() {
                point
            } else {
                calc_alg_context.get_or_create_base_dependency_track_point()
            }
        };
        if !self.materialize_native_role_assertion_vectors(
            node,
            dependency_track_point,
            calc_alg_context,
        ) {
            calc_alg_context.raise_stop(false);
        }
    }

    /// Schedule Konclude's backend-synchronisation retest without consuming
    /// either raw assertion linker. The retest decides whether the change is
    /// neighbour/cardinality critical and expands only the affected cached
    /// neighbours. Eagerly clearing these flags here would turn one local
    /// concept change into recursive materialisation of the whole ABox.
    pub(crate) fn invalidate_native_nominal_backend_blocking(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let Some(tag) = self.native_nominal_tag_for_node(node, calc_alg_context) else {
            return false;
        };
        if !self.native_nominal_backend_replay.contains_key(&tag) {
            return false;
        }
        let native_blocking_flags = IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED;
        if !calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(native_blocking_flags)
        {
            // Its own links are loaded, but a named neighbour may count this
            // node by a restriction whose other links are still in the record.
            if !self.shared_label_counting_neighbours(tag, calc_alg_context).is_empty() {
                self.add_individual_to_backend_synchronisation_retest_queue(node, calc_alg_context);
            }
            return false;
        }
        if !calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
            )
        {
            calc_alg_context
                .process_context_mut()
                .node_mut(node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
                );
        }
        self.add_individual_to_backend_synchronisation_retest_queue(node, calc_alg_context);
        true
    }

    /// Schedule the backend-synchronisation retest of `node` after the
    /// node itself created successor links (∃, ≥ and new-nominal steps).
    ///
    /// The cardinality test of that retest
    /// (`test_individual_node_backend_cache_expansion_blocking_critical_cardinality`)
    /// adds the materialized links of a role to the neighbours the cached
    /// association still holds, and releases the neighbour-expansion block when
    /// the sum exceeds an at-most bound of the node. It runs only when the node is
    /// marked directly modified. Merges and new concepts mark the node, but the
    /// node's own new successors did not, so a nominal whose cached ABox edge
    /// (e.g. `r(a, a)`) and a new `r`-link together violate `≤1 r` kept its block:
    /// the at-most rule saw only the new link and never merged it with the cached
    /// neighbour (`results/benchmarks/2026-12-02-v1.9.0-rerun/km-issues/
    /// nominal-inverse-functional-miss`, missed `C ⊑ A`, `C ⊑ D`). The retest only
    /// re-evaluates the block; it releases it only when a bound is at risk.
    pub(crate) fn retest_native_nominal_after_new_links(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
            return;
        }
        if !calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION,
            )
        {
            return;
        }
        self.invalidate_native_nominal_backend_blocking(node, calc_alg_context);
    }

    /// Konclude's FULL_CONCEPT_SET synchronization check for the typed native
    /// representative replay. Every current descriptor except the positive own
    /// nominal must occur in the cached label with the same determinism bit.
    fn native_replay_concepts_synchronized(
        &mut self,
        node: NodeId,
        replay: &super::algorithm::NativeNominalBackendReplay,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let label = calc_alg_context
            .process_context()
            .node(node)
            .reapply_con_label_set;
        if label.is_none() {
            return false;
        }
        let mut descriptor = calc_alg_context
            .process_context()
            .label_set(label)
            .get_adding_sorted_concept_description_linker();
        let mut walked = 0usize;
        while descriptor.is_some() {
            if descriptor.index() >= calc_alg_context.process_context().con_desc_count()
                || walked > calc_alg_context.process_context().con_desc_count()
            {
                return false;
            }
            let (concept, negated, dependency_track_point, next) = {
                let descriptor_ref = calc_alg_context.process_context().con_desc(descriptor);
                (
                    descriptor_ref.get_concept(),
                    descriptor_ref.is_negated(),
                    descriptor_ref.get_dependency_track_point(),
                    descriptor_ref.get_next_concept_descriptor(),
                )
            };
            if concept != replay.own_nominal_concept || negated {
                let deterministic =
                    !self.has_nondeterministic_dependency(dependency_track_point, calc_alg_context);
                if replay
                    .cached_concept_values
                    .binary_search_by_key(&(concept.raw, negated, deterministic), |value| {
                        (value.0.raw, value.1, value.2)
                    })
                    .is_err()
                {
                    return false;
                }
            }
            descriptor = next;
            walked += 1;
        }
        true
    }

    pub(crate) fn native_cardinality_critical_roles(
        &self,
        node: NodeId,
        replay: &super::algorithm::NativeNominalBackendReplay,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<RoleId> {
        let successor_blocked = calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED,
            );
        let mut roles = Vec::new();
        for &(role, minimum_restricting_cardinality) in &replay.cached_at_most_cardinalities {
            // Konclude: `roleSuccHash->getRoleSuccessorCount(role)` on the
            // node's reapply role-successor hash. The node-level accessor
            // `IndividualProcessNode::get_role_successor_count` has no arena
            // access and returned 0, which hid every materialized link from
            // this test (docs/HYBRID-CB-HT.md section 18.1).
            let current = calc_alg_context
                .process_context()
                .node_role_successor_count(node, role);
            let existential = if successor_blocked {
                replay
                    .cached_existential_max_cardinalities
                    .binary_search_by_key(&role.raw, |(cached_role, _)| cached_role.raw)
                    .ok()
                    .map(|index| replay.cached_existential_max_cardinalities[index].1)
                    .unwrap_or(0)
            } else {
                0
            };
            let cached_neighbours = replay
                .cached_neighbour_roles
                .iter()
                .filter(|(_, cached_role, inversed, _)| *cached_role == role && !*inversed)
                .map(|(neighbour, _, _, _)| *neighbour)
                .collect::<HashSet<_>>()
                .len() as Cint64;
            if current
                .saturating_add(existential)
                .saturating_add(cached_neighbours)
                > minimum_restricting_cardinality
            {
                roles.push(role);
                continue;
            }
            // The NN-rule (docs/HYBRID-CB-HT.md section 22): a materialized
            // `role`-link of this nominal to a blockable neighbour that the
            // nominal did not create needs the at-most rule at the nominal
            // even below the bound (the neighbour must become a nominal), so
            // the cached view is no longer a stand-in for its expansion.
            // Releasing a block is always exact (section 18.1).
            if minimum_restricting_cardinality >= 1
                && calc_alg_context
                    .process_context()
                    .node(node)
                    .is_nominal_individual_node()
                && self.ht_nn_rule_candidate_link(node, role, calc_alg_context)
            {
                roles.push(role);
            }
        }
        roles.sort_unstable_by_key(|role| role.raw);
        roles.dedup();
        roles
    }

    /// Typed native counterpart of Konclude's
    /// `detectIndividualNodeBackendCacheSynchronized` (cpp 4231–4288) followed by
    /// the assertion-linker call site that consumes it (cpp 8919–8952).
    ///
    /// The C++ shape is reproduced exactly:
    ///
    /// ```text
    /// detectIndividualNodeBackendCacheSynchronized(indiNode, ctx);
    /// if (!hasPartialFlags(PRFSYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED)) {
    ///   if (mConfAllowBackendNeighbourExpansionBlocking)
    ///     addFlags(PRFSYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION);
    ///   if (!backendSyncData
    ///       || !expandDirectlyInfluencedIndividualNeighbourNodesFromBackendCache(indiNode, ctx)) {
    ///     clearAssertionRoles(); clearReverseAssertionRoles();
    ///     for every assertion linker: addRoleAssertion(...);   // raw replay
    ///   }
    /// }
    /// ```
    ///
    /// so the cache-backed SELECTIVE expansion always precedes the raw
    /// bidirectional assertion replay, and the replay runs only when the
    /// selective expansion declines. Returns false only for an impossible typed
    /// state (the caller then stops the task); an ordinary "nothing to expand" is
    /// `true`.
    pub(crate) fn process_native_nominal_backend_retest(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if node.is_none() || node.index() >= calc_alg_context.process_context().node_count() {
            return true;
        }
        // `detectIndividualNodeBackendCacheSynchronized`'s outer guard: only a node
        // that holds one of the five backend-synchronization flags has anything
        // cache-backed left to decide.
        let native_blocking_flags = IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED;
        // A node without any of the flags is expanded, unless
        // `detectIndividualNodeBackendCacheSynchronized` (u21) released the
        // last block: it only clears flags, and its caller's re-queueing of the
        // raw assertion linkers (u18) is not ported. Such a node still has its
        // named neighbours in the record only, so load them here.
        if !calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(native_blocking_flags)
            && (calc_alg_context
                .process_context()
                .node(node)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDFULLEXPANSION,
                )
                || !self.has_unmaterialized_native_role_assertions(node, calc_alg_context))
        {
            return match self.native_association_tag(node, calc_alg_context) {
                Some(tag) => {
                    self.native_load_label_counting_neighbours(node, tag, calc_alg_context)
                }
                None => true,
            };
        }
        let Some(tag) = self.native_association_tag(node, calc_alg_context) else {
            return true;
        };
        let Some(replay) = self.native_nominal_backend_replay.get(&tag).cloned() else {
            return true;
        };

        if calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
            )
        {
            calc_alg_context
                .process_context_mut()
                .node_mut(node)
                .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
                );

            // if (hasPartialFlags(PRFSYNCHRONIZEDBACKEND)
            //     && !testIndividualNodeBackendCacheConceptsSynchronization(indiNode, ctx)) {
            //   clear PRFSYNCHRONIZEDBACKEND; clear PRFSYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED; }
            if calc_alg_context
                .process_context()
                .node(node)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND,
                )
                && !self.native_replay_concepts_synchronized(node, &replay, calc_alg_context)
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(node)
                    .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                        | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED,
                );
            }

            // W6-DEFER[api]: `testIndividualNodeBackendCacheSameMergedBlockingCritical`
            // reads the deterministic same-individual label. The trace records that
            // label empty on all 198 roots of the studied ontology and 0 roots
            // deterministically merged, and the bridge rejects source
            // `SameIndividual`, so the typed association never carries a
            // deterministic merge for this predicate to release on.

            // if (hasPartialFlags(NEIGHBOUREXPANSIONBLOCKED)
            //     && testIndividualNodeBackendCacheNeighbourExpansionBlockingCritical(indiNode, ctx))
            //   clear NEIGHBOUREXPANSIONBLOCKED;
            if calc_alg_context
                .process_context()
                .node(node)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED,
                )
                && self.test_individual_node_backend_cache_neighbour_expansion_blocking_critical(
                    node,
                    calc_alg_context,
                )
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(node)
                    .clear_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED,
                    );
            }

            // if (hasPartialFlags(NEIGHBOUREXPANSIONBLOCKED | SUCCESSOREXPANSIONBLOCKED)
            //     && testIndividualNodeBackendCacheExpansionBlockingCriticalCardinality(indiNode, ctx)) {
            //   clear SUCCESSOREXPANSIONBLOCKED; clear NEIGHBOUREXPANSIONBLOCKED; }
            if calc_alg_context
                .process_context()
                .node(node)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                        | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED,
                )
                && self.test_individual_node_backend_cache_expansion_blocking_critical_cardinality(
                    node,
                    calc_alg_context,
                )
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(node)
                    .clear_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                        | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED,
                );
            }

            // W6-DEFER[api]: the INDIRECTNOMINALEXPANSIONBLOCKED release needs
            // `testIndividualNodeBackendCacheNominalIndirectConnectionBlockingCritical`
            // (u17, PORT-PENDING). Keeping the bit set is the conservative
            // direction — it never skips work — and
            // `install_native_role_assertion_edge` clears it explicitly on any
            // target it modifies outside the cached neighbour view.
        }

        if !self.native_load_label_counting_neighbours(node, tag, calc_alg_context) {
            self.ensure_native_role_assertions_materialized(node, calc_alg_context);
        }
        if calc_alg_context.has_pending_signal() {
            return true;
        }

        // cpp 8919/8740: the raw assertion linkers are consumed only while the
        // neighbour-expansion block is released, and never once a full expansion
        // has already been performed.
        if calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDFULLEXPANSION,
            )
        {
            return true;
        }
        if self.conf_allow_backend_neighbour_expansion_blocking {
            calc_alg_context
                .process_context_mut()
                .node_mut(node)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDPARTIALEXPANSION,
                );
        }
        if self.expand_directly_influenced_individual_neighbour_nodes_from_backend_cache(
            node,
            calc_alg_context,
        ) {
            return true;
        }
        if calc_alg_context.has_pending_signal() {
            return true;
        }

        // Exact C++ fallback (cpp 8940–8952): a declined selective expansion
        // consumes both raw assertion chains. Once every named edge has been
        // materialized the cached association can no longer justify any expansion
        // block, so the remaining synchronization bits are dropped and the node is
        // marked fully expanded.
        calc_alg_context
            .process_context_mut()
            .node_mut(node)
            .clear_processing_restriction_flags(native_blocking_flags);
        calc_alg_context
            .process_context_mut()
            .node_mut(node)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENNEIGHBOURDFULLEXPANSION
                    | IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
            );
        let dependency_track_point = {
            let point = calc_alg_context
                .process_context()
                .node(node)
                .dependency_track_point();
            if point.is_some() {
                point
            } else {
                calc_alg_context.get_or_create_base_dependency_track_point()
            }
        };
        self.materialize_native_role_assertion_vectors(
            node,
            dependency_track_point,
            calc_alg_context,
        )
    }

    /// The cached neighbours of `tag` that count their links to it by a
    /// qualified number restriction of their cached label.
    fn native_label_counting_neighbours(
        &self,
        tag: Cint64,
        replay: &super::algorithm::NativeNominalBackendReplay,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> Vec<(Cint64, ConceptId, bool)> {
        let onto = calc_alg_context.ontology_arenas();
        let mut counting: Vec<(Cint64, ConceptId, bool)> = Vec::new();
        let mut last = INVALID;
        // `cached_neighbour_roles` is sorted by neighbour.
        for &(neighbour, _, _, _) in &replay.cached_neighbour_roles {
            if neighbour == last {
                continue;
            }
            last = neighbour;
            let Some(record) = self.native_nominal_backend_replay.get(&neighbour) else {
                continue;
            };
            if record.cached_at_most_cardinalities.is_empty() {
                continue;
            }
            for &(concept, negated, _) in record.cached_concept_values.iter() {
                let data = onto.concept(concept);
                let operator = data.get_concept_operator();
                let limits = if negated {
                    operator.has_partial_operator_code_flag(CCF_ATLEAST)
                } else {
                    operator.has_partial_operator_code_flag(CCF_ATMOST)
                };
                if !limits || data.get_operand_list().is_empty() {
                    continue;
                }
                let role = data.get_role();
                if !record.cached_neighbour_roles.iter().any(
                    |&(counted, counted_role, inversed, _)| {
                        counted == tag && counted_role == role && !inversed
                    },
                ) {
                    continue;
                }
                for operand in data.get_operand_list() {
                    counting.push((neighbour, operand.target, operand.negated));
                }
            }
        }
        counting.sort_unstable_by_key(|&(neighbour, concept, negated)| {
            (neighbour, concept.raw, negated)
        });
        counting.dedup();
        counting
    }

    /// `native_label_counting_neighbours`, computed once per record.
    fn shared_label_counting_neighbours(
        &self,
        tag: Cint64,
        calc_alg_context: &CalculationAlgorithmContextBase,
    ) -> &[(Cint64, ConceptId, bool)] {
        self.native_nominal_backend_replay.get(&tag).map_or(&[], |shared| {
            shared
                .label_counting_neighbours
                .0
                .get_or_init(|| self.native_label_counting_neighbours(tag, shared, calc_alg_context))
        })
    }

    /// The merge of the individual `tag` into another one: its neighbours that
    /// count it now count the surviving node, whose label their records do not
    /// describe. They load all their links, so that the ordinary rules apply.
    pub(super) fn expand_neighbours_that_count_merged_individual(
        &mut self,
        tag: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let mut last = INVALID;
        for (neighbour, _, _) in
            self.shared_label_counting_neighbours(tag, calc_alg_context).to_vec()
        {
            if neighbour == last || calc_alg_context.has_pending_signal() {
                continue;
            }
            last = neighbour;
            let node = self.get_up_to_date_individual_by_id(-neighbour, calc_alg_context);
            let Some((node, _, _)) = self.resolve_native_merge_chain(node, calc_alg_context) else {
                continue;
            };
            self.ensure_native_role_assertions_materialized(node, calc_alg_context);
            // Its restrictions were settled over the record; apply them again.
            self.add_individual_to_processing_queue(node, calc_alg_context);
        }
    }

    /// Load the links to those cached neighbours that must count `node` anew.
    ///
    /// A rule of a named neighbour `m` reads the label of `node` in one case
    /// only: a qualified number restriction `<=k R.C` of `m` over a link to
    /// `node`. The record of `m` settled that restriction for the recorded
    /// label of `node`. Once the label holds `C` beyond the record (or leaves a
    /// non-atomic `C` open), `m` has to apply the at-most rule again, and it
    /// sees `node` only over a materialized link. The restriction of `m` over
    /// its other neighbours is then handled by the retest of `m`.
    /// Returns false when a link could not be installed.
    fn native_load_label_counting_neighbours(
        &mut self,
        node: NodeId,
        tag: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if calc_alg_context
            .process_context()
            .node(node)
            .has_partial_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND,
            )
        {
            return true;
        }
        let counting: Vec<(Cint64, ConceptId, bool)> =
            self.shared_label_counting_neighbours(tag, calc_alg_context).to_vec();
        if counting.is_empty() {
            return true;
        }
        let label = calc_alg_context.process_context().node(node).use_reapply_con_label_set;
        if label.is_none() {
            return true;
        }
        // Per neighbour, one plus the number of its qualifiers that hold here
        // beyond the record. The label only grows within a branch, so this
        // revision never falls, it rises whenever a further qualifier holds, and
        // it is bounded by the number of qualifiers. A qualifier that is open
        // here was open from the start: revision one covers it.
        let mut affected: Vec<(Cint64, Cint64)> = Vec::new();
        for (neighbour, concept, negated) in counting {
            let recorded = [true, false].iter().any(|&deterministic| {
                self.native_has_concept_in_full_concept_set_label(
                    tag,
                    concept,
                    negated,
                    deterministic,
                )
            });
            if recorded {
                continue;
            }
            // The absence of an atomic concept decides it negatively; any other
            // qualifier is open until its complement is in the label.
            let decided_by_absence = !negated
                && matches!(
                    calc_alg_context.ontology_arenas().concept(concept).get_operator_code(),
                    super::super::model::op::CCATOM
                        | super::super::model::op::CCSUB
                        | super::super::model::op::CCNOMINAL
                );
            let holds = self.label_set_contains_concept_resolved(
                label,
                concept,
                negated,
                calc_alg_context,
            );
            let open = !holds
                && !decided_by_absence
                && !self.label_set_contains_concept_resolved(
                    label,
                    concept,
                    !negated,
                    calc_alg_context,
                );
            if holds || open {
                if affected.last().map(|&(last, _)| last) != Some(neighbour) {
                    affected.push((neighbour, 1));
                }
                if holds {
                    affected.last_mut().expect("pushed above").1 += 1;
                }
            }
        }
        for (neighbour, revision) in affected {
            let neighbour_node =
                self.get_up_to_date_individual_by_id(-neighbour, calc_alg_context);
            if neighbour_node.is_none() {
                return false;
            }
            // The merge of a neighbour moved its assertions, `node`'s link
            // included, to the surviving node.
            if calc_alg_context
                .process_context()
                .node(neighbour_node)
                .has_merged_into_individual_node_id()
            {
                continue;
            }
            let sync_data = self.get_localized_individual_backend_cache_snychronisation_data(
                node,
                calc_alg_context,
            );
            if calc_alg_context
                .process_context()
                .backend_sync_data(sync_data)
                .neighbour_recount_revision(neighbour)
                >= revision
            {
                // Nothing new to count since the last request. Without this
                // test two neighbours that count each other would exchange
                // requests forever.
                continue;
            }
            calc_alg_context
                .process_context_mut()
                .backend_sync_data_mut(sync_data)
                .set_neighbour_recount_revision(neighbour, revision);
            if !calc_alg_context
                .process_context()
                .backend_sync_data(sync_data)
                .is_neighbour_possibly_influenced(neighbour)
            {
                calc_alg_context
                    .process_context_mut()
                    .backend_sync_data_mut(sync_data)
                    .set_neighbour_possibly_influenced(neighbour, true);
                let base = calc_alg_context.get_or_create_base_dependency_track_point();
                if !self.ht_expand_remaining_native_neighbour_values(
                    node,
                    tag,
                    neighbour,
                    base,
                    calc_alg_context,
                ) {
                    return false;
                }
                if calc_alg_context.has_pending_signal() {
                    return true;
                }
            }
            // The link is part of the neighbour's record and does not mark it
            // as modified, so ask for its cardinality test explicitly.
            self.retest_native_nominal_after_new_links(neighbour_node, calc_alg_context);
        }
        true
    }

    /// Follow the merged-into chain of `node` to its live representative.
    ///
    /// Returns `(representative, merge_dependency, deterministic)`.
    /// `merge_dependency` is `NONE` when `node` is live; for one hop it is the
    /// merge's own track point (`mergedDependencyTrackPoint`); for a chain
    /// `node -> x1 -> ... -> xk` it is the fold
    /// `MERGEDINDIVIDUAL(dep(xk-1 -> xk), ... MERGEDINDIVIDUAL(dep(x1 -> x2), dep(node -> x1)))`,
    /// the dependency Konclude's `IndividualMergingHash` records for `node`'s
    /// individual on the final node (`mergeIndividualNodeInto`, phase 6: each
    /// merge rewrites every entry of the merged node's hash to
    /// `MERGEDINDIVIDUAL(mergeDep, entryDep)`). `deterministic` is true when
    /// no hop depends on a non-deterministic branch. `None` when a hop cannot
    /// be resolved or the chain is longer than the number of nodes (a cycle,
    /// which a correct merge sequence never builds).
    pub fn resolve_native_merge_chain(
        &mut self,
        node: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> Option<(NodeId, TrackPointId, bool)> {
        if node.is_none() {
            return None;
        }
        let mut current = node;
        let mut chain_dep = TrackPointId::NONE;
        let mut deterministic = true;
        let mut hops = 0usize;
        let hop_limit = calc_alg_context.process_context().node_count() + 1;
        while calc_alg_context
            .process_context()
            .node(current)
            .has_merged_into_individual_node_id()
        {
            hops += 1;
            if hops > hop_limit {
                return None;
            }
            let (next_id, hop_dep) = {
                let pc = calc_alg_context.process_context();
                let n = pc.node(current);
                (n.merged_into_individual_node_id(), n.merged_dependency_track_point())
            };
            let next = self.get_up_to_date_individual_by_id(next_id, calc_alg_context);
            if next.is_none() || next == current {
                return None;
            }
            if hop_dep.is_some() && self.has_nondeterministic_dependency(hop_dep, calc_alg_context) {
                deterministic = false;
            }
            if hops == 1 {
                chain_dep = hop_dep;
            } else if hop_dep.is_some() || chain_dep.is_some() {
                let mut folded = TrackPointId::NONE;
                let mut next_mut = next;
                self.create_merged_individual_dependency(
                    &mut folded,
                    &mut next_mut,
                    hop_dep,
                    chain_dep,
                    calc_alg_context,
                );
                if folded.is_some() {
                    chain_dep = folded;
                } else if chain_dep.is_none() {
                    chain_dep = hop_dep;
                }
            }
            current = next;
        }
        Some((current, chain_dep, deterministic))
    }

    /// Copy one positive native ABox role assertion exactly as Konclude's
    /// `addRoleAssertion`: materialize/correct the named target, create the
    /// deterministic role-assertion dependency, then install all indirect
    /// super-role and inverse links with domain/range and reapply processing.
    pub fn install_native_role_assertion_edge(
        &mut self,
        source: NodeId,
        role: RoleId,
        target_tag: Cint64,
        prev_dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        if source.is_none() || role.is_none() || target_tag < 0 {
            return false;
        }
        // The individual that owns the assertion may have been merged away. Its
        // link belongs on the surviving node and holds only with that merge.
        let Some((source, source_merge_track_point, _)) =
            self.resolve_native_merge_chain(source, calc_alg_context)
        else {
            return false;
        };
        let mut prev_dep_track_point = prev_dep_track_point;
        if source_merge_track_point.is_some() {
            let mut combined = TrackPointId::NONE;
            let mut survivor = source;
            self.create_merged_individual_dependency(
                &mut combined,
                &mut survivor,
                source_merge_track_point,
                prev_dep_track_point,
                calc_alg_context,
            );
            prev_dep_track_point =
                if combined.is_some() { combined } else { source_merge_track_point };
        }
        let original_target = self.get_up_to_date_individual_by_id(-target_tag, calc_alg_context);
        if original_target.is_none() {
            return false;
        }
        let Some((mut target, nominal_merge_track_point, merge_chain_deterministic)) =
            self.resolve_native_merge_chain(original_target, calc_alg_context)
        else {
            return false;
        };
        target = self.get_localized_forced_backend_initialized_nominal_individual_node(
            target,
            calc_alg_context,
        );
        let mut source_ref = source;
        let mut target_ref = target;
        if self.has_individuals_link(
            &mut source_ref,
            &mut target_ref,
            role,
            true,
            calc_alg_context,
        ) {
            return true;
        }
        let source_tag = self.native_nominal_tag_for_node(source, calc_alg_context);
        let edge_deterministic = !self
            .has_nondeterministic_dependency(prev_dep_track_point, calc_alg_context)
            && merge_chain_deterministic;
        let cached_target_edge = source_tag.is_some_and(|source_tag| {
            self.native_cached_neighbour_role_matches(
                target,
                source_tag,
                role,
                true,
                edge_deterministic,
                calc_alg_context,
            )
        });
        // A newly installed incoming assertion changes the target's
        // neighbour, inverse-role, cardinality, and indirect-nominal view.
        // Generic backend retesting cannot validate the bridge-local replay
        // record and otherwise leaves the indirect-nominal blocking bit set.
        // Fail closed before any reapply work observes the modified target.
        let native_blocking_flags = IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED;
        if !cached_target_edge
            && calc_alg_context
                .process_context()
                .node(target)
                .has_partial_processing_restriction_flags(native_blocking_flags)
        {
            calc_alg_context
                .process_context_mut()
                .node_mut(target)
                .clear_processing_restriction_flags(native_blocking_flags);
        }
        let source_individual = calc_alg_context
            .process_context()
            .node(source)
            .nominal_individual();
        if source_individual.is_none() {
            return false;
        }
        let mut assertion_track_point = TrackPointId::NONE;
        self.create_role_assertion_dependency(
            &mut assertion_track_point,
            source,
            prev_dep_track_point,
            nominal_merge_track_point,
            role,
            source_individual,
            calc_alg_context,
        );
        if assertion_track_point.is_none() {
            assertion_track_point = prev_dep_track_point;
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
        let link = self.create_new_individuals_links_reapplyed(
            source,
            target,
            &super_roles,
            role,
            assertion_track_point,
            true,
            calc_alg_context,
        );
        if link.is_some() {
            if !cached_target_edge {
                self.propagate_individual_node_modified(&mut target, calc_alg_context);
                self.add_individual_to_processing_queue(target, calc_alg_context);
            }
            true
        } else {
            self.has_individuals_link(
                &mut source_ref,
                &mut target_ref,
                role,
                true,
                calc_alg_context,
            )
        }
    }

    // NODE-RESOLUTION SUPERSESSION: the node-resolution family below
    // (`get_up_to_date_individual_by_id` / `get_localized_individual{,_by_id}` /
    // `get_successor_individual` / `get_localized_successor_individual` /
    // `get_ancestor_individual`) was lifted onto `CalculationAlgorithmContextBase`
    // in `process/node_resolution.rs` (real node-vector + tagger). These
    // algorithm-method stubs are kept for diff-fidelity but are superseded by
    // `ctx.*` — the un-defer wave calls `calc_alg_context.get_up_to_date_individual(…)`
    // etc. directly.
    // =======================================================================
    // getUpToDateIndividual(cint64 indiID, …)  (cpp 22506–22583).
    // =======================================================================

    /// Port of `getUpToDateIndividual(cint64 indiID, CCalculationAlgorithmContextBase*)`.
    /// cpp 22506–22583. KONCLUDE-PORT-NOTE[overload]: the `cint64` overload — see
    /// the bare-`NodeId` sibling `get_up_to_date_individual` (cpp 22485, other unit).
    pub fn get_up_to_date_individual_by_id(
        &mut self,
        indi_id: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // W3-DEFER[macro]: STATINC(INDINODEUPDATELOADCOUNT, calcAlgContext);
        //
        // PORT-PENDING: faithful transcription of cpp 22506–22583. Outline:
        //
        //   indiProcNodeVec = calcAlgContext->getProcessingDataBox()->getIndividualProcessNodeVector();
        //   upToDateIndi = indiProcNodeVec->getData(indiID);
        //   if (!upToDateIndi) {
        //     indiVec = calcAlgContext->getProcessingDataBox()->getIndividualVector(false);
        //     if (indiVec && indiID <= 0) {
        //       individual = indiVec->getData(-indiID);
        //       if (!individual) individual = createNewTemporaryNominalIndividual(-indiID, ctx);   // sibling
        //       if (individual) {
        //         trackIndividualReferredDependence(indiID, ctx);                                   // dep sibling
        //         STATINC(INDINODELOCALIZEDLOADCOUNT, ctx);
        //         localicedIndi = ctx.used_process_context_mut().alloc_node(IndividualProcessNode::new(procCtx));
        //         depTrackPoint = ctx.getBaseDependencyNode()->getContinueDependencyTrackPoint();
        //         localicedIndi.init_dependency_tracker(depTrackPoint);
        //         localicedIndi.set_nominal_individual(individual);
        //         localicedIndi.set_individual_type(NOMINALINDIVIDUALTYPE);
        //         localicedIndi.set_individual_node_id(indiID);
        //         indiProcNodeVec->setLocalData(localicedIndi.individual_node_id(), localicedIndi);
        //         localicedIndi.set_assertion_role_linker(individual->getAssertionRoleLinker());
        //         localicedIndi.set_reverse_assertion_role_linker(individual->getReverseAssertionRoleLinker());
        //         localicedIndi.set_assertion_data_linker(individual->getAssertionDataLinker());
        //         localicedIndi.set_role_assertion_creation_id(databox.next_role_assertion_creation_id());
        //         localicedIndi.set_nominal_individual_triples_assertions(true);
        //         univConnNomValueConcept = databox->getOntology()->getTBox()->getUniversalConnectionNominalValueConcept();
        //         if (univConnNomValueConcept) self.add_concept_to_individual(univConnNomValueConcept,false,localicedIndi,depTrackPoint,true,true,ctx);
        //         nominalConcept = individual->getIndividualNominalConcept();
        //         if (nominalConcept) self.add_concept_to_individual(nominalConcept,false,localicedIndi,depTrackPoint,true,true,ctx);
        //         if (mOptConsistenceNodeMarking) localicedIndi.add_processing_restriction_flags(PRF_CONSNODEPREPARATIONINDINODE);
        //         if (!mOptIncrementalCompatibleExpansion) {
        //           expansionBlocked = false;
        //           if (loadIndividualNodeDataFromBackendCache(localicedIndi, ctx)) {              // backend siblings
        //             localicedIndi.set_nominal_individual_representative_backend_data_loaded(true);
        //             initializeIndividualNodeWithBackendCache(localicedIndi, ctx);
        //             expansionBlocked = tryEstablishExpansionBlockingWithBackendCacheSynchronisation(localicedIndi, ctx);
        //           }
        //           if (!expansionBlocked) self.add_individual_to_processing_queue(localicedIndi, ctx);
        //         } else {
        //           localicedIndi.set_assertion_concept_linker(individual->getAssertionConceptLinker());
        //           localicedIndi.set_incremental_expansion_id(databox.incremental_expansion_id());
        //           localicedIndi.add_processing_restriction_flags(PRF_INCREMENTALEXPANDING);
        //           expData = localicedIndi.incremental_expansion_data(true);
        //           expData->setExpansionID(databox.next_incremental_individual_expansion_id(true));
        //         }
        //         upToDateIndi = localicedIndi;
        //       }
        //     }
        //   }
        //   return upToDateIndi;
        //
        let mut up_to_date_indi = calc_alg_context.get_up_to_date_individual_by_id(indi_id);
        if up_to_date_indi.is_some() {
            // HIT: the individual-node vector already holds this individual — on a
            // retained class job that is EVERY ABox individual, COW-referenced
            // from the deterministic consistency base. Konclude's create path
            // below (cpp 22513-22580, with the backend-cache initialization at
            // 22524-22527) is therefore never taken, which is why the reuse
            // activation cannot live here alone.
            //
            // Instrumentation ONLY: a lazy id RESOLUTION is not a
            // "reached/influenced" — `isNominalIndividualNodeAvailable` (u16) and
            // the merge/link resolvers hit this path for nodes no rule touches.
            // Activating here would schedule the recorded model of every
            // individual the search merely looks up. The activation is done at the
            // point the node is actually processed
            // (`u03::individual_node_initializing`). This counter says how many
            // such resolutions carried an undecided association, i.e. how much
            // reuse the eager alternative would have scheduled.
            let undecided_association =
                match self.native_nominal_tag_for_node(up_to_date_indi, calc_alg_context) {
                    Some(tag) if !self.native_reuse_activated_individuals.contains(&tag) => self
                        .native_nominal_backend_replay
                        .get(&tag)
                        .map(|replay| replay.association_present && replay.has_reusable_elements)
                        .unwrap_or(false),
                    _ => false,
                };
            if undecided_association {
                self.native_reuse_lazy_lookup_hit_count += 1;
            }
            if calc_alg_context
                .process_context()
                .node(up_to_date_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING,
                )
            {
                up_to_date_indi =
                    self.get_localized_individual(up_to_date_indi, false, calc_alg_context);
                self.materialize_delayed_backend_nominal_individual_if_needed(
                    up_to_date_indi,
                    calc_alg_context,
                );
            }
            return up_to_date_indi;
        }
        if indi_id > 0 {
            return NodeId::NONE;
        }

        let individual_id = -indi_id;
        let mut individual = {
            let arenas = calc_alg_context.ontology_arenas();
            let count = arenas.individual_count();
            let mut found = IndividualId::NONE;
            for probe in [individual_id, individual_id - 1] {
                if probe >= 0 && probe < count {
                    let cand = IndividualId::new(probe);
                    if arenas.individual(cand).get_individual_id() == individual_id {
                        found = cand;
                        break;
                    }
                }
            }
            if found.is_some() {
                found
            } else {
                arenas
                    .individual_iter()
                    .enumerate()
                    .find_map(|(idx, indi)| {
                        (indi.get_individual_id() == individual_id)
                            .then_some(IndividualId::new(idx as Cint64))
                    })
                    .unwrap_or(IndividualId::NONE)
            }
        };
        if individual.is_none() {
            individual =
                self.create_new_temporary_nominal_individual(individual_id, calc_alg_context);
        }
        if individual.is_none() {
            return NodeId::NONE;
        }

        self.track_individual_referred_dependence(indi_id, calc_alg_context);

        // Konclude obtains this from the task's already-initialised base
        // dependency node. Native bridge probes construct that task spine
        // lazily, so materialise the same independent base track point before
        // adding the nominal and cached assertion concepts.
        let dep_track_point = calc_alg_context.get_or_create_base_dependency_track_point();
        let mut localiced_indi = calc_alg_context
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        {
            let role_assertion_creation_id = calc_alg_context
                .processing_data_box_mut()
                .next_role_assertion_creation_id(true);
            calc_alg_context
                .process_context_mut()
                .node_mut(localiced_indi)
                .set_dependency_track_point(dep_track_point)
                .set_nominal_individual(individual)
                .set_individual_type(IndividualType::Nominal)
                .set_individual_node_id(indi_id)
                .set_role_assertion_creation_id(role_assertion_creation_id)
                .set_nominal_individual_triples_assertions(true);
        }
        let (assertion_roles, reverse_assertion_roles) = {
            let individual_ref = calc_alg_context.ontology_arenas().individual(individual);
            (
                individual_ref.get_assertion_role_linker().to_vec(),
                individual_ref.get_reverse_assertion_role_linker().to_vec(),
            )
        };
        calc_alg_context
            .process_context_mut()
            .node_mut(localiced_indi)
            .set_assertion_role_assertions(assertion_roles)
            .set_reverse_assertion_role_assertions(reverse_assertion_roles);
        calc_alg_context
            .processing_data_box_mut()
            .individual_process_node_vector_mut()
            .set_local_data(indi_id, localiced_indi);

        // The value-backed forward/reverse assertion chains above are the
        // pointer-copy equivalent for native representative tasks. Data and
        // incremental assertion linkers remain on their existing paths.

        // W3-DEFER[api]: no live databox slot for
        // `getUniversalConnectionNominalValueConcept` exists yet.
        let nominal_concept = calc_alg_context
            .ontology_arenas()
            .individual(individual)
            .get_individual_nominal_concept();
        if nominal_concept.is_some() {
            let mut localiced_indi_mut = localiced_indi;
            self.add_concept_to_individual(
                nominal_concept,
                false,
                &mut localiced_indi_mut,
                dep_track_point,
                true,
                true,
                calc_alg_context,
            );
        }
        // Konclude's representative-computation jobs can begin with selected
        // roots and materialise other individuals lazily. Rust's authoritative
        // consistency task initializes every ABox individual, but later
        // classification probes can still enter through this lazy loader.
        // Consume the same typed association/assertion sidecar so lazy and
        // eager loads have identical deterministic input.
        let mut native_expansion_blocked = false;
        if let Some(replay) = self
            .native_nominal_backend_replay
            .get(&individual_id)
            .cloned()
        {
            // Konclude keeps the ontology assertion-concept linker on every
            // lazily materialized individual. Representative batches may
            // discover an incomplete neighbour that was not one of the
            // selected roots, so assertions cannot be left to the root
            // initializer.
            for &(concept, negated) in &replay.asserted_concepts {
                // Source assertions are not pre-expanded cache labels. In
                // particular, absorbed nominal triggers must run their AND
                // rule; SkipANDProcessing inserts the trigger into the label
                // but discards that rule, and the later idempotent initializer
                // cannot schedule it again. Use the ordinary assertion path.
                self.add_concept_to_individual(
                    concept,
                    negated,
                    &mut localiced_indi,
                    dep_track_point,
                    false,
                    true,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    break;
                }
            }
            for &(concept, negated) in replay.deterministic_cached_concepts.iter() {
                self.add_concept_to_individual_skip_and_processing(
                    concept,
                    negated,
                    localiced_indi,
                    dep_track_point,
                    true,
                    false,
                    false,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    break;
                }
            }
            // The cached values carry no positive nominal concept; restore the
            // recorded deterministic merges with ordinary processing (see
            // `NativeNominalBackendReplay::deterministic_same_nominal_concepts`).
            for &concept in &replay.deterministic_same_nominal_concepts {
                if calc_alg_context.has_pending_signal() {
                    break;
                }
                let mut target = localiced_indi;
                self.add_concept_to_individual(
                    concept,
                    false,
                    &mut target,
                    dep_track_point,
                    true,
                    true,
                    calc_alg_context,
                );
            }
            native_expansion_blocked = !calc_alg_context.has_pending_signal()
                && replay.expansion_blocking_candidate
                && self.conf_allow_backend_successor_expansion_blocking
                && !calc_alg_context
                    .process_context()
                    .node(localiced_indi)
                    .has_processing_restriction_flags(
                        IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                    )
                && self.native_replay_concepts_synchronized(
                    localiced_indi,
                    &replay,
                    calc_alg_context,
                );
            let native_neighbour_blocked = !calc_alg_context.has_pending_signal()
                && replay.neighbour_expansion_blocking_candidate
                && self.conf_allow_backend_neighbour_expansion_blocking
                && !calc_alg_context
                    .process_context()
                    .node(localiced_indi)
                    .has_processing_restriction_flags(
                        IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                    );
            if native_neighbour_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                            | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
                    );
            }
            if native_expansion_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED,
                    );
            } else if !native_neighbour_blocked
                && !calc_alg_context.has_pending_signal()
                && !self.materialize_native_role_assertion_vectors(
                    localiced_indi,
                    dep_track_point,
                    calc_alg_context,
                )
            {
                calc_alg_context.raise_stop(false);
            }
            if !native_expansion_blocked
                && !native_neighbour_blocked
                && !calc_alg_context.has_pending_signal()
                && !replay.role_assertions.is_empty()
                && calc_alg_context
                    .process_context()
                    .node(localiced_indi)
                    .assertion_role_assertions()
                    .is_empty()
            {
                // Fail closed on a malformed bridge payload: the replay
                // journal and the ontology individual's value chain must agree.
                calc_alg_context.raise_stop(false);
            }
            if replay.association_present {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .set_nominal_individual_representative_backend_data_loaded(true);
            }

            // `initializeIndividualNodeWithBackendCache`'s reuse activation
            // (cpp 22710-22771), the FIRST of Konclude's two activation sites
            // (cpp 22524-22527, the create path of this very method). The
            // association's four non-deterministic slots are the ONLY record of
            // the consistency model's branch choices for this individual — a
            // derived task starts from the DETERMINISTIC root, so without this
            // queueing the class jobs re-derive them disjunct by disjunct
            // (Stage 8/9: retained-ABox branch opens dominate the search).
            //
            // The gate itself (four-slot `hasReuseableElements`, the
            // late-reuse-activation databox flag, the fail-closed
            // representability requirement and the per-job one-shot) lives in
            // `u25::activate_backend_individual_expansion_reuse`, which the
            // SECOND site (`u03::individual_node_initializing`, cpp 8713-8730)
            // shares — a retained class job reaches only that one, since the ABox
            // node vector is COW-inherited and no individual is ever materialized
            // here.
            self.activate_backend_individual_expansion_reuse(localiced_indi, calc_alg_context);
        }

        if self.opt_consistence_node_marking {
            calc_alg_context
                .process_context_mut()
                .node_mut(localiced_indi)
                .add_processing_restriction_flags(
                    IndividualProcessNode::PRF_CONSNODEPREPARATIONINDINODE,
                );
        }

        if !self.opt_incremental_compatible_expansion {
            let mut expansion_blocked = native_expansion_blocked;
            if !expansion_blocked
                && self
                    .load_individual_node_data_from_backend_cache(localiced_indi, calc_alg_context)
            {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .set_nominal_individual_representative_backend_data_loaded(true);
                // W6-DEFER[api]: `initializeIndividualNodeWithBackendCache` and
                // `tryEstablishExpansionBlockingWithBackendCacheSynchronisation`.
            }
            if !expansion_blocked && !calc_alg_context.has_pending_signal() {
                self.add_individual_to_processing_queue(localiced_indi, calc_alg_context);
            }
        } else {
            let inc_exp_id = calc_alg_context
                .processing_data_box()
                .incremental_expansion_id();
            let exp_id = calc_alg_context
                .processing_data_box_mut()
                .next_incremental_individual_expansion_id(true);
            calc_alg_context
                .process_context_mut()
                .node_mut(localiced_indi)
                .set_incremental_expansion_id(inc_exp_id)
                .add_processing_restriction_flags(IndividualProcessNode::PRF_INCREMENTALEXPANDING);
            let exp_data = calc_alg_context
                .process_context_mut()
                .node_incremental_expansion_data(localiced_indi, true);
            calc_alg_context
                .process_context_mut()
                .inc_exp_data_mut(exp_data)
                .set_expansion_id(exp_id);
        }

        localiced_indi
    }

    // =======================================================================
    // getPropagationSteeringController  (cpp 25707–25723).
    // =======================================================================

    /// Port of `getPropagationSteeringController`. cpp 25707–25723.
    pub fn get_propagation_steering_controller(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> PropagationSteeringController {
        // answererMessageAdapter = ctx->getSatisfiableCalculationTask()->getSatisfiableAnswererBindingPropagationAdapter();
        // if (answererMessageAdapter) {
        //   propagationSteeringController = answererMessageAdapter->getAnswererPropagationSteeringController();
        //   if (propagationSteeringController) return propagationSteeringController;
        // }
        // answererPropMessageAdapter = ctx->getSatisfiableCalculationTask()->getSatisfiableAnswererInstancePropagationMessageAdapter();
        // if (answererPropMessageAdapter) {
        //   propagationSteeringController = answererPropMessageAdapter->getAnswererPropagationSteeringController();
        //   if (propagationSteeringController) return propagationSteeringController;
        // }
        // return nullptr;
        //
        // W6-DEFER[api]: the `CSatisfiableCalculationTask` answerer binding-propagation /
        // instance-propagation message adapters and their `getAnswererPropagationSteeringController`
        // are the Task / answerer-message subsystem (W6); none reachable here. The two
        // null-guarded fall-throughs collapse to the C++ default of `nullptr`.
        let _ = calc_alg_context;
        INVALID
    }

    // =======================================================================
    // getLocalizedIndividual overloads + successor/ancestor (cpp 26412–26488).
    // =======================================================================

    /// Port of `getLocalizedIndividual(cint64 indiID, CCalculationAlgorithmContextBase*)`.
    /// cpp 26412–26414. KONCLUDE-PORT-NOTE[overload]: the `cint64` overload —
    /// pure delegation: `getLocalizedIndividual(getUpToDateIndividual(indiID,ctx),false,ctx)`.
    pub fn get_localized_individual_by_id(
        &mut self,
        indi_id: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        let up_to_date = self.get_up_to_date_individual_by_id(indi_id, calc_alg_context);
        self.get_localized_individual(up_to_date, false, calc_alg_context)
    }

    /// Port of `getLocalizedIndividual(CIndividualProcessNode* indi, bool updateIndividual,
    /// CCalculationAlgorithmContextBase*)`. cpp 26416–26444.
    pub fn get_localized_individual(
        &mut self,
        indi: NodeId,
        update_individual: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // PORT-PENDING: faithful transcription of cpp 26416–26444. Outline:
        //
        //   if (!indi->isLocalizationTagUpToDate(ctx->getUsedProcessTagger()->getCurrentLocalizationTag())) {
        //     if (updateIndividual) indi = self.get_up_to_date_individual(indi, ctx);          // node overload sibling
        //     if (!indi->isLocalizationTagUpToDate(...)) {
        //       STATINC(INDINODELOCALIZEDLOADCOUNT, ctx);
        //       indiProcNodeVec = ctx->getProcessingDataBox()->getIndividualProcessNodeVector();
        //       localicedIndi = ctx.used_process_context_mut().alloc_node(IndividualProcessNode::new(procCtx));
        //       localicedIndi.init_individual_process_node(indi);
        //       indiProcNodeVec->setLocalData(localicedIndi.individual_node_id(), localicedIndi);
        //       if (ctx->hasCompletionGraphCachedIndividualNodes() && mConfCompletionGraphCaching) {
        //         if (localicedIndi.individual_node_id() <= ctx.max_completion_graph_cached_individual_node_id()) {
        //           if (indi->getLocalizationTag() <= ctx.completion_graph_cached_localization_tag()) {
        //             trackIndividualReferredDependence(indi.individual_node_id(), ctx);          // dep sibling
        //             localicedIndi.clear_processing_queued();
        //             localicedIndi.clear_processing_restriction_flags(PRF_CACHEDCOMPUTEDTYPESADDED);
        //             localicedIndi.add_processing_restriction_flags(PRF_COMPLETIONGRAPHCACHED);
        //           }
        //         }
        //       }
        //       return localicedIndi;
        //     }
        //   }
        //   return indi;
        //
        // NOW LIVE: superseded by `ctx.get_localized_individual` (node-resolution
        // keystone) — the tagger reader + node arena + databox node-vector setLocalData
        // + `init_individual_process_node` are wired there. The completion-graph-cache
        // re-flag branch (.cpp 26430–26439) stays deferred inside the keystone.
        calc_alg_context.get_localized_individual(indi, update_individual)
    }

    /// Port of `getSuccessorIndividual`. cpp 26446–26461.
    /// KONCLUDE-PORT-NOTE[ownership]: `CIndividualProcessNode*& indi` → `&mut NodeId`;
    /// `CIndividualLinkEdge* link` → `EdgeId`.
    pub fn get_successor_individual(
        &mut self,
        indi: &mut NodeId,
        link: EdgeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // PORT-PENDING: faithful transcription of cpp 26446–26461. Outline:
        //
        //   succIndi = nullptr;
        //   if (link->isLocalizationTagUpToDate(ctx->getUsedProcessTagger()->getCurrentLocalizationTag())) {
        //     succIndi = link->getOppositeIndividual(indi);
        //   } else {
        //     STATINC(INDINODEUPDATELOADCOUNT, ctx);
        //     succIndi = link->getOppositeIndividual(indi);
        //     if (!succIndi->isLocalizationTagUpToDate(...) && succIndi->isRelocalized()) {       // is_relocalized() IS live (pn1)
        //       succIndiId = link->getOppositeIndividualID(indi);
        //       indiProcNodeVec = ctx->getProcessingDataBox()->getIndividualProcessNodeVector();
        //       succIndi = indiProcNodeVec->getData(succIndiId);
        //     }
        //   }
        //   return succIndi;
        //
        // NOW LIVE: superseded by `ctx.get_successor_individual` (node-resolution
        // keystone) — the edge localisation-tag protocol + opposite-individual
        // resolution + databox node-vector are wired there.
        calc_alg_context.get_successor_individual(indi, link)
    }

    /// Port of `getLocalizedSuccessorIndividual`. cpp 26464–26477.
    pub fn get_localized_successor_individual(
        &mut self,
        indi: &mut NodeId,
        link: EdgeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // PORT-PENDING: faithful transcription of cpp 26464–26477. Outline:
        //
        //   succIndi = nullptr;
        //   if (link->isLocalizationTagUpToDate(ctx->getUsedProcessTagger()->getCurrentLocalizationTag())) {
        //     succIndi = link->getOppositeIndividual(indi);
        //   } else {
        //     STATINC(INDINODEUPDATELOADCOUNT, ctx);
        //     succIndiId = link->getOppositeIndividualID(indi);
        //     indiProcNodeVec = ctx->getProcessingDataBox()->getIndividualProcessNodeVector();
        //     succIndi = indiProcNodeVec->getData(succIndiId);
        //     succIndi = self.get_localized_individual(succIndi, false, ctx);
        //   }
        //   return succIndi;
        //
        // NOW LIVE: superseded by `ctx.get_localized_successor_individual`
        // (node-resolution keystone), which resolves the opposite individual through
        // the node vector and then localises it.
        calc_alg_context.get_localized_successor_individual(indi, link)
    }

    /// Port of `getAncestorIndividual`. cpp 26480–26488.
    pub fn get_ancestor_individual(
        &mut self,
        indi: &mut NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        // ancIndi = nullptr;
        // ancLink = indi->getAncestorLink();
        // if (ancLink) ancIndi = getSuccessorIndividual(indi, ancLink, ctx);
        // return ancIndi;
        //
        // NOW LIVE: superseded by `ctx.get_ancestor_individual` (node-resolution
        // keystone), which follows the ancestor link through `get_successor_individual`.
        calc_alg_context.get_ancestor_individual(indi)
    }

    // =======================================================================
    // addConceptToIndividual + …ReturnConceptDescriptor (cpp 26725–26782).
    // =======================================================================

    /// Port of `addConceptToIndividual`. cpp 26725–26753.
    /// KONCLUDE-PORT-NOTE[ownership]: `CConcept* addingConcept` → `ConceptId`;
    /// `CIndividualProcessNode*& processIndi` → `&mut NodeId`.
    pub(crate) fn allocate_delayed_backend_nominal_individual(
        &mut self,
        indi_id: Cint64,
        individual: IndividualId,
        dep_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> NodeId {
        self.track_individual_referred_dependence(indi_id, calc_alg_context);
        let localiced_indi = calc_alg_context
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        let role_assertion_creation_id = calc_alg_context
            .processing_data_box_mut()
            .next_role_assertion_creation_id(true);
        calc_alg_context
            .process_context_mut()
            .node_mut(localiced_indi)
            .set_dependency_track_point(dep_track_point)
            .set_nominal_individual(individual)
            .set_individual_type(IndividualType::Nominal)
            .set_individual_node_id(indi_id)
            .set_role_assertion_creation_id(role_assertion_creation_id)
            .set_nominal_individual_triples_assertions(true)
            .set_nominal_individual_representative_backend_data_loaded(true)
            .add_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING,
            );
        calc_alg_context
            .processing_data_box_mut()
            .individual_process_node_vector_mut()
            .set_local_data(indi_id, localiced_indi);
        localiced_indi
    }

    pub(crate) fn materialize_delayed_backend_nominal_individual_if_needed(
        &mut self,
        mut localiced_indi: NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if localiced_indi.is_none()
            || localiced_indi.index() >= calc_alg_context.process_context().node_count()
            || !calc_alg_context
                .process_context()
                .node(localiced_indi)
                .has_partial_processing_restriction_flags(
                    IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING,
                )
        {
            return;
        }
        calc_alg_context
            .process_context_mut()
            .node_mut(localiced_indi)
            .clear_processing_restriction_flags(
                IndividualProcessNode::PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                    | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
            );
        let (individual, indi_id) = {
            let node_ref = calc_alg_context.process_context().node(localiced_indi);
            (node_ref.nominal_individual(), node_ref.individual_node_id())
        };
        // Nominal node ids are `-individual_tag <= 0` (`-0 == 0` for tag 0).
        if individual.is_none() || indi_id > 0 {
            return;
        }
        let individual_id = -indi_id;
        let dep_track_point = calc_alg_context.get_or_create_base_dependency_track_point();
        let top = calc_alg_context.processing_data_box().ontology_top_concept();
        let nominal_concept = calc_alg_context
            .ontology_arenas()
            .individual(individual)
            .get_individual_nominal_concept();
        if nominal_concept.is_some() {
            let mut target = localiced_indi;
            self.add_concept_to_individual(
                nominal_concept,
                false,
                &mut target,
                dep_track_point,
                true,
                true,
                calc_alg_context,
            );
        }
        if top.is_some() {
            let mut target = localiced_indi;
            self.add_concept_to_individual(
                top,
                false,
                &mut target,
                dep_track_point,
                false,
                true,
                calc_alg_context,
            );
        }
        if let Some(replay) = self
            .native_nominal_backend_replay
            .get(&individual_id)
            .cloned()
        {
            for &(concept, negated) in &replay.asserted_concepts {
                self.add_concept_to_individual(
                    concept,
                    negated,
                    &mut localiced_indi,
                    dep_track_point,
                    false,
                    true,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    break;
                }
            }
            for &(concept, negated) in replay.deterministic_cached_concepts.iter() {
                self.add_concept_to_individual_skip_and_processing(
                    concept,
                    negated,
                    localiced_indi,
                    dep_track_point,
                    true,
                    false,
                    false,
                    calc_alg_context,
                );
                if calc_alg_context.has_pending_signal() {
                    break;
                }
            }
            for &concept in &replay.deterministic_same_nominal_concepts {
                if calc_alg_context.has_pending_signal() {
                    break;
                }
                let mut target = localiced_indi;
                self.add_concept_to_individual(
                    concept,
                    false,
                    &mut target,
                    dep_track_point,
                    true,
                    true,
                    calc_alg_context,
                );
            }
            let native_expansion_blocked = !calc_alg_context.has_pending_signal()
                && replay.expansion_blocking_candidate
                && self.conf_allow_backend_successor_expansion_blocking
                && !calc_alg_context
                    .process_context()
                    .node(localiced_indi)
                    .has_processing_restriction_flags(
                        IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                    )
                && self.native_replay_concepts_synchronized(
                    localiced_indi,
                    &replay,
                    calc_alg_context,
                );
            let native_neighbour_blocked = !calc_alg_context.has_pending_signal()
                && replay.neighbour_expansion_blocking_candidate
                && self.conf_allow_backend_neighbour_expansion_blocking
                && !calc_alg_context
                    .process_context()
                    .node(localiced_indi)
                    .has_processing_restriction_flags(
                        IndividualProcessNode::PRF_INVALIDBLOCKINGORCACHING,
                    );
            if native_neighbour_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDNEIGHBOUREXPANSIONBLOCKED
                            | IndividualProcessNode::PRF_RETESTBACKENDSYNCHRONIZATIONDUEDIRECTMODIFIED,
                    );
            }
            if native_expansion_blocked {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(localiced_indi)
                    .add_processing_restriction_flags(
                        IndividualProcessNode::PRF_SYNCHRONIZEDBACKEND
                            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDSUCCESSOREXPANSIONBLOCKED
                            | IndividualProcessNode::PRF_SYNCHRONIZEDBACKENDINDIRECTNOMINALEXPANSIONBLOCKED,
                    );
            }
            self.activate_backend_individual_expansion_reuse(localiced_indi, calc_alg_context);
        }
    }

    pub fn add_concept_to_individual(
        &mut self,
        adding_concept: ConceptId,
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        if calc_alg_context.has_pending_signal() {
            return;
        }
        self.materialize_delayed_backend_nominal_individual_if_needed(
            *process_indi,
            calc_alg_context,
        );
        // With dependency building ON, an untracked insertion would poison
        // every clash analysis it later participates in (tracking ERROR) —
        // substitute the INDEPENDENT base dependency track point, exactly
        // Konclude's base-assertion tracking.
        //
        // CAUTION[ddb-soundness]: a NONE here on a RULE path (not a base
        // seed) means the caller's dependency threading is unported — the
        // substitution then paints a branch-dependent addition as
        // independent, and a clash over it traces to branching level 0 →
        // wrong root cancellation (measured: 12653 spurious=4 under DDB).
        // The diagnostic below surfaces such callers so their faithful track
        // points get threaded.
        if self.conf_build_dependencies
            && dependency_track_point.is_none()
            && self.ddb_analysis_dumps < 3
            && super::bridge_progress_enabled()
        {
            self.ddb_analysis_dumps += 1;
            eprintln!(
                "NONE-TP-ADD(single) c={} at:\n{}",
                calc_alg_context
                    .ontology_arenas()
                    .concept(adding_concept)
                    .get_concept_tag(),
                std::backtrace::Backtrace::force_capture()
            );
        }
        let dependency_track_point =
            if self.conf_build_dependencies && dependency_track_point.is_none() {
                calc_alg_context.get_or_create_base_dependency_track_point()
            } else {
                dependency_track_point
            };
        // KM_BRIDGE_WATCH_TAG=<tag>: print the call path of every POSITIVE
        // addition of that concept tag (provenance for over-derivation hunts).
        if let Some(wt) = super::bridge_watch_tag() {
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(adding_concept)
                .get_concept_tag();
            if tag == wt && !negate && self.ddb_analysis_dumps < 6 {
                self.ddb_analysis_dumps += 1;
                eprintln!(
                    "WATCH-TAG {} pos add to node {} at:\n{}",
                    wt,
                    calc_alg_context
                        .process_context()
                        .node(*process_indi)
                        .individual_node_id(),
                    std::backtrace::Backtrace::force_capture()
                );
            }
        }
        // KM_BRIDGE_WATCH_NEGTAG=<tag>: the negated-add twin of WATCH_TAG (e.g.
        // tag 1 negated = a ⊥ insertion), with the dependency track point id —
        // provenance for wrong-root-cancel hunts.
        if let Some(wt) = super::bridge_watch_negtag() {
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(adding_concept)
                .get_concept_tag();
            if tag == wt && negate && self.ddb_analysis_dumps < 6 {
                self.ddb_analysis_dumps += 1;
                let bt = std::backtrace::Backtrace::force_capture().to_string();
                let frames: Vec<&str> = bt
                    .lines()
                    .filter(|l| l.contains("konclude_ht::completion::u"))
                    .take(6)
                    .collect();
                eprintln!(
                    "WATCH-NEGTAG ¬{} add to node {} under tp={:?} via {}",
                    wt,
                    calc_alg_context
                        .process_context()
                        .node(*process_indi)
                        .individual_node_id(),
                    dependency_track_point,
                    frames.join(" <- ")
                );
            }
        }
        // KM_BRIDGE_WATCH_NODE=<id>: print the first ~24 POSITIVE NAMED-tag
        // additions to that node in arrival order with a short call path —
        // catches the ENTRY POINT of an over-derivation cascade.
        if let Some(wn) = super::bridge_watch_node() {
            let node_id = calc_alg_context
                .process_context()
                .node(*process_indi)
                .individual_node_id();
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(adding_concept)
                .get_concept_tag();
            if node_id == wn && !negate && (10..320).contains(&tag) && self.ddb_analysis_dumps < 24
            {
                self.ddb_analysis_dumps += 1;
                let bt = std::backtrace::Backtrace::force_capture().to_string();
                let frames: Vec<&str> = bt
                    .lines()
                    .filter(|l| l.contains("konclude_ht::completion::u"))
                    .take(3)
                    .collect();
                eprintln!("WATCH-NODE {wn} += {tag} via {}", frames.join(" <- "));
            }
        }
        // conProQueue = processIndi->getConceptProcessingQueue(true);
        // conLabelSet = processIndi->getReapplyConceptLabelSet(true);
        // W5: the create branch's arena allocation cannot run from the superseded
        // `&mut self` node getters (they return `Id::NONE`); route through the
        // context-threaded lazy getters (W3b/W8.1) that DO allocate.
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_concept_processing_queue(*process_indi, true);
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_reapply_concept_label_set(*process_indi);
        // KONCLUDE_ASSERT_X(dependencyTrackPoint / addingConcept) — debug asserts, elided.

        // conceptDescriptor = createConceptDescriptor(ctx);
        // conceptDescriptor->initConceptDescriptor(addingConcept, negate, dependencyTrackPoint);
        let concept_descriptor = self.create_concept_descriptor(calc_alg_context);
        self.init_concept_descriptor_fields(
            concept_descriptor,
            adding_concept,
            negate,
            dependency_track_point,
            calc_alg_context,
        );
        let mut reapply_it = CondensedReapplyQueueIterator::new();
        let contained = self.insert_concepts_to_individual_concept_set(
            concept_descriptor,
            dependency_track_point,
            process_indi,
            con_label_set,
            Some(&mut reapply_it),
            allow_initalization,
            calc_alg_context,
        );
        // C++ unwinds immediately on `throw CCalculationClashProcessingException`
        // inside `insertConceptsToIndividualConceptSet`. Never return
        // `concept_descriptor` to `rem_con_des` while a pending clash references
        // it, and never enqueue or reapply after a clash.
        if calc_alg_context.has_pending_signal() {
            return;
        }
        if !contained {
            // W3-DEFER[macro]: STATINC(CONCEPTSADDEDINDINODELABELSETCOUNT, ctx);
            self.stat_con_des_insertion_count += 1;
            self.add_blocking_core_concept(
                concept_descriptor,
                *process_indi,
                con_label_set,
                calc_alg_context,
            );
            self.set_individual_node_concept_label_set_modified(process_indi, calc_alg_context);
            // KONCLUDE-PORT-NOTE[overload]: the C++ `addConceptPreprocessedToProcessingQueue`
            // call here is the `bool allowPreprocessing` overload (cpp 27228) — ported as
            // the `…_skip` sibling (u04); the `cint64 bindingCount` overload keeps the bare name.
            self.add_concept_preprocessed_to_processing_queue_skip(
                concept_descriptor,
                dependency_track_point,
                con_pro_queue,
                *process_indi,
                allow_preprocessing,
                calc_alg_context,
                INVALID,
            );
            if reapply_it.has_next() {
                self.apply_reapply_queue_concepts_condensed_iterator(
                    *process_indi,
                    reapply_it,
                    calc_alg_context,
                );
            }
        } else {
            self.stat_con_des_contained_count += 1;
            self.release_concept_descriptor(concept_descriptor, calc_alg_context);
        }
    }

    /// Port of `addConceptToIndividualReturnConceptDescriptor`. cpp 26757–26782.
    pub fn add_concept_to_individual_return_concept_descriptor(
        &mut self,
        adding_concept: ConceptId,
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> ConDescId {
        self.materialize_delayed_backend_nominal_individual_if_needed(
            *process_indi,
            calc_alg_context,
        );
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_concept_processing_queue(*process_indi, true);
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_reapply_concept_label_set(*process_indi);
        // KONCLUDE_ASSERT_X(…) — debug asserts, elided.

        let concept_descriptor = self.create_concept_descriptor(calc_alg_context);
        self.init_concept_descriptor_fields(
            concept_descriptor,
            adding_concept,
            negate,
            dependency_track_point,
            calc_alg_context,
        );
        let mut reapply_it = CondensedReapplyQueueIterator::new();
        // NB: this variant does NOT branch on `contained` — it always treats the
        // concept as freshly inserted (the C++ ignores the return).
        self.insert_concepts_to_individual_concept_set(
            concept_descriptor,
            dependency_track_point,
            process_indi,
            con_label_set,
            Some(&mut reapply_it),
            allow_initalization,
            calc_alg_context,
        );
        if calc_alg_context.has_pending_signal() {
            return concept_descriptor;
        }
        self.stat_con_des_insertion_count += 1;

        // W3-DEFER[macro]: STATINC(CONCEPTSADDEDINDINODELABELSETCOUNT, ctx);
        self.add_blocking_core_concept(
            concept_descriptor,
            *process_indi,
            con_label_set,
            calc_alg_context,
        );
        self.set_individual_node_concept_label_set_modified(process_indi, calc_alg_context);
        // KONCLUDE-PORT-NOTE[overload]: `bool allowPreprocessing` overload (cpp 27228) → `…_skip` sibling.
        self.add_concept_preprocessed_to_processing_queue_skip(
            concept_descriptor,
            dependency_track_point,
            con_pro_queue,
            *process_indi,
            allow_preprocessing,
            calc_alg_context,
            INVALID,
        );
        if reapply_it.has_next() {
            self.apply_reapply_queue_concepts_condensed_iterator(
                *process_indi,
                reapply_it,
                calc_alg_context,
            );
        }
        concept_descriptor
    }

    // =======================================================================
    // Modification flags + label-set modification tests (cpp 26786–26802).
    // =======================================================================

    /// Port of `setIndividualNodeAncestorConnectionModified`. cpp 26786–26788.
    pub fn set_individual_node_ancestor_connection_modified(
        &mut self,
        indi: &mut NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // propagateIndividualNodeModified(indi, ctx);
        self.propagate_individual_node_modified(indi, calc_alg_context);
    }

    /// Port of `setIndividualNodeConceptLabelSetModified`. cpp 26790–26796.
    pub fn set_individual_node_concept_label_set_modified(
        &mut self,
        indi: &mut NodeId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_reapply_concept_label_set(*indi);
        let tag = {
            let process_context = calc_alg_context.process_context_mut();
            process_context
                .used_process_tagger_mut()
                .inc_concept_label_set_modification_tag();
            process_context
                .used_process_tagger()
                .get_current_concept_label_set_modification_tag()
        };
        calc_alg_context
            .process_context_mut()
            .label_set_mut(con_label_set)
            .modification_tag
            .update_concept_label_set_modification_tag(tag);
        calc_alg_context
            .base
            .set_min_modification_individual_candidate(*indi);
        self.propagate_individual_node_modified(indi, calc_alg_context);
    }

    /// Port of `isIndividualNodeConceptLabelSetModified`. cpp 26800–26802.
    pub fn is_individual_node_concept_label_set_modified(
        &mut self,
        indi: &mut NodeId,
        mod_tag: Cint64,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        let label_set = calc_alg_context
            .process_context()
            .node(*indi)
            .use_reapply_con_label_set;
        if label_set.is_none() {
            return false;
        }
        calc_alg_context
            .process_context()
            .label_set(label_set)
            .is_concept_label_set_modification_tag_up_to_date(mod_tag)
    }

    // =======================================================================
    // Concept-descriptor pool (cpp 26809–26824).
    // =======================================================================

    /// Port of `createConceptDescriptor`. cpp 26809–26817.
    pub fn create_concept_descriptor(
        &mut self,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> ConDescId {
        // processingDataBox = ctx->getUsedProcessingDataBox();
        // conDes = processingDataBox->takeRemainingConceptDescriptor();
        // if (!conDes) conDes = CObjectAllocator<CConceptDescriptor>::allocateAndConstruct(taskMemMan);
        // return conDes;
        let con_des = calc_alg_context
            .processing_data_box_mut()
            .take_remaining_concept_descriptor();
        if con_des == ConDescId::NONE {
            // KONCLUDE-PORT-NOTE[memory-pool]: the pool allocator becomes an arena
            // allocation from the per-test concept-descriptor arena.
            calc_alg_context
                .process_context_mut()
                .alloc_con_desc(super::super::process::descriptor::ConceptDescriptor::new())
        } else {
            con_des
        }
    }

    /// Port of `releaseConceptDescriptor`. cpp 26820–26824.
    pub fn release_concept_descriptor(
        &mut self,
        con_des: ConDescId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // conDes->clearNext();
        // processingDataBox = ctx->getUsedProcessingDataBox();
        // processingDataBox->addRemainingConceptDescriptor(conDes);
        calc_alg_context
            .process_context_mut()
            .release_con_desc_to_pool(con_des);
        calc_alg_context
            .processing_data_box_mut()
            .add_remaining_concept_descriptor(con_des);
    }

    // =======================================================================
    // addConceptsToIndividual linker overloads (cpp 26829, 27026, 27068, 27110)
    // + insertConceptsToIndividualConceptSet (cpp 26925).
    // =======================================================================

    /// Port of `addConceptsToIndividual(CSortedNegLinker<CConcept*>* conceptAddLinkerIt, …)`.
    /// cpp 26829–26869. The primary linker overload (keeps the bare name).
    /// KONCLUDE-PORT-NOTE[overload]: the `CSortedNegLinker<CConcept*>` chain →
    /// `&[NegLink<ConceptId>]` (head→tail). This overload (and ONLY this one)
    /// increments `conCount` and writes it back through `concept_count`.
    pub fn add_concepts_to_individual(
        &mut self,
        concept_add_linker_it: &[NegLink<ConceptId>],
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        concept_count: Option<&mut Cint64>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // Untracked-insertion substitution — see `add_concept_to_individual`
        // (including the CAUTION[ddb-soundness] note).
        if self.conf_build_dependencies
            && dependency_track_point.is_none()
            && self.ddb_analysis_dumps < 3
            && super::bridge_progress_enabled()
        {
            self.ddb_analysis_dumps += 1;
            eprintln!(
                "NONE-TP-ADD(multi n={}) at:\n{}",
                concept_add_linker_it.len(),
                std::backtrace::Backtrace::force_capture()
            );
        }
        let dependency_track_point =
            if self.conf_build_dependencies && dependency_track_point.is_none() {
                calc_alg_context.get_or_create_base_dependency_track_point()
            } else {
                dependency_track_point
            };
        // W8: route the node's concept queue + reapply label set through the
        // context-threaded lazy getters (W3b/W8.1) — the superseded `&mut self` node
        // getters return `Id::NONE` (they cannot run the arena allocation), so the
        // operand inserts below would otherwise hit no real label set. This mirrors
        // the W5 fix already applied to `add_concept_to_individual`.
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_concept_processing_queue(*process_indi, true);
        // KONCLUDE_ASSERT_X(dependencyTrackPoint) — elided.

        let mut con_count: Cint64 = 0;
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_reapply_concept_label_set(*process_indi);
        for link in concept_add_linker_it {
            if calc_alg_context.has_pending_signal() {
                break;
            }
            let concept = link.target;
            let con_neg = link.negated ^ negate;
            // KONCLUDE_ASSERT_X(concept) — elided.
            self.add_one_concept_to_individual_concept_set(
                concept,
                con_neg,
                process_indi,
                dependency_track_point,
                con_label_set,
                con_pro_queue,
                allow_preprocessing,
                allow_initalization,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                break;
            }
            con_count += 1;
        }
        if let Some(out) = concept_count {
            *out = con_count;
        }
    }

    /// Port of `addConceptsToIndividual(CConceptAssertionLinker* conceptAddLinkerIt, …)`.
    /// cpp 27026–27064. KONCLUDE-PORT-NOTE[overload]: the `CConceptAssertionLinker`
    /// chain → `&[NegLink<ConceptId>]`. NB this overload computes `conCount` but
    /// never increments it (the C++ loop has no `++conCount`), so `*conceptCount`
    /// is always written `0` — ported EXACTLY.
    pub fn add_concepts_to_individual_from_assertion_linker(
        &mut self,
        concept_add_linker_it: &[NegLink<ConceptId>],
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        concept_count: Option<&mut Cint64>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_concept_processing_queue(true);
        let con_count: Cint64 = 0; // C++ never increments conCount in this overload.
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_reapply_concept_label_set(true);
        for link in concept_add_linker_it {
            if calc_alg_context.has_pending_signal() {
                break;
            }
            let concept = link.target;
            let con_neg = link.negated ^ negate;
            self.add_one_concept_to_individual_concept_set(
                concept,
                con_neg,
                process_indi,
                dependency_track_point,
                con_label_set,
                con_pro_queue,
                allow_preprocessing,
                allow_initalization,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                break;
            }
        }
        if let Some(out) = concept_count {
            *out = con_count;
        }
    }

    /// Port of `addConceptsToIndividual(CXNegLinker<CConcept*>* conceptAddLinkerIt, …)`.
    /// cpp 27068–27106. KONCLUDE-PORT-NOTE[overload]: `CXNegLinker<CConcept*>` chain
    /// → `&[NegLink<ConceptId>]`. Same as the assertion-linker overload, this one
    /// also never increments `conCount`.
    pub fn add_concepts_to_individual_from_neg_linker(
        &mut self,
        concept_add_linker_it: &[NegLink<ConceptId>],
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        concept_count: Option<&mut Cint64>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_concept_processing_queue(true);
        let con_count: Cint64 = 0; // C++ never increments conCount in this overload.
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_reapply_concept_label_set(true);
        for link in concept_add_linker_it {
            if calc_alg_context.has_pending_signal() {
                break;
            }
            let concept = link.target;
            let con_neg = link.negated ^ negate;
            self.add_one_concept_to_individual_concept_set(
                concept,
                con_neg,
                process_indi,
                dependency_track_point,
                con_label_set,
                con_pro_queue,
                allow_preprocessing,
                allow_initalization,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                break;
            }
        }
        if let Some(out) = concept_count {
            *out = con_count;
        }
    }

    /// Port of `addConceptsToIndividual(CXSortedNegLinker<CConcept*>* conceptAddLinkerIt, …)`.
    /// cpp 27110–27148. KONCLUDE-PORT-NOTE[overload]: `CXSortedNegLinker<CConcept*>`
    /// chain → `&[NegLink<ConceptId>]`. Identical body to the `CXNegLinker` overload
    /// except the C++ reads `getData()` before the negation (immaterial); also never
    /// increments `conCount`.
    pub fn add_concepts_to_individual_from_sorted_neg_linker(
        &mut self,
        concept_add_linker_it: &[NegLink<ConceptId>],
        negate: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        concept_count: Option<&mut Cint64>,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        let con_pro_queue = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_concept_processing_queue(true);
        let con_count: Cint64 = 0; // C++ never increments conCount in this overload.
        let con_label_set = calc_alg_context
            .process_context_mut()
            .node_mut(*process_indi)
            .get_reapply_concept_label_set(true);
        for link in concept_add_linker_it {
            if calc_alg_context.has_pending_signal() {
                break;
            }
            let concept = link.target;
            let con_neg = link.negated ^ negate;
            self.add_one_concept_to_individual_concept_set(
                concept,
                con_neg,
                process_indi,
                dependency_track_point,
                con_label_set,
                con_pro_queue,
                allow_preprocessing,
                allow_initalization,
                calc_alg_context,
            );
            if calc_alg_context.has_pending_signal() {
                break;
            }
        }
        if let Some(out) = concept_count {
            *out = con_count;
        }
    }

    /// The shared inner body of the four `addConceptsToIndividual` linker overloads
    /// (the per-element create-descriptor / insert / not-contained / release block,
    /// cpp 26845–26864 and the byte-identical copies at 27041–27058 / 27083–27100 /
    /// 27125–27142). KONCLUDE-PORT-NOTE[overload]: factored out because the four C++
    /// overloads differ ONLY in their linker iteration; the per-concept work is
    /// literally identical. This is a port-internal helper, not a Konclude method.
    fn add_one_concept_to_individual_concept_set(
        &mut self,
        concept: ConceptId,
        con_neg: bool,
        process_indi: &mut NodeId,
        dependency_track_point: TrackPointId,
        con_label_set: LabelSetId,
        con_pro_queue: super::super::process::stubs::ConceptProcessingQueueId,
        allow_preprocessing: bool,
        allow_initalization: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // conceptDescriptor = createConceptDescriptor(ctx);
        // conceptDescriptor->initConceptDescriptor(concept, conNeg, dependencyTrackPoint);
        let concept_descriptor = self.create_concept_descriptor(calc_alg_context);
        self.init_concept_descriptor_fields(
            concept_descriptor,
            concept,
            con_neg,
            dependency_track_point,
            calc_alg_context,
        );
        let mut reapply_it = CondensedReapplyQueueIterator::new();
        let contained = self.insert_concepts_to_individual_concept_set(
            concept_descriptor,
            dependency_track_point,
            process_indi,
            con_label_set,
            Some(&mut reapply_it),
            allow_initalization,
            calc_alg_context,
        );
        // C++ unwinds immediately on clash inside `insertConceptsToIndividualConceptSet`.
        // Releasing `concept_descriptor` back to `rem_con_des` while a pending clash
        // references it lets the next linker iteration reuse and overwrite the live
        // clash descriptor in place, corrupting atomic clashes into bogus nogoods.
        if calc_alg_context.has_pending_signal() {
            return;
        }
        if !contained {
            self.stat_con_des_insertion_count += 1;
            // W3-DEFER[macro]: STATINC(CONCEPTSADDEDINDINODELABELSETCOUNT, ctx);
            self.add_blocking_core_concept(
                concept_descriptor,
                *process_indi,
                con_label_set,
                calc_alg_context,
            );
            self.set_individual_node_concept_label_set_modified(process_indi, calc_alg_context);
            // KONCLUDE-PORT-NOTE[overload]: the C++ `addConceptPreprocessedToProcessingQueue`
            // call here is the `bool allowPreprocessing` overload (cpp 27228) — ported as
            // the `…_skip` sibling (u04); the `cint64 bindingCount` overload keeps the bare name.
            self.add_concept_preprocessed_to_processing_queue_skip(
                concept_descriptor,
                dependency_track_point,
                con_pro_queue,
                *process_indi,
                allow_preprocessing,
                calc_alg_context,
                INVALID,
            );
            if reapply_it.has_next() {
                self.apply_reapply_queue_concepts_condensed_iterator(
                    *process_indi,
                    reapply_it,
                    calc_alg_context,
                );
            }
        } else {
            self.stat_con_des_contained_count += 1;
            self.release_concept_descriptor(concept_descriptor, calc_alg_context);
        }
    }

    /// Port of `insertConceptsToIndividualConceptSet`. cpp 26925–27021.
    /// KONCLUDE-PORT-NOTE[ownership]: `CConceptDescriptor*` → `ConDescId`,
    /// `CReapplyConceptLabelSet*` → `LabelSetId`,
    /// `CCondensedReapplyQueueIterator*` → `Option<&mut CondensedReapplyQueueIterator>`.
    pub fn insert_concepts_to_individual_concept_set(
        &mut self,
        concept_descriptor: ConDescId,
        dependency_track_point: TrackPointId,
        process_indi: &mut NodeId,
        con_label_set: LabelSetId,
        reapply_it: Option<&mut CondensedReapplyQueueIterator>,
        allow_initalization: bool,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) -> bool {
        // clashedConceptDescriptor = nullptr; clashedDependencyTrackPoint = nullptr;
        let mut clashed_concept_descriptor: ConDescId = Id::NONE;
        let mut clashed_dependency_track_point: TrackPointId = Id::NONE;

        // if (mConfConceptUnsatisfiabilitySaturatedTesting) {
        //   if (isConceptUnsatisfiabilitySaturated(conceptDescriptor->getConcept(), conceptDescriptor->isNegated(), ctx)) {
        //     clashConDesLinker = createClashedConceptDescriptor(nullptr, processIndi, conceptDescriptor, dependencyTrackPoint, ctx);
        //     throw CCalculationClashProcessingException(clashConDesLinker);
        //   }
        // }
        if self.conf_concept_unsatisfiability_saturated_testing {
            let con = calc_alg_context
                .process_context()
                .con_desc(concept_descriptor)
                .get_concept();
            let neg = calc_alg_context
                .process_context()
                .con_desc(concept_descriptor)
                .is_negated();
            if self.is_concept_unsatisfiability_saturated(con, neg, calc_alg_context) {
                let clash_con_des_linker = self.create_clashed_concept_descriptor(
                    Id::NONE,
                    process_indi,
                    concept_descriptor,
                    dependency_track_point,
                    calc_alg_context,
                );
                calc_alg_context.raise_clash(clash_con_des_linker);
                return false;
            }
        }

        // contained = conLabelSet->insertConceptGetClash(conceptDescriptor, dependencyTrackPoint,
        //                 reapplyIt, &clashedConceptDescriptor, &clashedDependencyTrackPoint);
        // W5: resolve the descriptor's real concept tag + negation against the arenas
        // (the label set cannot do it from `&mut self`), lift the label set out of the
        // arena so the `&ProcessContext` descriptor-negation resolver is free of the
        // `&mut` borrow, run the faithful clash insert, then restore the label set.
        let new_concept = calc_alg_context
            .process_context()
            .con_desc(concept_descriptor)
            .get_concept();
        let new_negated = calc_alg_context
            .process_context()
            .con_desc(concept_descriptor)
            .is_negated();
        let new_con_tag = calc_alg_context
            .ontology_arenas()
            .concept(new_concept)
            .get_concept_tag();
        let new_concept_identity =
            calc_alg_context.ontology_arenas().concept(new_concept) as *const _ as usize as Cint64;
        let watch_insert = super::bridge_watch_tag() == Some(new_con_tag) && !new_negated;
        if watch_insert {
            let dependency_track_point = calc_alg_context
                .process_context()
                .con_desc(concept_descriptor)
                .get_dependency_track_point();
            let dependency_branching_tag = dependency_track_point.is_some().then(|| {
                calc_alg_context
                    .process_context()
                    .track_point(dependency_track_point)
                    .get_branching_tag()
            });
            eprintln!(
                "WATCH-INSERT-TAG {} before node={} descriptor={} dependency={:?} branch={:?} allow_init={} at:\n{}",
                new_con_tag,
                calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .individual_node_id(),
                concept_descriptor.index(),
                dependency_track_point,
                dependency_branching_tag,
                allow_initalization,
                std::backtrace::Backtrace::force_capture(),
            );
        }
        // CReapplyConceptLabelSet::insertConceptGetClash prepends with
        // `mConceptDesLinker = conceptDescriptor->append(mConceptDesLinker)`.
        // Preserve that intrusive chain before lifting the label set out of
        // the process arena for the resolved tag/polarity lookup below.
        let previous_concept_descriptor = calc_alg_context
            .process_context()
            .label_set(con_label_set)
            .get_adding_sorted_concept_description_linker();
        calc_alg_context
            .process_context_mut()
            .con_desc_mut(concept_descriptor)
            .set_next(previous_concept_descriptor);
        let mut lifted_label_set = std::mem::replace(
            calc_alg_context
                .process_context_mut()
                .label_set_mut(con_label_set),
            ReapplyConceptLabelSet::default(),
        );
        let contained = {
            let pc = calc_alg_context.process_context();
            lifted_label_set.insert_concept_get_clash_resolved(
                concept_descriptor,
                new_concept,
                new_con_tag,
                new_negated,
                new_concept_identity,
                &|d| pc.con_desc(d).is_negated(),
                Some(&mut clashed_concept_descriptor),
                Some(&mut clashed_dependency_track_point),
            )
        };
        *calc_alg_context
            .process_context_mut()
            .label_set_mut(con_label_set) = lifted_label_set;
        if watch_insert {
            eprintln!(
                "WATCH-INSERT-TAG {} after node={} contained={}",
                new_con_tag,
                calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .individual_node_id(),
                contained,
            );
        }
        // The ls1 label set cannot resolve the stored descriptor's dependency
        // track point (`con_des_dep_track_point` is a ctx-less stub returning
        // NONE) — resolve it here, exactly the C++
        // `containedConDes->getDependencyTrackPoint()`. Without this every
        // insert-clash reported its contained partner UNTRACKED, which is a
        // tracking ERROR that aborted every `clashedBacktracking` analysis
        // (measured on ore_ont_541: ddb_marks=0, fallbacks=100%).
        if clashed_concept_descriptor.is_some() && clashed_dependency_track_point.is_none() {
            clashed_dependency_track_point = calc_alg_context
                .process_context()
                .con_desc(clashed_concept_descriptor)
                .get_dependency_track_point();
        }
        if !contained {
            if let Some(out) = reapply_it {
                *out = calc_alg_context
                    .process_context_mut()
                    .node_concept_reapply_iterator_by_tag(
                        *process_indi,
                        new_con_tag,
                        new_negated,
                        true,
                    );
            }
        }

        if !contained {
            // if (allowInitalization && !processIndi->getIndividualInitializationConcept())
            //     processIndi->setIndividualInitializationConcept(conceptDescriptor);
            if allow_initalization {
                let has_init = calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .individual_initialization_concept();
                if has_init == ConDescId::NONE {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(*process_indi)
                        .set_individual_initialization_concept(concept_descriptor);
                }
            }
            // nondeterministically = hasNondeterministicDependency(dependencyTrackPoint, ctx);
            let nondeterministically =
                self.has_nondeterministic_dependency(dependency_track_point, calc_alg_context);
            // if (conceptDescriptor->getConcept()->getOperatorCode() == CCMARKER)
            //   ctx->getProcessingDataBox()->getMarkerIndividualNodeHash(true)
            //       ->addMarkerIndividualNode(conceptDescriptor->getConcept(), processIndi, nondeterministically);
            let op_code = calc_alg_context
                .ontology_arenas()
                .concept(new_concept)
                .get_operator_code();
            // Record O(1) presence hints for cardinality concepts on this node
            // so `ht_atmost_fast_clash_check` / `ht_atleast_fast_clash_check`
            // skip scanning the label set whenever no opposing quantifier is
            // present.
            let card_hint_flags: Cint64 = if (!new_negated
                && op_code == super::super::model::op::CCATLEAST)
                || (new_negated && op_code == super::super::model::op::CCATMOST)
            {
                IndividualProcessNode::PRF_HAS_ATLEAST_CONCEPT
            } else if !new_negated && op_code == super::super::model::op::CCATMOST {
                let p = calc_alg_context
                    .ontology_arenas()
                    .concept(new_concept)
                    .get_parameter();
                if p <= 0 {
                    IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
                        | IndividualProcessNode::PRF_HAS_ZERO_ATMOST_CONCEPT
                } else {
                    IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
                }
            } else if new_negated && op_code == super::super::model::op::CCATLEAST {
                let p = calc_alg_context
                    .ontology_arenas()
                    .concept(new_concept)
                    .get_parameter();
                if p <= 1 {
                    IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
                        | IndividualProcessNode::PRF_HAS_ZERO_ATMOST_CONCEPT
                } else {
                    IndividualProcessNode::PRF_HAS_ATMOST_CONCEPT
                }
            } else {
                0
            };
            if card_hint_flags != 0 {
                calc_alg_context
                    .process_context_mut()
                    .node_mut(*process_indi)
                    .add_processing_restriction_flags(card_hint_flags);
            }
            // Value-singleton carriers represent a single global data value
            // (analogous to nominals): mark the node so it can never block,
            // be blocked, or be cached, and immediately unblock any node that
            // was already blocked by it.
            if !new_negated && self.is_singleton_concept(new_concept) {
                let loc = self.get_localized_individual(*process_indi, false, calc_alg_context);
                *process_indi = loc;
                let already_marked = calc_alg_context
                    .process_context()
                    .node(loc)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                    );
                if !already_marked {
                    calc_alg_context
                        .process_context_mut()
                        .node_mut(loc)
                        .add_processing_restriction_flags(
                            IndividualProcessNode::PRF_VALUESINGLETONINDINODE,
                        );
                    self.eliminiate_blocked_individuals(loc, calc_alg_context);
                }
                if !self.pending_singleton_concepts.contains(&new_concept) {
                    self.pending_singleton_concepts.push(new_concept);
                }
            }
            // Late reverse at-most arrival on an ancestor-saturation-cached
            // successor: if `≤n S.C` / `¬≥n S.C` is added to a frozen child
            // whose ancestor is an `S`-neighbour, abolish the ancestor
            // saturation block so `apply_atmost_rule` runs on the child.
            if ((!new_negated && op_code == super::super::model::op::CCATMOST)
                || (new_negated && op_code == super::super::model::op::CCATLEAST))
                && calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHED,
                    )
                && !calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .has_partial_processing_restriction_flags(
                        IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                    )
            {
                let atmost_role = calc_alg_context
                    .ontology_arenas()
                    .concept(new_concept)
                    .get_role();
                if atmost_role.is_some() {
                    let mut cur = *process_indi;
                    let anc = self.get_ancestor_individual(&mut cur, calc_alg_context);
                    if anc.is_some() {
                        let anc_id = calc_alg_context
                            .process_context()
                            .node(anc)
                            .individual_node_id();
                        if calc_alg_context
                            .process_context_mut()
                            .node_has_role_successor_to_individual_id(
                                cur,
                                atmost_role,
                                anc_id,
                                true,
                            )
                        {
                            let loc = self.get_localized_individual(cur, false, calc_alg_context);
                            calc_alg_context
                                .process_context_mut()
                                .node_mut(loc)
                                .add_processing_restriction_flags(
                                    IndividualProcessNode::PRF_ANCESTORSATURATIONBLOCKINGCACHEDABOLISHED,
                                );
                            self.add_individual_to_processing_queue(loc, calc_alg_context);
                            *process_indi = loc;
                        }
                    }
                }
            }
            if op_code == super::super::model::op::CCMARKER {
                let marker_hash = calc_alg_context.marker_individual_node_hash(true);
                MarkerIndividualNodeHash::add_marker_individual_node(
                    calc_alg_context.process_context_mut(),
                    marker_hash,
                    new_concept,
                    *process_indi,
                    nondeterministically,
                );
            }
            //
            // if (mConfOccurrenceStatisticsCollecting && mOptCollectOccurrenceStatistics)
            //   mOccStatsCacheHandler->incConceptInstanceOccurrencceStatistics(
            //       conceptDescriptor->getConcept(), nondeterministically, processIndi->getNominalIndividual() == nullptr);
            if self.conf_occurrence_statistics_collecting && self.opt_collect_occurrence_statistics
            {
                let concept_id = calc_alg_context
                    .ontology_arenas()
                    .concept(new_concept)
                    .get_concept_tag();
                let concept_count = calc_alg_context.ontology_arenas().concept_count();
                let role_count = calc_alg_context.ontology_arenas().role_count();
                let deterministic_count = if nondeterministically { 0 } else { 1 };
                let nondeterministic_count = if nondeterministically { 1 } else { 0 };
                let individual_count = if calc_alg_context
                    .process_context()
                    .node(*process_indi)
                    .nominal_individual()
                    .is_some()
                {
                    1
                } else {
                    0
                };
                let existential_count = if individual_count == 0 { 1 } else { 0 };
                calc_alg_context
                    .occurrence_statistics_cache_handler_mut()
                    .inc_concept_instance_occurrencce_statistics(
                        concept_id,
                        concept_count,
                        role_count,
                        deterministic_count,
                        nondeterministic_count,
                        individual_count,
                        existential_count,
                    );
            }
        }

        // if (contained && clashedConceptDescriptor) {
        //   clashConDesLinker = createClashedConceptDescriptor(nullptr, processIndi, clashedConceptDescriptor, clashedDependencyTrackPoint, ctx);
        //   clashConDesLinker = createClashedConceptDescriptor(clashConDesLinker, processIndi, conceptDescriptor, dependencyTrackPoint, ctx);
        //   throw CCalculationClashProcessingException(clashConDesLinker);
        // }
        if contained && clashed_concept_descriptor != ConDescId::NONE {
            // Faithful two-link clash chain (cpp): one `CClashedConceptDescriptor`
            // for the CONTAINED descriptor, one for the NEW one, chained; then the
            // pending-signal stand-in for the throw.
            let mut clash = self.create_clashed_concept_descriptor(
                Id::NONE,
                process_indi,
                clashed_concept_descriptor,
                clashed_dependency_track_point,
                calc_alg_context,
            );
            clash = self.create_clashed_concept_descriptor(
                clash,
                process_indi,
                concept_descriptor,
                dependency_track_point,
                calc_alg_context,
            );
            calc_alg_context.raise_clash(clash);
        }

        // (the large commented-out biotop/amount-of-substance debug block in the C++ is
        //  dead debug code and is intentionally not ported.)
        contained
    }

    // -----------------------------------------------------------------------
    // Port-internal helper: `CConceptDescriptor::initConceptDescriptor`.
    // -----------------------------------------------------------------------

    /// KONCLUDE-PORT-NOTE[api]: `conceptDescriptor->initConceptDescriptor(concept, negate,
    /// depTrackPoint)` (cpp `CConceptDescriptor::initConceptDescriptor` =
    /// `initNegLinker(concept,negated)` + `initDependencyTracker(depTrackPoint)`) is a
    /// W2-deferred `CConceptDescriptor` derived method (descriptor.rs leaves it pending
    /// because the derived form also computes terminology tags). This unit only needs
    /// the field-init effect, so it writes the public descriptor fields directly through
    /// the arena accessor (the same convention u25 uses for wrapper-less node fields).
    pub(super) fn init_concept_descriptor_fields(
        &mut self,
        concept_descriptor: ConDescId,
        concept: ConceptId,
        negate: bool,
        dependency_track_point: TrackPointId,
        calc_alg_context: &mut CalculationAlgorithmContextBase,
    ) {
        // DDB diagnostics: an untracked descriptor poisons every clash
        // analysis it joins (tracking ERROR). Print the first offenders WITH
        // the call path so the untracked creator can be closed.
        if self.conf_build_dependencies
            && dependency_track_point.is_none()
            && self.ddb_analysis_dumps < 3
            && super::bridge_progress_enabled()
        {
            self.ddb_analysis_dumps += 1;
            let tag = calc_alg_context
                .ontology_arenas()
                .concept(concept)
                .get_concept_tag();
            eprintln!(
                "UNTRACKED-CONDES c={}{} at:\n{}",
                if negate { "¬" } else { "" },
                tag,
                std::backtrace::Backtrace::force_capture()
            );
        }
        let cd = calc_alg_context
            .process_context_mut()
            .con_desc_mut(concept_descriptor);
        cd.concept = concept; // initNegLinker data
        cd.negated = negate; // initNegLinker negation
        cd.next = ConDescId::NONE; // initNegLinker next = nullptr
        cd.dep_track_point = dependency_track_point; // initDependencyTracker
    }
}

#[cfg(test)]
mod r2_mutant_and_invariant_tests {
    use std::sync::Arc;

    use super::super::super::model::individual::{Individual, ReverseRoleAssertion, RoleAssertion};
    use super::super::super::model::role::Role;
    use super::super::super::model::substrate::{Cint64, Id, NegLink};
    use super::super::super::model::{IndividualId, RoleId};
    use super::super::super::process::node::{IndividualProcessNode, IndividualType};
    use super::super::super::process::NodeId;
    use super::super::algorithm::{CompletionTaskHandleAlgorithm, NativeNominalBackendReplay};
    use super::super::context::CalculationAlgorithmContextBase;
    use crate::fxhash::FxHashMap as HashMap;

    fn mk_role(ctx: &mut CalculationAlgorithmContextBase) -> RoleId {
        let mut r = Role::new();
        let tag = ctx.ontology_arenas().role_count() as Cint64 + 2;
        r.set_role_tag(tag);
        let id = ctx.ontology_arenas_mut().alloc_role(r);
        ctx.ontology_arenas_mut()
            .role_mut(id)
            .indirect_super_roles
            .push(NegLink {
                target: id,
                negated: false,
            });
        id
    }

    fn alloc_nominal(
        ctx: &mut CalculationAlgorithmContextBase,
        tag: Cint64,
    ) -> (IndividualId, NodeId) {
        let ind = ctx
            .ontology_arenas_mut()
            .alloc_individual(Individual::new(tag));
        let node = ctx
            .process_context_mut()
            .alloc_node(IndividualProcessNode::new(Id::NONE));
        ctx.process_context_mut()
            .node_mut(node)
            .set_individual_node_id(-tag)
            .set_individual_type(IndividualType::Nominal)
            .set_nominal_individual(ind);
        ctx.processing_data_box_mut()
            .individual_process_node_vector_mut()
            .set_data(-tag, node);
        (ind, node)
    }

    /// Kills `A56_M05_u36_revert_widened_asserted_edge`.
    #[test]
    fn u36_native_asserted_role_edge_covers_subroles_and_inverses() {
        let _test_env = crate::test_env::read();
        let mut algo = CompletionTaskHandleAlgorithm::new();
        let mut ctx = CalculationAlgorithmContextBase::new();

        let r = mk_role(&mut ctx);
        let s = mk_role(&mut ctx);
        let inv_s = mk_role(&mut ctx);
        let unrelated = mk_role(&mut ctx);
        // r ⊑ s and r⁻ ⊑ inv_s (so indirect_super_roles of r carries (s, false) and (inv_s, true)).
        ctx.ontology_arenas_mut()
            .role_mut(r)
            .indirect_super_roles
            .push(NegLink {
                target: s,
                negated: false,
            });
        ctx.ontology_arenas_mut()
            .role_mut(r)
            .indirect_super_roles
            .push(NegLink {
                target: inv_s,
                negated: true,
            });

        let (ind_a, node_a) = alloc_nominal(&mut ctx, 10);
        let (ind_b, node_b) = alloc_nominal(&mut ctx, 20);
        let (_ind_c, _node_c) = alloc_nominal(&mut ctx, 30);

        // 1. Sub-role forward on node_a's assertion_role_assertions: r(a, b) implies s(a, b).
        ctx.process_context_mut()
            .node_mut(node_a)
            .set_assertion_role_assertions(vec![RoleAssertion {
                role: r,
                individual: ind_b,
            }]);
        assert!(
            algo.native_asserted_role_edge(node_a, s, 20, &ctx),
            "forward sub-role r(a,b) must satisfy native_asserted_role_edge(a, s, b)"
        );
        assert!(
            !algo.native_asserted_role_edge(node_a, unrelated, 20, &ctx),
            "unrelated role must return false"
        );

        // 2. Inverse reverse on node_b's reverse_assertion_role_assertions: r(a, b) implies inv_s(b, a).
        ctx.process_context_mut()
            .node_mut(node_b)
            .set_reverse_assertion_role_assertions(vec![ReverseRoleAssertion {
                individual: ind_a,
                role: r,
                role_assertion: r.raw,
            }]);
        assert!(
            algo.native_asserted_role_edge(node_b, inv_s, 10, &ctx),
            "reverse assertion r(a,b) must satisfy native_asserted_role_edge(b, inv_s, a)"
        );

        // 3. Forward fallback scan of `replay.role_assertions` when the process
        //    node's own assertion vectors are empty.
        let mut replay_map: HashMap<Cint64, NativeNominalBackendReplay> = HashMap::default();
        let mut rep_a = NativeNominalBackendReplay::default();
        rep_a.role_assertions.push((r, 30)); // r(a, c) stored on a's replay journal
        replay_map.insert(10, rep_a);
        replay_map.insert(30, NativeNominalBackendReplay::default());
        algo.native_nominal_backend_replay = Arc::new(replay_map);

        assert!(
            algo.native_asserted_role_edge(node_a, s, 30, &ctx),
            "forward replay.role_assertions fallback must recognize r(a,c) |= s(a,c)"
        );
    }

    /// Kills `A56_M04_u35_skip_dest_materialize` for BOTH
    /// `create_individual_node_disjoint_roles_links` and
    /// `create_individual_node_negation_link`.
    /// Source has no unmaterialized assertions; only `destination_indi` carries
    /// an unmaterialized reverse role assertion `r(source, dest)` behind backend
    /// blocking. Skipping destination materialization misses the clash.
    #[test]
    fn u35_disjoint_and_negation_link_checks_materialize_destination_assertions() {
        let _test_env = crate::test_env::read();
        for use_negation_link in [false, true] {
            let mut algo = CompletionTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let r = mk_role(&mut ctx);
            let (ind_src, mut node_src) = alloc_nominal(&mut ctx, 10);
            let (_ind_dst, mut node_dst) = alloc_nominal(&mut ctx, 20);

            // Mark source already materialized (no pending assertions on source),
            // while destination still has an unmaterialized reverse assertion r(src, dst)
            // behind backend neighbour blocking.
            ctx.process_context_mut()
                .node_mut(node_src)
                .set_role_assertions_initialized(true)
                .set_reverse_role_assertions_initialized(true);
            ctx.process_context_mut()
                .node_mut(node_dst)
                .set_role_assertions_initialized(false)
                .set_reverse_role_assertions_initialized(false)
                .set_reverse_assertion_role_assertions(vec![ReverseRoleAssertion {
                    individual: ind_src,
                    role: r,
                    role_assertion: r.raw,
                }]);

            let mut replay_map: HashMap<Cint64, NativeNominalBackendReplay> = HashMap::default();
            let mut rep_src = NativeNominalBackendReplay::default();
            rep_src.association_present = true;
            let mut rep_dst = NativeNominalBackendReplay::default();
            rep_dst.association_present = true;
            replay_map.insert(10, rep_src);
            replay_map.insert(20, rep_dst);
            algo.native_nominal_backend_replay = Arc::new(replay_map);

            let tp = ctx.get_or_create_base_dependency_track_point();
            if use_negation_link {
                algo.create_individual_node_negation_link(&mut node_src, &mut node_dst, r, tp, &mut ctx);
            } else {
                algo.create_individual_node_disjoint_roles_links(
                    &mut node_src,
                    &mut node_dst,
                    &[NegLink {
                        target: r,
                        negated: false,
                    }],
                    tp,
                    &mut ctx,
                );
            }
            assert!(
                matches!(ctx.pending_signal(), super::super::clash::CalcSignal::Clash(_)),
                "expected clash when destination carries unmaterialized reverse assertion (negation_link={use_negation_link})"
            );
        }
    }

    /// Kills `A56_M06_u15_drop_pending_signal_guard` in BOTH the forward and
    /// reverse transferred-assertion loops of `u15::merge_individual_node_into`.
    /// When the first transferred assertion triggers a clash against an existing
    /// negation link on the merge survivor, the pending-signal guard must abort
    /// immediately without installing the second assertion.
    #[test]
    fn u15_merge_aborts_transferred_role_assertions_after_first_clash() {
        let _test_env = crate::test_env::read();
        for reverse_loop in [false, true] {
            let mut algo = CompletionTaskHandleAlgorithm::new();
            let mut ctx = CalculationAlgorithmContextBase::new();

            let r = mk_role(&mut ctx);
            let s = mk_role(&mut ctx);
            let (_ind_into, mut merge_into) = alloc_nominal(&mut ctx, 10);
            let (_ind_merged, merged) = alloc_nominal(&mut ctx, 20);
            let (ind_c, mut node_c) = alloc_nominal(&mut ctx, 30);
            let (ind_d, mut node_d) = alloc_nominal(&mut ctx, 40);

            let tp = ctx.get_or_create_base_dependency_track_point();
            if !reverse_loop {
                // Install ¬r(merge_into, c) so transferring r(merged, c) clashes first;
                // s(merged, d) must NOT be installed afterwards.
                algo.create_individual_node_negation_link(
                    &mut merge_into,
                    &mut node_c,
                    r,
                    tp,
                    &mut ctx,
                );
                assert!(!ctx.has_pending_signal());
                ctx.process_context_mut()
                    .node_mut(merged)
                    .set_assertion_role_assertions(vec![
                        RoleAssertion {
                            role: r,
                            individual: ind_c,
                        },
                        RoleAssertion {
                            role: s,
                            individual: ind_d,
                        },
                    ]);
            } else {
                // Install ¬r(c, merge_into) so transferring reverse r(c, merged) clashes first;
                // reverse s(d, merged) must NOT be installed afterwards.
                algo.create_individual_node_negation_link(
                    &mut node_c,
                    &mut merge_into,
                    r,
                    tp,
                    &mut ctx,
                );
                assert!(!ctx.has_pending_signal());
                ctx.process_context_mut()
                    .node_mut(merged)
                    .set_reverse_assertion_role_assertions(vec![
                        ReverseRoleAssertion {
                            individual: ind_c,
                            role: r,
                            role_assertion: r.raw,
                        },
                        ReverseRoleAssertion {
                            individual: ind_d,
                            role: s,
                            role_assertion: s.raw,
                        },
                    ]);
            }

            algo.merge_individual_node_into(merge_into, merged, tp, &mut ctx);
            assert!(
                matches!(ctx.pending_signal(), super::super::clash::CalcSignal::Clash(_)),
                "first transferred assertion must raise a clash (reverse_loop={reverse_loop})"
            );
            if !reverse_loop {
                assert!(
                    algo.get_individual_node_link(&mut merge_into, &mut node_d, s, &mut ctx)
                        .is_none(),
                    "second forward assertion must NOT be installed after clash"
                );
            } else {
                assert!(
                    algo.get_individual_node_link(&mut node_d, &mut merge_into, s, &mut ctx)
                        .is_none(),
                    "second reverse assertion must NOT be installed after clash"
                );
            }
        }
    }
}
