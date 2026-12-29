//! `process::context` — the per-satisfiability-test arena-owning container.
//!
//! Port of Konclude `Source/Reasoner/Kernel/Process/CProcessContext.{h,cpp}`
//! (`CProcessContext : public CTaskContext`) and its concrete
//! `CProcessContextBase`. In Konclude this object IS the per-test ownership root:
//! it holds `CProcessMemoryPoolAllocationManager* mUsedMemMan`, the pool from
//! which EVERY per-test object (`CIndividualProcessNode`, the descriptors, the
//! dependency nodes, the satellites, …) is bump-allocated, plus the process
//! tagger and the statistics gatherer. The `CProcessingDataBox`'s
//! `mIndividualProcessNodeVector` and friends only TRACK (hold `*`s into) those
//! pooled objects — they are not the storage. When a test ends the pool is reset
//! and every object dies at once; backtracking rewinds to a saved watermark.
//!
//! The static `CConcept`/`CRole`/`CIndividual`/`CVariable` do NOT live here:
//! they are the terminology (TBox/RBox), shared read-only across all tests. They
//! get their own `OntologyArenas` (see `model::ontology`).
//!
//! KONCLUDE-PORT-NOTE[ownership]: this is the concrete realisation of the global
//! substrate decision (`model/substrate.rs`) and of the deferred "task context
//! owns the arenas" note. Konclude's single typeless memory pool becomes one
//! typed `Arena<T>` per per-test object kind, each indexed by the matching
//! `Id<T>` already aliased in `process/mod.rs`. A raw `CXxx*` is an `Id<T>`; a
//! pool allocation is `Arena::push`; a pool reset / backtrack is
//! `Arena::truncate_to(watermark)`.
//!
//! KONCLUDE-PORT-NOTE[memory-pool]: the C++ `mUsedMemMan` pool allocator is gone
//! as a runtime object; the `Arena<T>` fields ARE the pool, split by type so the
//! port keeps the typed-id safety. The tagger / stats / scheduler handles that
//! `CProcessContext` also carries stay opaque `Cint64` for now (filled when those
//! subsystems are ported).
//!
//! ## Accessor convention (the C++ pointer-deref replacement)
//!
//! Every C++ `obj->method()` where `obj` is a pool pointer becomes, in the port,
//! a two-step `ctx.<arena>(id).method()`: resolve the `Id<T>` against the arena
//! to borrow the object, then call the method on it. Each arena exposes a trio:
//!
//! | C++                              | Rust (port)                          |
//! |----------------------------------|--------------------------------------|
//! | `indi->getX()`                   | `ctx.node(id).get_x()`               |
//! | `indi->setX(v)` (mutating)       | `ctx.node_mut(id).set_x(v)`          |
//! | `new CIndividualProcessNode(…)`  | `ctx.alloc_node(IndividualProcessNode::new(…))` |
//!
//! The trio names per arena are `node/node_mut/alloc_node`,
//! `con_desc/con_desc_mut/alloc_con_desc`, `dep_node/dep_node_mut/alloc_dep_node`,
//! and so on (one consistent stem per object kind, listed in the impl below).

#![allow(dead_code)]

use crate::fxhash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::sync::OnceLock;

fn saturation_label_copy_threshold() -> usize {
    static THRESHOLD: OnceLock<usize> = OnceLock::new();
    *THRESHOLD.get_or_init(|| {
        std::env::var("KM_SAT_LABEL_COPY_THRESHOLD")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .filter(|value| *value > 0)
            // Below 192, ORE1194 avoids the 20 GiB copy-map cliff. The inherited
            // layer implementation checkpoints every eight chunks, so 128 keeps
            // physical sharing without the formerly linear lookup penalty.
            .unwrap_or(128)
    })
}

use super::super::model::substrate::{Arena, ChunkedArena, Cint64, Id, NegLink, INVALID};
use super::super::model::{ConceptId, RoleId};

use super::analized_concept_expansion::{
    AnalizedConceptExpansionLinker, AnalizedConceptExpansionLinkerId,
    IndividualNodeAnalizedConceptExpansionData, IndividualNodeAnalizedConceptExpansionDataId,
};
use super::backend_sync::{BackendSyncDataId, IndividualNodeBackendCacheSynchronisationData};
use super::dependency::{
    BranchTreeNode, BranchingInstruction, DependencyLink, DependencyNode, DependencyTrackPoint,
};
use super::descriptor::{ClashDescriptor, ConceptDescriptor, ConceptProcessDescriptor};
use super::edge::{DisjointEdge, DistinctEdge, IndividualLinkEdge};
use super::grounding_hash::{
    ConceptNominalSchemaGroundingData, ConceptNominalSchemaGroundingDataId,
    ConceptNominalSchemaGroundingHash, ConceptNominalSchemaGroundingHashId,
};
use super::individual_process_linker::{
    IndividualProcessNodeLinker, IndividualProcessNodeLinkerId,
};
use super::marker_hash::{
    MarkerIndividualNodeData, MarkerIndividualNodeDataId, MarkerIndividualNodeHash,
    MarkerIndividualNodeHashData, MarkerIndividualNodeHashId,
};
use super::node::IndividualProcessNode;
use super::node_resolution::ProcessTagger;
use super::node_switch_history::{NodeSwitchHistory, NodeSwitchHistoryId};
use super::rs1::{RoleSuccessorIterator, RoleSuccessorLinkIterator};
use super::sat_block::IndividualNodeSaturationBlockingData;
use super::sat_exp_store::{
    IndividualNodeSatisfiableExpandingCacheStoringData,
    IndividualNodeSatisfiableExpandingCacheStoringDataId,
};
use super::sat_linker::{
    IndividualSaturationProcessNodeLinker, IndividualSaturationProcessNodeLinkerId,
};
use super::sat_node::IndividualSaturationProcessNode;
use super::sat_nominal::{
    SaturationInfluencedNominalSet, SaturationInfluencedNominalSetId,
    SaturationNominalConnectionType, SaturationNominalDependentNodeData,
    SaturationNominalDependentNodeDataId, SaturationNominalDependentNodeHash,
    SaturationNominalDependentNodeHashId,
};
use super::sat_queue::{
    CriticalIndividualNodeConceptTestSet, CriticalIndividualNodeConceptTestSetId,
    CriticalIndividualNodeProcessingQueue, CriticalIndividualNodeProcessingQueueId,
    CriticalSaturationConceptQueue, CriticalSaturationConceptQueueId,
    CriticalSaturationConceptQueueType, CriticalSaturationConceptTypeQueues,
    CriticalSaturationConceptTypeQueuesId,
    SaturationSuccessorExtensionIndividualNodeProcessingQueue,
    SaturationSuccessorExtensionIndividualNodeProcessingQueueId,
};
use super::sat_ref::ExtendedConceptReferenceLinkingData;
use super::satellites::{
    AdditionalDesDepMapRef, AdditionalMapSlot, BranchingMergingProcessingRestrictionSpecification,
    ConceptDescriptorDependencyReapplyData, CoreConceptDescriptor, CoreConceptDescriptorId,
    LabelSetMapAlias, ReapplyConceptLabelSet, ReapplyRoleSuccessorHash,
};
use super::stubs::{
    ATMOSTReactivationDataId, AdditionalDataAssertionsLinkerId,
    AdditionalProcessDataAssertionsLinker, AdditionalProcessRoleAssertionsLinker,
    AdditionalRoleAssertionsLinkerId, BranchingMergingIndividualNodeCandidateLinker,
    CandidateLinkerId, DatatypesValueSpaceData, DatatypesValueSpaceDataId, IndiSatBlockDataId,
    ProcessAssertedDataLiteralLinker, ProcessAssertedDataLiteralLinkerId,
    SuccessorIndividualATMOSTReactivationData,
};
use super::{
    BranchInstrId, BranchNodeId, ClashDescId, ConDescId, ConProcDescId, DepLinkId, DependencyId,
    DisjointEdgeId, DistinctEdgeId, EdgeId, LabelSetId, NodeId, RestrictionSpecId, RoleSuccHashId,
    SatNodeId, TrackPointId,
};

// --- W2.7 satellite arenas: variable-binding-path subsystem ---
use super::varbind::{
    VarBindingDescriptorId, VarBindingId, VarBindingPathDescriptorId, VarBindingPathId,
    VarBindingPathJoiningDataId, VarBindingPathSetId, VarBindingTriggerLinkerId, VariableBinding,
    VariableBindingDescriptor, VariableBindingPath, VariableBindingPathDescriptor,
    VariableBindingPathJoiningData, VariableBindingPathJoiningHash,
    VariableBindingPathJoiningHashId, VariableBindingPathMergingHash,
    VariableBindingPathMergingHashId, VariableBindingPathSet, VariableBindingTriggerHash,
    VariableBindingTriggerHashId, VariableBindingTriggerLinker,
};
// --- W2.7 satellite arenas: distinct / connection-successor / disjoint-role ---
use super::distinct::{
    ConnectionSuccessorCorrectionHash, ConnectionSuccessorCorrectionHashId, ConnectionSuccessorSet,
    ConnectionSuccessorSetId, ConnectionSuccessorSetIterator, DisjointSuccessorRoleHash,
    DisjointSuccessorRoleHashId, DistinctHash, DistinctHashId,
};
// --- W2.7 satellite arenas: reapply / signature-blocking / incremental-expansion ---
use super::reapply_sat::{
    BlockingAltDataId, BlockingAlternativeSignatureBlockingCandidateData, BlockingTestDataId,
    CondensedReapplyConceptDescriptor, CondensedReapplyConceptDescriptorId,
    CondensedReapplyQueueIterator, IncrementalExpansionDataId, IndividualNodeBlockingTestData,
    IndividualNodeIncrementalExpansionData, LabelSetMapEntry, ReapplyConceptDescriptor,
    ReapplyConceptDescriptorId, SigBlockCandHashId, SignatureBlockingCandidateHash,
};
use super::rs1::ReapplyQueueIterator;
// --- u15 merge / nominal-expansion satellites ---
use super::distinct::DisjointSuccessorRoleIterator;
use super::merging_hash::{IndividualMergingHash, IndividualMergingHashId};
use super::nominal_conn::{
    SaturationIndividualNodeNominalHandlingData, SaturationIndividualNodeNominalHandlingDataId,
    SuccessorConnectedNominalSet, SuccessorConnectedNominalSetId,
};
use super::queues::{
    ConceptProcessingQueue, ConceptProcessingQueueId, IndividualConceptBatchProcessingQueue,
    IndividualConceptBatchProcessingQueueId, IndividualCustomPriorityProcessingQueue,
    IndividualCustomPriorityProcessingQueueId, IndividualDepthProcessingQueue,
    IndividualDepthProcessingQueueId, IndividualLinkerRotationProcessingQueue,
    IndividualLinkerRotationProcessingQueueId, IndividualProcessNodeDescriptor,
    IndividualProcessNodeDescriptorId, IndividualProcessingQueue, IndividualProcessingQueueId,
    IndividualReactivationProcessingQueue, IndividualReactivationProcessingQueueId,
    IndividualUnsortedProcessingQueue, IndividualUnsortedProcessingQueueId,
};
use super::reactivation::{
    NominalCachingLossReactivationData, NominalCachingLossReactivationDataId,
    NominalCachingLossReactivationHash, NominalCachingLossReactivationHashId,
};
use super::referred_tracking::{
    ReferredIndividualTrackingVector, ReferredIndividualTrackingVectorId,
};
use super::role_backward_prop::{
    BackwardPropagationLink, BackwardPropagationLinkId, BackwardPropagationReapplyDescriptor,
    BackwardPropagationReapplyDescriptorId, RoleBackwardPropagationHash,
    RoleBackwardPropagationHashData, RoleBackwardPropagationHashId,
};
use super::succ_role_hash::{
    SuccessorIterator, SuccessorRoleHash, SuccessorRoleHashId, SuccessorRoleIterator,
};
use super::unsat_retrieval::{
    IndividualNodeUnsatisfiableOccurenceCacheRetrievalData,
    IndividualNodeUnsatisfiableOccurenceCacheRetrievalDataId,
};
// --- W3b node-owned binding-set container hashes ---
use super::backend_control::{
    BackendNeighbourExpansionControllingData, BackendNeighbourExpansionControllingDataId,
};
use super::binding_hash::{
    ConceptPropagationBindingSetHash, ConceptPropagationBindingSetHashId,
    ConceptVariableBindingPathSetHash, ConceptVariableBindingPathSetHashId,
};
use super::blocking_follow::{BlockingFollowSet, BlockingFollowSetId};
use super::branching_tree::{BranchingTree, BranchingTreeId};
use super::concept_process_linker::{ConceptProcessLinker, ConceptProcessLinkerId};
// --- W3c propagation-binding subsystem arenas (propagation_binding.rs) ---
use super::propagation_binding::{
    PropagationBinding, PropagationBindingDescriptor, PropagationBindingDescriptorId,
    PropagationBindingId, PropagationBindingReapplyConceptDescriptor,
    PropagationBindingReapplyConceptDescriptorId, PropagationBindingReapplyConceptHash,
    PropagationBindingReapplyConceptHashId, PropagationBindingSet, PropagationBindingSetId,
    PropagationRepresentativeTransitionExtension, PropagationRepresentativeTransitionExtensionId,
    PropagationVariableBindingTransitionExtension, PropagationVariableBindingTransitionExtensionId,
};
// --- W3.5r representative variable-binding-path-set subsystem arenas (representative.rs) ---
use super::representative::{
    ConceptRepresentativePropagationSetHash, ConceptRepresentativePropagationSetHashId,
    RepresentativeJoiningData, RepresentativeJoiningDataId, RepresentativeJoiningHash,
    RepresentativeJoiningHashData, RepresentativeJoiningHashId,
    RepresentativePropagationDescriptor, RepresentativePropagationDescriptorId,
    RepresentativePropagationSet, RepresentativePropagationSetId,
    RepresentativeVariableBindingPathHash, RepresentativeVariableBindingPathHashId,
    RepresentativeVariableBindingPathJoiningKeyData,
    RepresentativeVariableBindingPathJoiningKeyDataId,
    RepresentativeVariableBindingPathJoiningKeyHash,
    RepresentativeVariableBindingPathJoiningKeyHashData,
    RepresentativeVariableBindingPathJoiningKeyHashId, RepresentativeVariableBindingPathSetData,
    RepresentativeVariableBindingPathSetDataId, RepresentativeVariableBindingPathSetHash,
    RepresentativeVariableBindingPathSetHashId, RepresentativeVariableBindingPathSetJoiningData,
    RepresentativeVariableBindingPathSetJoiningDataId,
    RepresentativeVariableBindingPathSetJoiningHash,
    RepresentativeVariableBindingPathSetJoiningHashId,
    RepresentativeVariableBindingPathSetMigrateData,
    RepresentativeVariableBindingPathSetMigrateDataId,
};
// --- W3.5b blocking-individual-node candidate + signature-blocking concept-expansion (blocking_hash.rs) ---
use super::blocking_hash::{
    BlockingCandidateHashData, BlockingIndividualNodeCandidateData,
    BlockingIndividualNodeCandidateDataId, BlockingIndividualNodeCandidateHash,
    BlockingIndividualNodeCandidateHashId, BlockingIndividualNodeLinkedCandidateData,
    BlockingIndividualNodeLinkedCandidateDataId, BlockingIndividualNodeLinkedCandidateHash,
    BlockingIndividualNodeLinkedCandidateHashId, BlockingIndividualNodeLinker,
    BlockingIndividualNodeLinkerId, ReusingIndividualNodeConceptExpansionData,
    ReusingIndividualNodeConceptExpansionDataId, ReusingReviewData, ReusingReviewDataId,
    SignatureBlockingIndividualNodeConceptExpansionData,
    SignatureBlockingIndividualNodeConceptExpansionDataId, SignatureBlockingReviewSet,
    SignatureBlockingReviewSetId,
};
// --- W4.5 saturation-layer per-test satellites (saturation::satellites) ---
use super::super::saturation::satellites::{
    BackwardSaturationPropagationLink, BackwardSaturationPropagationLinkId, CompactCreationRoleLinks,
    CreationRoleCell, CreationRoleList,
    BackwardSaturationPropagationReapplyDescriptor,
    BackwardSaturationPropagationReapplyDescriptorId, ConceptSaturationDescriptor,
    ConceptSaturationDescriptorId, ConceptSaturationDescriptorReapplyData,
    ReapplyConceptSaturationLabelSetIterator, ReapplyConceptSaturationLabelSetIteratorEntry,
    ConceptSaturationProcessLinker, ConceptSaturationProcessLinkerId,
    CriticalPredecessorRoleCardinalityData, CriticalPredecessorRoleCardinalityDataId,
    CriticalPredecessorRoleCardinalityHash, CriticalPredecessorRoleCardinalityHashId,
    DataValueRoleAssertionLinker, DataValueRoleAssertionLinkerId,
    ImplicationReapplyConceptSaturationDescriptor, ImplicationReapplyConceptSaturationDescriptorId,
    IndividualSaturationProcessNodeExtensionData, IndividualSaturationProcessNodeExtensionDataId,
    IndividualSaturationSuccessorLinkDataLinker, IndividualSaturationSuccessorLinkDataLinkerId,
    LinkedDataValueAssertionSaturationData, LinkedDataValueAssertionSaturationDataId,
    LinkedRoleSaturationSuccessorData, LinkedRoleSaturationSuccessorDataId,
    LinkedRoleSaturationSuccessorHash, LinkedRoleSaturationSuccessorHashId,
    ReapplyConceptSaturationLabelSet, ReapplyConceptSaturationLabelSetId,
    RoleBackwardSaturationPropagationHash, RoleBackwardSaturationPropagationHashData,
    RoleBackwardSaturationPropagationHashId, RoleSaturationProcessLinker,
    RoleSaturationProcessLinkerId, SaturationAtmostSuccessorMergingData,
    SaturationAtmostSuccessorMergingDataId, SaturationAtmostSuccessorMergingHash,
    SaturationAtmostSuccessorMergingHashId, SaturationConceptExtensionMap,
    SaturationConceptExtensionMapId, SaturationDisjunctCommonConceptExtractionData,
    SaturationDisjunctCommonConceptExtractionDataId, SaturationDisjunctExtractionLinker,
    SaturationDisjunctExtractionLinkerId, SaturationHashMap, SaturationHashSet,
    SaturationIndividualNodeAllConceptsExtensionData,
    SaturationIndividualNodeAllConceptsExtensionDataId, SaturationIndividualNodeDatatypeData,
    SaturationIndividualNodeDatatypeDataId, SaturationIndividualNodeExtensionResolveData,
    SaturationIndividualNodeExtensionResolveDataId, SaturationIndividualNodeExtensionResolveHash,
    SaturationIndividualNodeExtensionResolveHashData,
    SaturationIndividualNodeExtensionResolveHashId,
    SaturationIndividualNodeFunctionalConceptsExtensionData,
    SaturationIndividualNodeFunctionalConceptsExtensionDataId,
    SaturationIndividualNodeSuccessorExtensionData,
    SaturationIndividualNodeSuccessorExtensionDataId,
    SaturationLinkedSuccessorIndividualAllConceptsExtensionData,
    SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId,
    SaturationModifiedProcessUpdateLinker, SaturationModifiedProcessUpdateLinkerId,
    SaturationSuccessorAllConceptExtensionData, SaturationSuccessorAllConceptExtensionDataId,
    SaturationSuccessorConceptExtensionMap, SaturationSuccessorConceptExtensionMapData,
    SaturationSuccessorConceptExtensionMapId, SaturationSuccessorConceptMap,
    SaturationSuccessorData, SaturationSuccessorDataId, SaturationSuccessorExtensionData,
    SaturationSuccessorExtensionDataId, SaturationSuccessorFunctionalConceptExtensionData,
    SaturationSuccessorFunctionalConceptExtensionDataId, SaturationSuccessorRoleAssertionLinker,
    SaturationSuccessorRoleAssertionLinkerId,
};

/// Generate the `get / get_mut / alloc` accessor trio for one arena field.
///
/// `obj->method()` (C++) ≡ `ctx.$get(id).method()` (Rust);
/// `obj->mutate()`       ≡ `ctx.$get_mut(id).mutate()`;
/// `new CXxx(…)`         ≡ `ctx.$alloc(Xxx::new(…))`.
macro_rules! arena_accessors {
    ($field:ident, $ty:ty, $id:ty, $get:ident, $get_mut:ident, $alloc:ident) => {
        /// Resolve an id to a shared borrow (the `obj->` read path).
        #[inline]
        pub fn $get(&self, id: $id) -> &$ty {
            self.$field.get(id)
        }
        /// Resolve an id to a mutable borrow (the `obj->` mutate path).
        /// Routed through the branch-epoch journal: under an open epoch the
        /// first mutation of a pre-epoch slot saves a rollback clone
        /// (zero-cost when no epoch is open).
        #[inline]
        pub fn $get_mut(&mut self, id: $id) -> &mut $ty {
            self.$field.get_mut_journaled(id)
        }
        /// Pool-allocate a new object, returning its stable id (`new CXxx(…)`).
        #[inline]
        pub fn $alloc(&mut self, v: $ty) -> $id {
            self.$field.push(v)
        }
    };
}

/// Port of `CProcessContext` / `CProcessContextBase`.
///
/// The per-test arena-owning container. One `Arena<T>` per per-test object kind
/// (the typed split of Konclude's single per-task memory pool); plus the opaque
/// tagger / stats / scheduler handles `CProcessContext` declares.
///
/// Field order groups the arenas by subsystem (nodes, edges, descriptors,
/// dependency spine, satellites) for readability; allocation order within a test
/// is whatever the completion engine drives, not the field order.
/// Release bookkeeping of one open branch epoch (see
/// `ProcessContext::release_dependency_individuals_of_popped_nodes`).
#[derive(Clone, Debug, Default)]
struct EpochReleaseFrame {
    /// Node-arena length at the push: nodes at or above it are this epoch's
    /// (or an inner one's) and are truncated when it pops.
    node_len: usize,
    /// Dependency nodes below this index have been filed.
    cursor: usize,
    /// Dependency nodes whose individual this epoch allocated.
    pending: Vec<usize>,
}

/// w6: the automaton lane of a saturation state (see `sat_lane_init`).
#[derive(Default, Clone)]
pub struct SatLane {
    /// 0 = off, 1 = automaton concepts of the labels in shared sets, 2 = also
    /// the transitions waiting per node and role
    /// (`RoleBackwardSaturationPropagationHashData::reapply_set`).
    pub mode: u8,
    pub sets: super::super::saturation::w4_sets::StateSets,
    /// Per concept tag: the shared positive descriptor of a family concept.
    pub desc_by_tag: Vec<ConceptSaturationDescriptorId>,
    /// Per family tag: some label hash holds an entry of the tag (negated
    /// occurrence, waiting implication, or a positive entry added after one
    /// of these).
    pub hash_seen: Vec<bool>,
    pub any_hash_seen: bool,
    pub inserts: u64,
    /// Sets referenced from outside the labels (kept by garbage collection).
    pub extra_roots: Vec<u32>,
    pub live_after_collection: usize,
    /// Mode 3 (whole sets move along edges): queue entry that stands for
    /// "the automaton set of this node has members not yet processed".
    pub marker: Option<ConceptSaturationDescriptorId>,
    /// Per tag of a state: what an AND rule application on it and, again, on
    /// every state it yields adds, with the state itself; per tag of a
    /// transition: the transition. Ids from `SAT_LANE_OTHER` on stand for
    /// `other_ops`.
    pub closed: Vec<u32>,
    /// Per tag of a transition: union of `closed` over its operands.
    pub image_of: Vec<u32>,
    /// Operands of family concepts that are not (positive) family concepts.
    pub other_ops: Vec<NegLink<ConceptId>>,
    /// Per tag of a transition: 1 + index into `groups`; 0 for a state.
    pub group_of: Vec<u32>,
    pub groups: Vec<SatLaneGroup>,
    /// The tags with `hash_seen` as a set (mode 3).
    pub hash_seen_set: u32,
    pub steps: u64,
}

/// First set id that stands for an entry of `SatLane::other_ops`.
pub const SAT_LANE_OTHER: u32 = 1 << 30;

/// Transitions that the ALL rule treats alike: same role, same bookkeeping.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SatLaneGroup {
    pub role: RoleId,
    /// Data role, or propagation into the creation direction: extension
    /// processing and the critical-universal test.
    pub critical: bool,
    /// Concept data without that direction on a role without role data.
    pub unregistered: bool,
}

impl SatLane {
    /// The shared descriptor of the family concept with this tag, or `NONE`.
    #[inline]
    pub fn family_desc(&self, con_tag: Cint64) -> ConceptSaturationDescriptorId {
        if con_tag >= 0 && (con_tag as usize) < self.desc_by_tag.len() {
            self.desc_by_tag[con_tag as usize]
        } else {
            ConceptSaturationDescriptorId::NONE
        }
    }

    #[inline]
    pub fn note_hash_entry(&mut self, con_tag: Cint64) {
        if self.mode >= 3 && !self.hash_seen[con_tag as usize] {
            self.hash_seen_set = self.sets.insert(self.hash_seen_set, con_tag as u32);
        }
        self.hash_seen[con_tag as usize] = true;
        self.any_hash_seen = true;
    }
}

/// Result of `ProcessContext::sat_label_lane_insert`.
pub enum SatLaneInsert {
    /// Not a lane insertion: use the ordinary label insertion.
    Ordinary,
    /// Already a member.
    Present,
    /// Newly added; the shared descriptor of the concept.
    Inserted(ConceptSaturationDescriptorId),
}

/// The nodes that use each label set and each table of links, by arena index
/// (`ProcessContext::satellite_owners`).
#[derive(Default)]
pub struct BaseSatelliteOwners {
    label_sets: crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
    role_succ_hashes: crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
    succ_role_hashes: crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
    conn_succ_sets: crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
    disjoint_succ_role_hashes: crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
}

#[derive(Clone)]
pub struct ProcessContext {
    /// w6: shared storage of the role-chain automaton part of saturation
    /// labels (off unless `sat_lane_init` switched it on).
    pub sat_lane: SatLane,
    /// See `release_saturation_worktables`.
    saturation_worktables_released: bool,
    /// KM saturation look-ahead: the probe nodes of every node that was left
    /// with two or more possible disjuncts (read by the bridge's outcome
    /// extraction).
    pub or_lookahead_probes: crate::fxhash::FxHashMap<SatNodeId, Vec<SatNodeId>>,
    /// Whether those probes come from a disjunct-choice pass.
    pub or_lookahead_choice_pass: bool,
    singleton_descriptor_limit: Option<usize>,
    singleton_descriptor_epoch: u64,
    next_label_singleton_stamp: u64,
    singleton_changed_descriptors: Vec<usize>,
    singleton_descriptor_changes: HashMap<usize, (ConceptId, bool, TrackPointId)>,
    /// Open branch-epoch count (in-process COW; see `push_branch_epoch`).
    branch_epoch_depth: usize,
    /// One frame per open branch epoch (see
    /// `release_dependency_individuals_of_popped_nodes`).
    branch_epoch_release_frames: Vec<EpochReleaseFrame>,
    /// Dependency nodes whose appropriate individual was a node allocated in
    /// a popped branch epoch (docs/HYBRID-CB-HT.md section 18.2). Their
    /// individual was cleared at the pop; the DDB analysis reads this set to
    /// keep an attribution it can no longer make out of the unsatisfiability
    /// cache. Entries may outlive a spine truncation; a stale entry only
    /// suppresses a cache write.
    released_dependency_individuals: crate::fxhash::FxHashSet<usize>,
    // --- graph nodes ---
    /// `CIndividualProcessNode` pool. The databox's `individual_process_node_vector`
    /// holds `NodeId`s into THIS arena (it tracks; this owns).
    nodes: Arena<IndividualProcessNode>,
    /// `CIndividualSaturationProcessNode` pool.
    sat_nodes: Arena<IndividualSaturationProcessNode>,

    // --- the three edge kinds ---
    /// `CIndividualLinkEdge` pool (role link edges).
    edges: Arena<IndividualLinkEdge>,
    /// `CDistinctEdge` pool (differentFrom edges).
    distinct_edges: Arena<DistinctEdge>,
    /// `CNegationDisjointEdge` pool (negated-disjoint edges).
    disjoint_edges: Arena<DisjointEdge>,

    // --- the three descriptor kinds ---
    /// `CConceptDescriptor` pool.
    con_descs: Arena<ConceptDescriptor>,
    /// `CConceptProcessDescriptor` pool.
    con_proc_descs: Arena<ConceptProcessDescriptor>,
    /// clash-descriptor pool.
    clash_descs: Arena<ClashDescriptor>,

    // --- the dependency spine ---
    /// `CDependencyNode` pool (the tagged enum).
    dep_nodes: Arena<DependencyNode>,
    /// `CDependencyTrackPoint` pool.
    track_points: Arena<DependencyTrackPoint>,
    /// dependency-link pool.
    dep_links: Arena<DependencyLink>,
    /// `CBranchTreeNode` pool.
    branch_nodes: Arena<BranchTreeNode>,
    /// branching-instruction pool.
    branch_instrs: Arena<BranchingInstruction>,

    // --- the satellites ---
    /// `CReapplyConceptLabelSet` pool.
    // KONCLUDE-PORT-NOTE[cow]: the two HEAVY per-node satellites (concept
    // label set + concept processing queue) are Arc-wrapped — the per-node
    // COW localization of Konclude's task-fork shape. A branch-epoch journal
    // save is then an O(1) Arc clone; the deep copy happens only when an
    // alternative actually WRITES the shared object (`Arc::make_mut` in the
    // `label_set_mut`/`concept_proc_queue_mut` accessors — Konclude's
    // `getLocalizedIndividual` copy-on-first-write, one deep copy per
    // (object, alternative-that-mutates-it)). Untouched-but-journaled slots
    // never deep-copy; this is what makes own-epoch OR branch points
    // affordable (measured before: uniform journaling re-cloned the touched
    // set every backtrack cycle — 12653 classify 0.9s -> 260s).
    label_sets: Arena<std::sync::Arc<ReapplyConceptLabelSet>>,
    /// `CCoreConceptDescriptor` pool.
    core_con_descs: Arena<CoreConceptDescriptor>,
    /// `CReapplyRoleSuccessorHash` pool.
    // Arc-COW like `label_sets` (see the KONCLUDE-PORT-NOTE[cow] above): the
    // per-node role-successor hash is the third heavy journaled satellite.
    role_succ_hashes: Arena<std::sync::Arc<ReapplyRoleSuccessorHash>>,
    /// `CBranchingMergingProcessingRestrictionSpecification` pool.
    restriction_specs: Arena<BranchingMergingProcessingRestrictionSpecification>,
    /// `CBranchingMergingIndividualNodeCandidateLinker` pool.
    branching_merging_candidate_linkers: Arena<BranchingMergingIndividualNodeCandidateLinker>,
    /// `CIndividualNodeSaturationBlockingData` pool.
    indi_sat_block_datas: Arena<IndividualNodeSaturationBlockingData>,
    /// `CIndividualNodeSatisfiableExpandingCacheStoringData` pool.
    sat_exp_storing_datas: Arena<IndividualNodeSatisfiableExpandingCacheStoringData>,
    /// `CExtendedConceptReferenceLinkingData` / `CSaturationConceptDataItem` pool.
    extended_con_ref_linking_datas: Arena<ExtendedConceptReferenceLinkingData>,
    /// `CProcessAssertedDataLiteralLinker` pool.
    process_asserted_data_literal_linkers: Arena<ProcessAssertedDataLiteralLinker>,
    /// `CAdditionalProcessRoleAssertionsLinker` pool.
    additional_role_assertion_linkers: Arena<AdditionalProcessRoleAssertionsLinker>,
    /// `CAdditionalProcessDataAssertionsLinker` pool.
    additional_data_assertion_linkers: Arena<AdditionalProcessDataAssertionsLinker>,

    // --- W2.7 variable-binding-path satellites (varbind.rs) ---
    /// `CVariableBinding` pool.
    var_bindings: Arena<VariableBinding>,
    /// `CVariableBindingDescriptor` pool.
    var_binding_descs: Arena<VariableBindingDescriptor>,
    /// `CVariableBindingPath` pool.
    var_binding_paths: Arena<VariableBindingPath>,
    /// `CVariableBindingPathDescriptor` pool.
    var_binding_path_descs: Arena<VariableBindingPathDescriptor>,
    /// `CVariableBindingPathSet` pool.
    var_binding_path_sets: Arena<VariableBindingPathSet>,
    /// `CVariableBindingPathJoiningData` pool.
    var_binding_path_join_datas: Arena<VariableBindingPathJoiningData>,
    /// `CVariableBindingPathJoiningHash` pool.
    var_binding_path_join_hashes: Arena<VariableBindingPathJoiningHash>,
    /// `CVariableBindingPathMergingHash` pool.
    var_binding_path_merging_hashes: Arena<VariableBindingPathMergingHash>,
    /// `CVariableBindingTriggerLinker` pool.
    var_binding_trigger_linkers: Arena<VariableBindingTriggerLinker>,
    /// `CVariableBindingTriggerHash` pool.
    var_binding_trigger_hashes: Arena<VariableBindingTriggerHash>,
    /// `CConceptNominalSchemaGroundingData` pool.
    concept_nominal_schema_grounding_datas: Arena<ConceptNominalSchemaGroundingData>,
    /// `CConceptNominalSchemaGroundingHash` pool.
    concept_nominal_schema_grounding_hashes: Arena<ConceptNominalSchemaGroundingHash>,

    // --- W2.7 distinct / connection-successor / disjoint-role satellites (distinct.rs) ---
    /// `CDistinctHash` pool.
    // Arc-COW like `label_sets` (see the KONCLUDE-PORT-NOTE[cow] there).
    distinct_hashes: Arena<std::sync::Arc<DistinctHash>>,
    /// `CConnectionSuccessorSet` pool.
    conn_succ_sets: Arena<ConnectionSuccessorSet>,
    /// `CConnectionSuccessorCorrectionHash` pool.
    conn_succ_corr_hashes: Arena<ConnectionSuccessorCorrectionHash>,
    /// `CDisjointSuccessorRoleHash` pool.
    disjoint_succ_role_hashes: Arena<DisjointSuccessorRoleHash>,
    /// `CSuccessorConnectedNominalSet` pool.
    nominal_conn_sets: Arena<SuccessorConnectedNominalSet>,
    /// `CBlockingFollowSet` pool.
    blocking_follow_sets: Arena<BlockingFollowSet>,
    /// `CIndividualNodeAnalizedConceptExpansionData` pool.
    analized_con_exp_datas: Arena<IndividualNodeAnalizedConceptExpansionData>,
    /// `CAnalizedConceptExpansionLinker` pool.
    analized_con_exp_linkers: Arena<AnalizedConceptExpansionLinker>,
    /// `CSaturationIndividualNodeNominalHandlingData` pool.
    sat_nominal_handling_datas: Arena<SaturationIndividualNodeNominalHandlingData>,
    /// `CNominalCachingLossReactivationData` pool.
    nominal_caching_loss_reactivation_datas: Arena<NominalCachingLossReactivationData>,
    /// `CNominalCachingLossReactivationHash` pool.
    nominal_caching_loss_reactivation_hashes: Arena<NominalCachingLossReactivationHash>,
    /// `CSaturationSuccessorExtensionIndividualNodeProcessingQueue` pool.
    sat_succ_ext_ind_node_proc_queues:
        Arena<SaturationSuccessorExtensionIndividualNodeProcessingQueue>,
    /// `CCriticalIndividualNodeProcessingQueue` pool.
    sat_critical_ind_node_proc_queues: Arena<CriticalIndividualNodeProcessingQueue>,
    /// `CCriticalIndividualNodeConceptTestSet` pool.
    sat_critical_ind_node_con_test_sets: Arena<CriticalIndividualNodeConceptTestSet>,
    /// `CCriticalSaturationConceptQueue` pool.
    critical_sat_concept_queues: Arena<CriticalSaturationConceptQueue>,
    /// `CCriticalSaturationConceptTypeQueues` pool.
    critical_sat_concept_type_queues: Arena<CriticalSaturationConceptTypeQueues>,
    /// `CSaturationInfluencedNominalSet` pool.
    sat_influenced_nominal_sets: Arena<SaturationInfluencedNominalSet>,
    /// `CSaturationNominalDependentNodeHash` pool.
    sat_nominal_dependent_node_hashes: Arena<SaturationNominalDependentNodeHash>,
    /// `CSaturationNominalDependentNodeData` pool.
    sat_nominal_dependent_node_datas: Arena<SaturationNominalDependentNodeData>,
    /// `CSuccessorIndividualATMOSTReactivationData` pool.
    successor_individual_atmost_reactivation_datas:
        Arena<SuccessorIndividualATMOSTReactivationData>,
    /// `CDatatypesValueSpaceData` pool.
    datatypes_value_space_datas: Arena<DatatypesValueSpaceData>,

    // --- W2.7 reapply / signature-blocking / incremental-expansion satellites (reapply_sat.rs) ---
    /// `CSignatureBlockingCandidateHash` pool.
    sig_block_cand_hashes: Arena<SignatureBlockingCandidateHash>,
    /// `CIndividualNodeBlockingTestData` pool.
    blocking_test_datas: Arena<IndividualNodeBlockingTestData>,
    /// `CBlockingAlternativeSignatureBlockingCandidateData` pool.
    blocking_alt_datas: Arena<BlockingAlternativeSignatureBlockingCandidateData>,
    /// `CIndividualNodeIncrementalExpansionData` pool.
    inc_exp_datas: Arena<IndividualNodeIncrementalExpansionData>,
    /// `CCondensedReapplyConceptDescriptor` pool (the condensed reapply-queue chain).
    cond_reapply_con_descs: Arena<CondensedReapplyConceptDescriptor>,
    /// `CReapplyConceptDescriptor` pool (role reapply-queue chains).
    reapply_con_descs: Arena<ReapplyConceptDescriptor>,

    // --- W3b node-owned binding-set container hashes (binding_hash.rs) ---
    /// `CConceptVariableBindingPathSetHash` pool.
    con_var_bind_path_set_hashes: Arena<ConceptVariableBindingPathSetHash>,
    /// `CConceptPropagationBindingSetHash` pool.
    con_prop_binding_set_hashes: Arena<ConceptPropagationBindingSetHash>,

    // --- W3c propagation-binding subsystem pools (propagation_binding.rs) ---
    /// `CPropagationBinding` pool.
    prop_bindings: Arena<PropagationBinding>,
    /// `CPropagationBindingDescriptor` pool.
    prop_binding_descs: Arena<PropagationBindingDescriptor>,
    /// `CPropagationBindingReapplyConceptDescriptor` pool.
    prop_binding_reapply_con_descs: Arena<PropagationBindingReapplyConceptDescriptor>,
    /// `CPropagationBindingReapplyConceptHash` pool.
    prop_binding_reapply_con_hashes: Arena<PropagationBindingReapplyConceptHash>,
    /// `CPropagationBindingSet` pool.
    prop_binding_sets: Arena<PropagationBindingSet>,
    /// `CPropagationVariableBindingTransitionExtension` pool.
    prop_var_bind_trans_exts: Arena<PropagationVariableBindingTransitionExtension>,
    /// `CPropagationRepresentativeTransitionExtension` pool.
    prop_rep_trans_exts: Arena<PropagationRepresentativeTransitionExtension>,

    // --- W3.5r representative variable-binding-path-set subsystem pools (representative.rs) ---
    /// `CRepresentativeVariableBindingPathSetData` pool.
    rep_var_bind_path_set_datas: Arena<RepresentativeVariableBindingPathSetData>,
    /// `CRepresentativeVariableBindingPathSetMigrateData` pool.
    rep_var_bind_path_set_migrate_datas: Arena<RepresentativeVariableBindingPathSetMigrateData>,
    /// `CRepresentativeVariableBindingPathJoiningKeyData` pool.
    rep_var_bind_path_joining_key_datas: Arena<RepresentativeVariableBindingPathJoiningKeyData>,
    /// `CRepresentativeVariableBindingPathJoiningKeyHash` pool.
    rep_var_bind_path_joining_key_hashes: Arena<RepresentativeVariableBindingPathJoiningKeyHash>,
    /// `CRepresentativeVariableBindingPathSetHash` pool.
    rep_var_bind_path_set_hashes: Arena<RepresentativeVariableBindingPathSetHash>,
    /// `CRepresentativeVariableBindingPathHash` pool.
    rep_var_bind_path_hashes: Arena<RepresentativeVariableBindingPathHash>,
    /// `CRepresentativeVariableBindingPathSetJoiningData` pool.
    rep_var_bind_path_set_joining_datas: Arena<RepresentativeVariableBindingPathSetJoiningData>,
    /// `CRepresentativeVariableBindingPathSetJoiningHash` pool.
    rep_var_bind_path_set_joining_hashes: Arena<RepresentativeVariableBindingPathSetJoiningHash>,
    /// `CRepresentativeJoiningData` pool.
    rep_joining_datas: Arena<RepresentativeJoiningData>,
    /// `CRepresentativeJoiningHash` pool.
    rep_joining_hashes: Arena<RepresentativeJoiningHash>,
    /// `CRepresentativePropagationDescriptor` pool.
    rep_prop_descs: Arena<RepresentativePropagationDescriptor>,
    /// `CRepresentativePropagationSet` pool.
    rep_prop_sets: Arena<RepresentativePropagationSet>,
    /// `CConceptRepresentativePropagationSetHash` pool.
    con_rep_prop_set_hashes: Arena<ConceptRepresentativePropagationSetHash>,

    // --- backend-neighbour expansion controlling data (backend_control.rs) ---
    /// `CBackendNeighbourExpansionControllingData` pool.
    backend_neighbour_expansion_controlling_datas: Arena<BackendNeighbourExpansionControllingData>,
    /// `CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData` pool.
    backend_sync_datas: Arena<IndividualNodeBackendCacheSynchronisationData>,

    // --- W3.5b blocking-individual-node candidate + signature-blocking concept-expansion pools (blocking_hash.rs) ---
    /// `CBlockingIndividualNodeCandidateHash` pool.
    blocking_indi_node_cand_hashes: Arena<BlockingIndividualNodeCandidateHash>,
    /// `CBlockingIndividualNodeCandidateData` pool.
    blocking_indi_node_cand_datas: Arena<BlockingIndividualNodeCandidateData>,
    /// `CBlockingIndividualNodeLinkedCandidateHash` pool.
    blocking_indi_node_linked_cand_hashes: Arena<BlockingIndividualNodeLinkedCandidateHash>,
    /// `CBlockingIndividualNodeLinkedCandidateData` pool.
    blocking_indi_node_linked_cand_datas: Arena<BlockingIndividualNodeLinkedCandidateData>,
    /// `CBlockingIndividualNodeLinker` pool.
    blocking_indi_node_linkers: Arena<BlockingIndividualNodeLinker>,
    /// `CSignatureBlockingIndividualNodeConceptExpansionData` pool.
    sig_block_con_exp_datas: Arena<SignatureBlockingIndividualNodeConceptExpansionData>,
    /// `CReusingIndividualNodeConceptExpansionData` pool.
    reusing_con_exp_datas: Arena<ReusingIndividualNodeConceptExpansionData>,
    /// `CSignatureBlockingReviewSet` pool.
    signature_blocking_review_sets: Arena<SignatureBlockingReviewSet>,
    /// `CReusingReviewData` pool.
    reusing_review_datas: Arena<ReusingReviewData>,
    /// `CNodeSwitchHistory` pool.
    node_switch_histories: Arena<NodeSwitchHistory>,
    /// `CBranchingTree` pool.
    branching_trees: Arena<BranchingTree>,
    /// `CMarkerIndividualNodeHash` pool.
    marker_indi_node_hashes: Arena<MarkerIndividualNodeHash>,
    /// `CMarkerIndividualNodeData` pool.
    marker_indi_node_datas: Arena<MarkerIndividualNodeData>,
    /// `CIndividualNodeUnsatisfiableOccurenceCacheRetrievalData` pool.
    unsat_cache_ret_datas: Arena<IndividualNodeUnsatisfiableOccurenceCacheRetrievalData>,
    /// `CReferredIndividualTrackingVector` pool.
    referred_individual_tracking_vectors: Arena<ReferredIndividualTrackingVector>,
    /// `CConceptProcessLinker` pool.
    concept_process_linkers: Arena<ConceptProcessLinker>,
    /// `CIndividualProcessNodeLinker` pool.
    individual_process_node_linkers: Arena<IndividualProcessNodeLinker>,
    /// `CBackwardPropagationLink` pool.
    backward_prop_links: Arena<BackwardPropagationLink>,
    /// `CBackwardPropagationReapplyDescriptor` pool.
    backward_prop_reapply_descs: Arena<BackwardPropagationReapplyDescriptor>,
    /// `CRoleBackwardPropagationHash` pool.
    role_backward_prop_hashes: Arena<RoleBackwardPropagationHash>,

    // --- W4.5 saturation-layer per-test satellite pools (saturation::satellites.rs) ---
    /// `CConceptSaturationDescriptor` pool.
    con_sat_descs: ChunkedArena<ConceptSaturationDescriptor>,
    /// `CConceptSaturationProcessLinker` pool.
    con_sat_proc_linkers: ChunkedArena<ConceptSaturationProcessLinker>,
    /// `CRoleSaturationProcessLinker` pool.
    role_sat_proc_linkers: Arena<RoleSaturationProcessLinker>,
    /// `CBackwardSaturationPropagationLink` pool.
    backward_sat_prop_links: ChunkedArena<BackwardSaturationPropagationLink>,
    /// `CBackwardSaturationPropagationReapplyDescriptor` pool.
    backward_sat_prop_reapply_descs: ChunkedArena<BackwardSaturationPropagationReapplyDescriptor>,
    /// `CRoleBackwardSaturationPropagationHash` pool.
    role_backward_sat_prop_hashes: Arena<RoleBackwardSaturationPropagationHash>,
    /// `CSaturationSuccessorData` pool.
    sat_succ_datas: ChunkedArena<SaturationSuccessorData>,
    /// Shared immutable creation-role list cells of `sat_succ_datas`
    /// (`CXNegLinker<CRole*>` chains). Follows that pool's epochs and clears.
    sat_succ_creation_role_cells: Arena<CreationRoleCell>,
    /// `CSaturationSuccessorExtensionData` pool.
    sat_succ_ext_datas: Arena<SaturationSuccessorExtensionData>,
    /// `CIndividualSaturationSuccessorLinkDataLinker` pool.
    indi_sat_succ_link_data_linkers: Arena<IndividualSaturationSuccessorLinkDataLinker>,
    /// `CLinkedRoleSaturationSuccessorData` pool.
    linked_role_sat_succ_datas: ChunkedArena<LinkedRoleSaturationSuccessorData>,
    /// `CLinkedRoleSaturationSuccessorHash` pool.
    linked_role_sat_succ_hashes: Arena<LinkedRoleSaturationSuccessorHash>,
    /// `CIndividualSaturationProcessNodeExtensionData` pool.
    indi_sat_node_ext_datas: Arena<IndividualSaturationProcessNodeExtensionData>,
    /// `CSaturationIndividualNodeSuccessorExtensionData` pool.
    sat_indi_node_succ_ext_datas: Arena<SaturationIndividualNodeSuccessorExtensionData>,
    /// `CSaturationIndividualNodeALLConceptsExtensionData` pool.
    sat_indi_node_all_concept_ext_datas: Arena<SaturationIndividualNodeAllConceptsExtensionData>,
    /// `CSaturationLinkedSuccessorIndividualALLConceptsExtensionData` pool.
    sat_linked_succ_indi_all_concept_ext_datas:
        Arena<SaturationLinkedSuccessorIndividualAllConceptsExtensionData>,
    /// `CSaturationSuccessorALLConceptExtensionData` pool.
    sat_successor_all_concept_ext_datas: Arena<SaturationSuccessorAllConceptExtensionData>,
    /// `CSaturationIndividualNodeExtensionResolveData` pool.
    sat_indi_node_ext_resolve_datas: ChunkedArena<SaturationIndividualNodeExtensionResolveData>,
    /// `CSaturationIndividualNodeExtensionResolveHash` pool.
    sat_indi_node_ext_resolve_hashes: ChunkedArena<SaturationIndividualNodeExtensionResolveHash>,
    /// Temporary `CPROCESSINGHASH<cint64,CConceptNegationPair>` pool.
    sat_concept_extension_maps: Arena<SaturationConceptExtensionMap>,
    /// `CSaturationSuccessorConceptExtensionMap` pool.
    sat_successor_concept_extension_maps: Arena<SaturationSuccessorConceptExtensionMap>,
    /// Canonical immutable backings for successor-extension maps. Maps remain
    /// mutable through `Arc::make_mut`; resolving a map interns its current
    /// snapshot so later equal maps share all buckets and entries.
    sat_successor_concept_map_interner:
        HashMap<(usize, u64, u64), Vec<std::sync::Arc<SaturationSuccessorConceptMap>>>,
    /// Hash-cons interner for immutable `copying_initializing_role_process_linker`
    /// and `functional_succ_queuing_role_process_linker` chains.
    sat_copy_init_role_linker_interner:
        HashMap<(RoleId, RoleSaturationProcessLinkerId), RoleSaturationProcessLinkerId>,
    /// Lazily materialized role membership sets keyed by interned role-linker head.
    sat_copy_init_role_linker_sets:
        HashMap<RoleSaturationProcessLinkerId, RoleLinkerMembership>,
    /// `CSaturationIndividualNodeFUNCTIONALConceptsExtensionData` pool.
    sat_indi_node_functional_concept_ext_datas:
        Arena<SaturationIndividualNodeFunctionalConceptsExtensionData>,
    /// `CSaturationSuccessorFUNCTIONALConceptExtensionData` pool.
    sat_successor_functional_concept_ext_datas:
        Arena<SaturationSuccessorFunctionalConceptExtensionData>,
    /// `CSaturationDisjunctCommonConceptExtractionData` pool.
    sat_disjunct_common_concept_extraction_datas:
        Arena<SaturationDisjunctCommonConceptExtractionData>,
    /// `CSaturationDisjunctExtractionLinker` pool.
    sat_disjunct_extraction_linkers: Arena<SaturationDisjunctExtractionLinker>,
    /// `CSaturationATMOSTSuccessorMergingData` pool.
    sat_atmost_successor_merging_datas: Arena<SaturationAtmostSuccessorMergingData>,
    /// `CSaturationATMOSTSuccessorMergingHash` pool.
    sat_atmost_successor_merging_hashes: Arena<SaturationAtmostSuccessorMergingHash>,
    /// `CLinkedDataValueAssertionSaturationData` pool.
    linked_data_value_assertion_datas: Arena<LinkedDataValueAssertionSaturationData>,
    /// `CXLinker<CRole*>` pool for linked data-value role assertions.
    data_value_role_assertion_linkers: Arena<DataValueRoleAssertionLinker>,
    /// `CSaturationIndividualNodeDatatypeData` pool.
    sat_indi_node_datatype_datas: Arena<SaturationIndividualNodeDatatypeData>,
    /// `CSaturationSuccessorRoleAssertionLinker` pool.
    sat_succ_role_assertion_linkers: Arena<SaturationSuccessorRoleAssertionLinker>,
    /// `CCriticalPredecessorRoleCardinalityData` pool.
    critical_pred_role_card_datas: Arena<CriticalPredecessorRoleCardinalityData>,
    /// `CCriticalPredecessorRoleCardinalityHash` pool.
    critical_pred_role_card_hashes: Arena<CriticalPredecessorRoleCardinalityHash>,
    /// `CReapplyConceptSaturationLabelSet` pool.
    reapply_con_sat_label_sets: Arena<ReapplyConceptSaturationLabelSet>,
    /// `CImplicationReapplyConceptSaturationDescriptor` pool.
    imp_reapply_con_sat_descs: Arena<ImplicationReapplyConceptSaturationDescriptor>,
    /// `CSaturationModifiedProcessUpdateLinker` pool.
    sat_modified_process_update_linkers: Arena<SaturationModifiedProcessUpdateLinker>,
    /// `CIndividualSaturationProcessNodeLinker` pool.
    indi_sat_process_node_linkers: Arena<IndividualSaturationProcessNodeLinker>,

    // --- u15 merge / nominal-expansion satellite pools ---
    /// `CIndividualMergingHash` pool (per-node merge hash).
    individual_merging_hashes: Arena<IndividualMergingHash>,
    /// `CSuccessorRoleHash` pool (per-node successor-role hash backend).
    // Arc-COW like `label_sets` (see the KONCLUDE-PORT-NOTE[cow] there).
    // (`disjoint_succ_role_hashes` stays plain: disjoint-role content is rare
    // and small, the journal clone is already cheap.)
    succ_role_hashes: Arena<std::sync::Arc<SuccessorRoleHash>>,

    // --- processing-queue subsystem pools (queues.rs) ---
    /// `CIndividualUnsortedProcessingQueue` pool.
    indi_unsorted_proc_queues: Arena<IndividualUnsortedProcessingQueue>,
    /// `CIndividualLinkerRotationProcessingQueue` pool.
    indi_rotation_proc_queues: Arena<IndividualLinkerRotationProcessingQueue>,
    /// `CIndividualDepthProcessingQueue` pool.
    indi_depth_proc_queues: Arena<IndividualDepthProcessingQueue>,
    /// `CIndividualProcessNodeDescriptor` pool.
    indi_proc_node_descs: Arena<IndividualProcessNodeDescriptor>,
    /// `CIndividualProcessingQueue` pool.
    indi_proc_queues: Arena<IndividualProcessingQueue>,
    /// `CIndividualCustomPriorityProcessingQueue` pool.
    indi_custom_priority_proc_queues: Arena<IndividualCustomPriorityProcessingQueue>,
    /// `CIndividualConceptBatchProcessingQueue` pool.
    indi_concept_batch_proc_queues: Arena<IndividualConceptBatchProcessingQueue>,
    /// `CIndividualReactivationProcessingQueue` pool.
    indi_reactivation_proc_queues: Arena<IndividualReactivationProcessingQueue>,
    /// `CConceptProcessingQueue` pool (per-node concept-descriptor queue).
    // Arc-COW like `label_sets` (see the KONCLUDE-PORT-NOTE[cow] there).
    concept_proc_queues: Arena<std::sync::Arc<ConceptProcessingQueue>>,

    // --- the opaque CProcessContext handles (filled when those subsystems land) ---
    /// `CProcessMemoryPoolAllocationManager* mUsedMemMan`.
    /// KONCLUDE-PORT-NOTE[memory-pool]: the pool is replaced by the typed arenas
    /// above; this stays opaque (`INVALID` == `nullptr`) until/if a real handle is
    /// needed.
    pub used_mem_man: Cint64,
    /// `CProcessTagger* mUsedProcessTagger`. Held BY VALUE now: the real tagger
    /// (the W3-DEFER opaque `Cint64` placeholder is superseded). The node-resolution
    /// keystone reads `get_current_localization_tag()` off it.
    pub used_process_tagger: ProcessTagger,
    /// `CProcessingStatisticGathering* mUsedProcessStatGath`. [api] opaque.
    pub used_process_stat_gath: Cint64,
}

impl ProcessContext {
    /// Port of `CProcessContext::CProcessContext` (+ the concrete base ctor):
    /// every arena empty, every handle `nullptr`.
    pub fn new() -> Self {
        ProcessContext {
            sat_lane: SatLane::default(),
            saturation_worktables_released: false,
            singleton_descriptor_limit: None,
            singleton_descriptor_epoch: 0,
            next_label_singleton_stamp: 1,
            singleton_changed_descriptors: Vec::new(),
            singleton_descriptor_changes: HashMap::default(),            branch_epoch_depth: 0,
            branch_epoch_release_frames: Vec::new(),
            released_dependency_individuals: Default::default(),
            nodes: Arena::new_tight(),
            or_lookahead_probes: Default::default(),
            or_lookahead_choice_pass: false,
            sat_nodes: Arena::new_tight(),
            edges: Arena::new_tight(),
            distinct_edges: Arena::new_tight(),
            disjoint_edges: Arena::new_tight(),
            con_descs: Arena::new_tight(),
            con_proc_descs: Arena::new_tight(),
            clash_descs: Arena::new_tight(),
            dep_nodes: Arena::new_tight(),
            track_points: Arena::new_tight(),
            dep_links: Arena::new_tight(),
            branch_nodes: Arena::new_tight(),
            branch_instrs: Arena::new_tight(),
            label_sets: Arena::new_tight(),
            core_con_descs: Arena::new_tight(),
            role_succ_hashes: Arena::new_tight(),
            restriction_specs: Arena::new(),
            branching_merging_candidate_linkers: Arena::new(),
            indi_sat_block_datas: Arena::new(),
            sat_exp_storing_datas: Arena::new(),
            extended_con_ref_linking_datas: Arena::new(),
            process_asserted_data_literal_linkers: Arena::new(),
            additional_role_assertion_linkers: Arena::new(),
            additional_data_assertion_linkers: Arena::new(),
            var_bindings: Arena::new(),
            var_binding_descs: Arena::new(),
            var_binding_paths: Arena::new(),
            var_binding_path_descs: Arena::new(),
            var_binding_path_sets: Arena::new(),
            var_binding_path_join_datas: Arena::new(),
            var_binding_path_join_hashes: Arena::new(),
            var_binding_path_merging_hashes: Arena::new(),
            var_binding_trigger_linkers: Arena::new(),
            var_binding_trigger_hashes: Arena::new(),
            concept_nominal_schema_grounding_datas: Arena::new(),
            concept_nominal_schema_grounding_hashes: Arena::new(),
            distinct_hashes: Arena::new(),
            conn_succ_sets: Arena::new(),
            conn_succ_corr_hashes: Arena::new(),
            disjoint_succ_role_hashes: Arena::new(),
            nominal_conn_sets: Arena::new(),
            blocking_follow_sets: Arena::new(),
            analized_con_exp_datas: Arena::new(),
            analized_con_exp_linkers: Arena::new(),
            sat_nominal_handling_datas: Arena::new(),
            nominal_caching_loss_reactivation_datas: Arena::new(),
            nominal_caching_loss_reactivation_hashes: Arena::new(),
            sat_succ_ext_ind_node_proc_queues: Arena::new(),
            sat_critical_ind_node_proc_queues: Arena::new(),
            sat_critical_ind_node_con_test_sets: Arena::new(),
            critical_sat_concept_queues: Arena::new(),
            critical_sat_concept_type_queues: Arena::new(),
            sat_influenced_nominal_sets: Arena::new(),
            sat_nominal_dependent_node_hashes: Arena::new(),
            sat_nominal_dependent_node_datas: Arena::new(),
            successor_individual_atmost_reactivation_datas: Arena::new(),
            datatypes_value_space_datas: Arena::new(),
            sig_block_cand_hashes: Arena::new(),
            blocking_test_datas: Arena::new(),
            blocking_alt_datas: Arena::new(),
            inc_exp_datas: Arena::new(),
            cond_reapply_con_descs: Arena::new(),
            reapply_con_descs: Arena::new(),
            con_var_bind_path_set_hashes: Arena::new(),
            con_prop_binding_set_hashes: Arena::new(),
            prop_bindings: Arena::new(),
            prop_binding_descs: Arena::new(),
            prop_binding_reapply_con_descs: Arena::new(),
            prop_binding_reapply_con_hashes: Arena::new(),
            prop_binding_sets: Arena::new(),
            prop_var_bind_trans_exts: Arena::new(),
            prop_rep_trans_exts: Arena::new(),
            rep_var_bind_path_set_datas: Arena::new(),
            rep_var_bind_path_set_migrate_datas: Arena::new(),
            rep_var_bind_path_joining_key_datas: Arena::new(),
            rep_var_bind_path_joining_key_hashes: Arena::new(),
            rep_var_bind_path_set_hashes: Arena::new(),
            rep_var_bind_path_hashes: Arena::new(),
            rep_var_bind_path_set_joining_datas: Arena::new(),
            rep_var_bind_path_set_joining_hashes: Arena::new(),
            rep_joining_datas: Arena::new(),
            rep_joining_hashes: Arena::new(),
            rep_prop_descs: Arena::new(),
            rep_prop_sets: Arena::new(),
            con_rep_prop_set_hashes: Arena::new(),
            backend_neighbour_expansion_controlling_datas: Arena::new(),
            backend_sync_datas: Arena::new(),
            blocking_indi_node_cand_hashes: Arena::new(),
            blocking_indi_node_cand_datas: Arena::new(),
            blocking_indi_node_linked_cand_hashes: Arena::new(),
            blocking_indi_node_linked_cand_datas: Arena::new(),
            blocking_indi_node_linkers: Arena::new(),
            sig_block_con_exp_datas: Arena::new(),
            reusing_con_exp_datas: Arena::new(),
            signature_blocking_review_sets: Arena::new(),
            reusing_review_datas: Arena::new(),
            node_switch_histories: Arena::new(),
            branching_trees: Arena::new(),
            marker_indi_node_hashes: Arena::new(),
            marker_indi_node_datas: Arena::new(),
            unsat_cache_ret_datas: Arena::new(),
            referred_individual_tracking_vectors: Arena::new(),
            concept_process_linkers: Arena::new_tight(),
            individual_process_node_linkers: Arena::new_tight(),
            backward_prop_links: Arena::new_tight(),
            backward_prop_reapply_descs: Arena::new_tight(),
            role_backward_prop_hashes: Arena::new_tight(),
            con_sat_descs: ChunkedArena::new_tight_chunked(),
            con_sat_proc_linkers: ChunkedArena::new_tight_chunked(),
            role_sat_proc_linkers: Arena::new_tight(),
            backward_sat_prop_links: ChunkedArena::new_tight_chunked(),
            backward_sat_prop_reapply_descs: ChunkedArena::new_tight_chunked(),
            role_backward_sat_prop_hashes: Arena::new_tight(),
            sat_succ_datas: ChunkedArena::new_tight_chunked(),
            sat_succ_creation_role_cells: Arena::new_tight(),
            sat_succ_ext_datas: Arena::new_tight(),
            indi_sat_succ_link_data_linkers: Arena::new_tight(),
            linked_role_sat_succ_datas: ChunkedArena::new_tight_chunked(),
            linked_role_sat_succ_hashes: Arena::new_tight(),
            indi_sat_node_ext_datas: Arena::new_tight(),
            sat_indi_node_succ_ext_datas: Arena::new_tight(),
            sat_indi_node_all_concept_ext_datas: Arena::new_tight(),
            sat_linked_succ_indi_all_concept_ext_datas: Arena::new_tight(),
            sat_successor_all_concept_ext_datas: Arena::new_tight(),
            sat_indi_node_ext_resolve_datas: ChunkedArena::new_tight_chunked(),
            sat_indi_node_ext_resolve_hashes: ChunkedArena::new_tight_chunked(),
            sat_concept_extension_maps: Arena::new_tight(),
            sat_successor_concept_extension_maps: Arena::new_tight(),
            sat_successor_concept_map_interner: HashMap::default(),
            sat_copy_init_role_linker_interner: HashMap::default(),
            sat_copy_init_role_linker_sets: HashMap::default(),
            sat_indi_node_functional_concept_ext_datas: Arena::new_tight(),
            sat_successor_functional_concept_ext_datas: Arena::new_tight(),
            sat_disjunct_common_concept_extraction_datas: Arena::new_tight(),
            sat_disjunct_extraction_linkers: Arena::new_tight(),
            sat_atmost_successor_merging_datas: Arena::new_tight(),
            sat_atmost_successor_merging_hashes: Arena::new_tight(),
            linked_data_value_assertion_datas: Arena::new_tight(),
            data_value_role_assertion_linkers: Arena::new_tight(),
            sat_indi_node_datatype_datas: Arena::new_tight(),
            sat_succ_role_assertion_linkers: Arena::new_tight(),
            critical_pred_role_card_datas: Arena::new_tight(),
            critical_pred_role_card_hashes: Arena::new_tight(),
            reapply_con_sat_label_sets: Arena::new_tight(),
            imp_reapply_con_sat_descs: Arena::new_tight(),
            sat_modified_process_update_linkers: Arena::new_tight(),
            indi_sat_process_node_linkers: Arena::new_tight(),
            individual_merging_hashes: Arena::new(),
            succ_role_hashes: Arena::new_tight(),
            indi_unsorted_proc_queues: Arena::new(),
            indi_rotation_proc_queues: Arena::new(),
            indi_depth_proc_queues: Arena::new(),
            indi_proc_node_descs: Arena::new_tight(),
            indi_proc_queues: Arena::new(),
            indi_custom_priority_proc_queues: Arena::new(),
            indi_concept_batch_proc_queues: Arena::new(),
            indi_reactivation_proc_queues: Arena::new(),
            concept_proc_queues: Arena::new_tight(),
            used_mem_man: INVALID,
            used_process_tagger: ProcessTagger::new(),
            used_process_stat_gath: INVALID,
        }
    }

    /// Reset the per-calculation process pool without releasing its arena
    /// allocations. This has the same logical postcondition as [`Self::new`]:
    /// every transient object id is invalid, no branch epoch remains open, and
    /// the process handles and tag counters are at their constructor values.
    ///
    /// When `preserve_saturation` is true, this leaves exactly the arenas moved
    /// by [`Self::adopt_saturation_state_from`] untouched. Those arenas belong
    /// to the ontology-wide saturation task and are read by later completion
    /// probes through stable concept-to-saturation ids. Every other arena is
    /// per-probe state and is cleared, including completion-side saturation
    /// blocking data and saturation-named temporary assertion/cardinality
    /// pools that the existing transfer method deliberately does not carry.
    pub fn reset_for_probe_preserving_capacity(&mut self, preserve_saturation: bool) {
        self.clear_transient_arenas_preserving_capacity();
        if !preserve_saturation {
            self.clear_saturation_arenas_preserving_capacity();
            self.release_large_partial_saturation_capacity();
        }
        self.branch_epoch_depth = 0;
        self.branch_epoch_release_frames.clear();
        self.released_dependency_individuals.clear();
        self.used_mem_man = INVALID;
        self.used_process_tagger = ProcessTagger::new();
        self.used_process_stat_gath = INVALID;
    }

    /// Release the large one-shot backings left by an interrupted saturation
    /// pass before completion probes begin.  The preceding logical clear has
    /// already invalidated every saturation id, and partial saturation is never
    /// coupled into completion.  Small pools retain their normal reuse
    /// behaviour; the threshold avoids allocation churn on ordinary inputs.
    fn release_large_partial_saturation_capacity(&mut self) {
        const RELEASE_THRESHOLD: usize = 256 << 20;
        let large_reserved = self
            .sat_nodes
            .reserved_item_bytes()
            .saturating_add(self.reapply_con_sat_label_sets.reserved_item_bytes())
            .saturating_add(self.con_sat_proc_linkers.reserved_item_bytes())
            .saturating_add(self.sat_succ_datas.reserved_item_bytes())
            .saturating_add(self.sat_succ_ext_datas.reserved_item_bytes())
            .saturating_add(self.con_sat_descs.reserved_item_bytes())
            .saturating_add(self.backward_sat_prop_links.reserved_item_bytes())
            .saturating_add(self.backward_sat_prop_reapply_descs.reserved_item_bytes())
            .saturating_add(self.role_backward_sat_prop_hashes.reserved_item_bytes())
            .saturating_add(self.imp_reapply_con_sat_descs.reserved_item_bytes())
            .saturating_add(self.indi_sat_node_ext_datas.reserved_item_bytes())
            .saturating_add(self.sat_indi_node_ext_resolve_datas.reserved_item_bytes())
            .saturating_add(self.sat_indi_node_ext_resolve_hashes.reserved_item_bytes())
            .saturating_add(
                self.sat_successor_all_concept_ext_datas
                    .reserved_item_bytes(),
            )
            .saturating_add(
                self.sat_linked_succ_indi_all_concept_ext_datas
                    .reserved_item_bytes(),
            )
            .saturating_add(
                self.sat_successor_concept_extension_maps
                    .reserved_item_bytes(),
            );
        if large_reserved < RELEASE_THRESHOLD {
            return;
        }
        // Release every saturation arena cleared by
        // `clear_saturation_arenas_preserving_capacity` so an RSS-aborted pass
        // returns all multi-GB backing pages to the allocator and OS before
        // exact completion begins.
        self.backward_sat_prop_links.clear_releasing_capacity();
        self.backward_sat_prop_reapply_descs
            .clear_releasing_capacity();
        self.con_sat_descs.clear_releasing_capacity();
        self.con_sat_proc_linkers.clear_releasing_capacity();
        self.critical_sat_concept_queues.clear_releasing_capacity();
        self.critical_sat_concept_type_queues
            .clear_releasing_capacity();
        self.extended_con_ref_linking_datas
            .clear_releasing_capacity();
        self.imp_reapply_con_sat_descs.clear_releasing_capacity();
        self.indi_sat_node_ext_datas.clear_releasing_capacity();
        self.indi_sat_process_node_linkers
            .clear_releasing_capacity();
        self.indi_sat_succ_link_data_linkers
            .clear_releasing_capacity();
        self.linked_role_sat_succ_datas.clear_releasing_capacity();
        self.linked_role_sat_succ_hashes.clear_releasing_capacity();
        self.reapply_con_sat_label_sets.clear_releasing_capacity();
        self.role_backward_sat_prop_hashes
            .clear_releasing_capacity();
        self.role_sat_proc_linkers.clear_releasing_capacity();
        self.sat_atmost_successor_merging_datas
            .clear_releasing_capacity();
        self.sat_atmost_successor_merging_hashes
            .clear_releasing_capacity();
        self.sat_concept_extension_maps.clear_releasing_capacity();
        self.sat_critical_ind_node_con_test_sets
            .clear_releasing_capacity();
        self.sat_critical_ind_node_proc_queues
            .clear_releasing_capacity();
        self.sat_disjunct_common_concept_extraction_datas
            .clear_releasing_capacity();
        self.sat_disjunct_extraction_linkers
            .clear_releasing_capacity();
        self.sat_indi_node_all_concept_ext_datas
            .clear_releasing_capacity();
        self.sat_indi_node_datatype_datas.clear_releasing_capacity();
        self.sat_indi_node_ext_resolve_datas
            .clear_releasing_capacity();
        self.sat_indi_node_ext_resolve_hashes
            .clear_releasing_capacity();
        self.sat_indi_node_functional_concept_ext_datas
            .clear_releasing_capacity();
        self.sat_indi_node_succ_ext_datas.clear_releasing_capacity();
        self.sat_influenced_nominal_sets.clear_releasing_capacity();
        self.sat_linked_succ_indi_all_concept_ext_datas
            .clear_releasing_capacity();
        self.sat_modified_process_update_linkers
            .clear_releasing_capacity();
        self.sat_nodes.clear_releasing_capacity();
        self.sat_nominal_dependent_node_datas
            .clear_releasing_capacity();
        self.sat_nominal_dependent_node_hashes
            .clear_releasing_capacity();
        self.sat_nominal_handling_datas.clear_releasing_capacity();
        self.sat_succ_datas.clear_releasing_capacity();
        self.sat_succ_creation_role_cells.clear_releasing_capacity();
        self.sat_successor_all_concept_ext_datas
            .clear_releasing_capacity();
        self.sat_successor_concept_extension_maps
            .clear_releasing_capacity();
        self.sat_successor_concept_map_interner = HashMap::default();
        self.sat_copy_init_role_linker_interner = HashMap::default();
        self.sat_copy_init_role_linker_sets = HashMap::default();
        self.sat_successor_functional_concept_ext_datas
            .clear_releasing_capacity();
        self.sat_succ_ext_datas.clear_releasing_capacity();
        self.sat_succ_ext_ind_node_proc_queues
            .clear_releasing_capacity();
        self.sat_succ_role_assertion_linkers
            .clear_releasing_capacity();
        crate::mem::release_before_worker_wait();
    }

    /// Invalidate and release an interrupted saturation task after its labels
    /// have been copied into the standalone classifier state.  Callers must
    /// have disabled saturation-node coupling for the following completion
    /// phase; no process-side saturation id remains valid afterwards.
    pub fn release_partial_saturation_state(&mut self) {
        self.clear_saturation_arenas_preserving_capacity();
        self.release_large_partial_saturation_capacity();
    }

    /// Free the tables that only a running saturation reads, once a completed
    /// saturation has been extracted; returns the bytes released.
    ///
    /// The class tests read nodes, labels, concept descriptors, successor
    /// records with their creation roles, the backward-propagation tables per
    /// role and the extension-resolve tables; these stay. What goes is the
    /// work list and the bookkeeping of rule applications still to be
    /// repeated: implications waiting for a second operand, the universal
    /// operands per successor, the successor extensions and the process
    /// linkers.
    ///
    /// The links along which a universal is propagated back and the list of
    /// universals to repeat per role stay as well: the class tests follow
    /// both when they compare a tableau node with a saturated node
    /// (`sat_reapply_descriptors`, `sat_node_role_backward_source_individuals`).
    ///
    /// Ids into the freed tables stay behind in the kept records. They are
    /// never followed: only saturation follows them, and
    /// `run_saturation_on` declines a state released this way until it is
    /// cleared. A reader overlooked here would index an empty table and stop
    /// the worker without an answer; since nothing is allocated in the freed
    /// tables before that clearing, an old id cannot meet a new record.
    pub fn release_saturation_worktables(&mut self) -> usize {
        let mut released = 0usize;
        macro_rules! release {
            ($($field:ident),* $(,)?) => {$(
                debug_assert!(!self.$field.epoch_open());
                if !self.$field.epoch_open() {
                    released += self.$field.reserved_item_bytes();
                    self.$field.clear_releasing_capacity();
                }
            )*};
        }
        release!(
            imp_reapply_con_sat_descs,
            sat_indi_node_all_concept_ext_datas,
            sat_linked_succ_indi_all_concept_ext_datas,
            sat_successor_all_concept_ext_datas,
            sat_succ_ext_datas,
            con_sat_proc_linkers,
        );
        self.saturation_worktables_released = true;
        released
    }

    /// Whether `release_saturation_worktables` ran on the present state.
    #[inline]
    pub fn saturation_worktables_released(&self) -> bool {
        self.saturation_worktables_released
    }

    fn clear_transient_arenas_preserving_capacity(&mut self) {
        self.nodes.clear_preserving_capacity();
        self.edges.clear_preserving_capacity();
        self.distinct_edges.clear_preserving_capacity();
        self.disjoint_edges.clear_preserving_capacity();
        self.con_descs.clear_preserving_capacity();
        self.con_proc_descs.clear_preserving_capacity();
        self.clash_descs.clear_preserving_capacity();
        self.dep_nodes.clear_preserving_capacity();
        self.track_points.clear_preserving_capacity();
        self.dep_links.clear_preserving_capacity();
        self.branch_nodes.clear_preserving_capacity();
        self.branch_instrs.clear_preserving_capacity();
        self.label_sets.clear_preserving_capacity();
        self.core_con_descs.clear_preserving_capacity();
        self.role_succ_hashes.clear_preserving_capacity();
        self.restriction_specs.clear_preserving_capacity();
        self.branching_merging_candidate_linkers
            .clear_preserving_capacity();
        self.indi_sat_block_datas.clear_preserving_capacity();
        self.sat_exp_storing_datas.clear_preserving_capacity();
        self.process_asserted_data_literal_linkers
            .clear_preserving_capacity();
        self.additional_role_assertion_linkers
            .clear_preserving_capacity();
        self.additional_data_assertion_linkers
            .clear_preserving_capacity();
        self.var_bindings.clear_preserving_capacity();
        self.var_binding_descs.clear_preserving_capacity();
        self.var_binding_paths.clear_preserving_capacity();
        self.var_binding_path_descs.clear_preserving_capacity();
        self.var_binding_path_sets.clear_preserving_capacity();
        self.var_binding_path_join_datas.clear_preserving_capacity();
        self.var_binding_path_join_hashes
            .clear_preserving_capacity();
        self.var_binding_path_merging_hashes
            .clear_preserving_capacity();
        self.var_binding_trigger_linkers.clear_preserving_capacity();
        self.var_binding_trigger_hashes.clear_preserving_capacity();
        self.concept_nominal_schema_grounding_datas
            .clear_preserving_capacity();
        self.concept_nominal_schema_grounding_hashes
            .clear_preserving_capacity();
        self.distinct_hashes.clear_preserving_capacity();
        self.conn_succ_sets.clear_preserving_capacity();
        self.conn_succ_corr_hashes.clear_preserving_capacity();
        self.disjoint_succ_role_hashes.clear_preserving_capacity();
        self.nominal_conn_sets.clear_preserving_capacity();
        self.blocking_follow_sets.clear_preserving_capacity();
        self.analized_con_exp_datas.clear_preserving_capacity();
        self.analized_con_exp_linkers.clear_preserving_capacity();
        self.nominal_caching_loss_reactivation_datas
            .clear_preserving_capacity();
        self.nominal_caching_loss_reactivation_hashes
            .clear_preserving_capacity();
        self.successor_individual_atmost_reactivation_datas
            .clear_preserving_capacity();
        self.datatypes_value_space_datas.clear_preserving_capacity();
        self.sig_block_cand_hashes.clear_preserving_capacity();
        self.blocking_test_datas.clear_preserving_capacity();
        self.blocking_alt_datas.clear_preserving_capacity();
        self.inc_exp_datas.clear_preserving_capacity();
        self.cond_reapply_con_descs.clear_preserving_capacity();
        self.reapply_con_descs.clear_preserving_capacity();
        self.con_var_bind_path_set_hashes
            .clear_preserving_capacity();
        self.con_prop_binding_set_hashes.clear_preserving_capacity();
        self.prop_bindings.clear_preserving_capacity();
        self.prop_binding_descs.clear_preserving_capacity();
        self.prop_binding_reapply_con_descs
            .clear_preserving_capacity();
        self.prop_binding_reapply_con_hashes
            .clear_preserving_capacity();
        self.prop_binding_sets.clear_preserving_capacity();
        self.prop_var_bind_trans_exts.clear_preserving_capacity();
        self.prop_rep_trans_exts.clear_preserving_capacity();
        self.rep_var_bind_path_set_datas.clear_preserving_capacity();
        self.rep_var_bind_path_set_migrate_datas
            .clear_preserving_capacity();
        self.rep_var_bind_path_joining_key_datas
            .clear_preserving_capacity();
        self.rep_var_bind_path_joining_key_hashes
            .clear_preserving_capacity();
        self.rep_var_bind_path_set_hashes
            .clear_preserving_capacity();
        self.rep_var_bind_path_hashes.clear_preserving_capacity();
        self.rep_var_bind_path_set_joining_datas
            .clear_preserving_capacity();
        self.rep_var_bind_path_set_joining_hashes
            .clear_preserving_capacity();
        self.rep_joining_datas.clear_preserving_capacity();
        self.rep_joining_hashes.clear_preserving_capacity();
        self.rep_prop_descs.clear_preserving_capacity();
        self.rep_prop_sets.clear_preserving_capacity();
        self.con_rep_prop_set_hashes.clear_preserving_capacity();
        self.backend_neighbour_expansion_controlling_datas
            .clear_preserving_capacity();
        self.backend_sync_datas.clear_preserving_capacity();
        self.blocking_indi_node_cand_hashes
            .clear_preserving_capacity();
        self.blocking_indi_node_cand_datas
            .clear_preserving_capacity();
        self.blocking_indi_node_linked_cand_hashes
            .clear_preserving_capacity();
        self.blocking_indi_node_linked_cand_datas
            .clear_preserving_capacity();
        self.blocking_indi_node_linkers.clear_preserving_capacity();
        self.sig_block_con_exp_datas.clear_preserving_capacity();
        self.reusing_con_exp_datas.clear_preserving_capacity();
        self.signature_blocking_review_sets
            .clear_preserving_capacity();
        self.reusing_review_datas.clear_preserving_capacity();
        self.node_switch_histories.clear_preserving_capacity();
        self.branching_trees.clear_preserving_capacity();
        self.marker_indi_node_hashes.clear_preserving_capacity();
        self.marker_indi_node_datas.clear_preserving_capacity();
        self.unsat_cache_ret_datas.clear_preserving_capacity();
        self.referred_individual_tracking_vectors
            .clear_preserving_capacity();
        self.concept_process_linkers.clear_preserving_capacity();
        self.individual_process_node_linkers
            .clear_preserving_capacity();
        self.backward_prop_links.clear_preserving_capacity();
        self.backward_prop_reapply_descs.clear_preserving_capacity();
        self.role_backward_prop_hashes.clear_preserving_capacity();
        self.linked_data_value_assertion_datas
            .clear_preserving_capacity();
        self.data_value_role_assertion_linkers
            .clear_preserving_capacity();
        self.critical_pred_role_card_datas
            .clear_preserving_capacity();
        self.critical_pred_role_card_hashes
            .clear_preserving_capacity();
        self.individual_merging_hashes.clear_preserving_capacity();
        self.succ_role_hashes.clear_preserving_capacity();
        self.indi_unsorted_proc_queues.clear_preserving_capacity();
        self.indi_rotation_proc_queues.clear_preserving_capacity();
        self.indi_depth_proc_queues.clear_preserving_capacity();
        self.indi_proc_node_descs.clear_preserving_capacity();
        self.indi_proc_queues.clear_preserving_capacity();
        self.indi_custom_priority_proc_queues
            .clear_preserving_capacity();
        self.indi_concept_batch_proc_queues
            .clear_preserving_capacity();
        self.indi_reactivation_proc_queues
            .clear_preserving_capacity();
        self.concept_proc_queues.clear_preserving_capacity();
    }

    fn clear_saturation_arenas_preserving_capacity(&mut self) {
        // The interned descriptors of the automaton lane live in
        // `con_sat_descs`, and its sets are referenced by the labels: both
        // are cleared below, so the lane goes with them.
        self.sat_lane = SatLane::default();
        self.saturation_worktables_released = false;
        self.backward_sat_prop_links.clear_preserving_capacity();
        self.backward_sat_prop_reapply_descs
            .clear_preserving_capacity();
        self.con_sat_descs.clear_preserving_capacity();
        self.con_sat_proc_linkers.clear_preserving_capacity();
        self.critical_sat_concept_queues.clear_preserving_capacity();
        self.critical_sat_concept_type_queues
            .clear_preserving_capacity();
        self.extended_con_ref_linking_datas
            .clear_preserving_capacity();
        self.imp_reapply_con_sat_descs.clear_preserving_capacity();
        self.indi_sat_node_ext_datas.clear_preserving_capacity();
        self.indi_sat_process_node_linkers
            .clear_preserving_capacity();
        self.indi_sat_succ_link_data_linkers
            .clear_preserving_capacity();
        self.linked_role_sat_succ_datas.clear_preserving_capacity();
        self.linked_role_sat_succ_hashes.clear_preserving_capacity();
        self.reapply_con_sat_label_sets.clear_preserving_capacity();
        self.role_backward_sat_prop_hashes
            .clear_preserving_capacity();
        self.role_sat_proc_linkers.clear_preserving_capacity();
        self.sat_atmost_successor_merging_datas
            .clear_preserving_capacity();
        self.sat_atmost_successor_merging_hashes
            .clear_preserving_capacity();
        self.sat_concept_extension_maps.clear_preserving_capacity();
        self.sat_critical_ind_node_con_test_sets
            .clear_preserving_capacity();
        self.sat_critical_ind_node_proc_queues
            .clear_preserving_capacity();
        self.sat_disjunct_common_concept_extraction_datas
            .clear_preserving_capacity();
        self.sat_disjunct_extraction_linkers
            .clear_preserving_capacity();
        self.sat_indi_node_all_concept_ext_datas
            .clear_preserving_capacity();
        self.sat_indi_node_datatype_datas
            .clear_preserving_capacity();
        self.sat_indi_node_ext_resolve_datas
            .clear_preserving_capacity();
        self.sat_indi_node_ext_resolve_hashes
            .clear_preserving_capacity();
        self.sat_indi_node_functional_concept_ext_datas
            .clear_preserving_capacity();
        self.sat_indi_node_succ_ext_datas
            .clear_preserving_capacity();
        self.sat_influenced_nominal_sets.clear_preserving_capacity();
        self.sat_linked_succ_indi_all_concept_ext_datas
            .clear_preserving_capacity();
        self.sat_modified_process_update_linkers
            .clear_preserving_capacity();
        self.sat_nodes.clear_preserving_capacity();
        self.sat_nominal_dependent_node_datas
            .clear_preserving_capacity();
        self.sat_nominal_dependent_node_hashes
            .clear_preserving_capacity();
        self.sat_nominal_handling_datas.clear_preserving_capacity();
        self.sat_succ_datas.clear_preserving_capacity();
        self.sat_succ_creation_role_cells.clear_preserving_capacity();
        self.sat_successor_all_concept_ext_datas
            .clear_preserving_capacity();
        self.sat_successor_concept_extension_maps
            .clear_preserving_capacity();
        // Canonical backings belong to the saturation arenas above. Keeping
        // them here after a non-preserving reset would retain every interned
        // map even though no arena record can reference it any longer.
        self.sat_successor_concept_map_interner.clear();
        self.sat_copy_init_role_linker_interner.clear();
        self.sat_copy_init_role_linker_sets.clear();
        self.sat_successor_functional_concept_ext_datas
            .clear_preserving_capacity();
        self.sat_succ_ext_datas.clear_preserving_capacity();
        self.sat_succ_ext_ind_node_proc_queues
            .clear_preserving_capacity();
        self.sat_succ_role_assertion_linkers
            .clear_preserving_capacity();
    }

    /// Port of `CProcessContext::getUsedProcessTagger` — the owned per-test tagger.
    pub fn used_process_tagger(&self) -> &ProcessTagger {
        &self.used_process_tagger
    }
    /// Mutable access to the owned tagger (the tag-increment path).
    pub fn used_process_tagger_mut(&mut self) -> &mut ProcessTagger {
        &mut self.used_process_tagger
    }

    // --- processing-queue accessor trios ---
    arena_accessors!(
        indi_unsorted_proc_queues,
        IndividualUnsortedProcessingQueue,
        IndividualUnsortedProcessingQueueId,
        indi_unsorted_proc_queue,
        indi_unsorted_proc_queue_mut,
        alloc_indi_unsorted_proc_queue
    );
    arena_accessors!(
        indi_rotation_proc_queues,
        IndividualLinkerRotationProcessingQueue,
        IndividualLinkerRotationProcessingQueueId,
        indi_rotation_proc_queue,
        indi_rotation_proc_queue_mut,
        alloc_indi_rotation_proc_queue
    );
    arena_accessors!(
        indi_depth_proc_queues,
        IndividualDepthProcessingQueue,
        IndividualDepthProcessingQueueId,
        indi_depth_proc_queue,
        indi_depth_proc_queue_mut,
        alloc_indi_depth_proc_queue
    );
    arena_accessors!(
        indi_proc_node_descs,
        IndividualProcessNodeDescriptor,
        IndividualProcessNodeDescriptorId,
        indi_proc_node_desc,
        indi_proc_node_desc_mut,
        alloc_indi_proc_node_desc
    );
    arena_accessors!(
        indi_proc_queues,
        IndividualProcessingQueue,
        IndividualProcessingQueueId,
        indi_proc_queue,
        indi_proc_queue_mut,
        alloc_indi_proc_queue
    );
    arena_accessors!(
        indi_custom_priority_proc_queues,
        IndividualCustomPriorityProcessingQueue,
        IndividualCustomPriorityProcessingQueueId,
        indi_custom_priority_proc_queue,
        indi_custom_priority_proc_queue_mut,
        alloc_indi_custom_priority_proc_queue
    );
    arena_accessors!(
        indi_concept_batch_proc_queues,
        IndividualConceptBatchProcessingQueue,
        IndividualConceptBatchProcessingQueueId,
        indi_concept_batch_proc_queue,
        indi_concept_batch_proc_queue_mut,
        alloc_indi_concept_batch_proc_queue
    );
    arena_accessors!(
        indi_reactivation_proc_queues,
        IndividualReactivationProcessingQueue,
        IndividualReactivationProcessingQueueId,
        indi_reactivation_proc_queue,
        indi_reactivation_proc_queue_mut,
        alloc_indi_reactivation_proc_queue
    );
    // Hand-written Arc-COW accessors — see `label_set*` / the
    // KONCLUDE-PORT-NOTE[cow] on the `label_sets` field.
    /// Resolve an id to a shared borrow (the `obj->` read path). Raw-index
    /// rebuild: the id stays phantom-typed by the inner type (see `label_set`).
    #[inline]
    pub fn concept_proc_queue(&self, id: ConceptProcessingQueueId) -> &ConceptProcessingQueue {
        self.concept_proc_queues.get(Id::new(id.raw)).as_ref()
    }
    /// Resolve an id to a mutable borrow — copy-on-write when shared.
    #[inline]
    pub fn concept_proc_queue_mut(
        &mut self,
        id: ConceptProcessingQueueId,
    ) -> &mut ConceptProcessingQueue {
        std::sync::Arc::make_mut(self.concept_proc_queues.get_mut_journaled(Id::new(id.raw)))
    }
    /// Pool-allocate a new concept processing queue, returning its stable id.
    #[inline]
    pub fn alloc_concept_proc_queue(
        &mut self,
        v: ConceptProcessingQueue,
    ) -> ConceptProcessingQueueId {
        Id::new(self.concept_proc_queues.push(std::sync::Arc::new(v)).raw)
    }
    arena_accessors!(
        branching_merging_candidate_linkers,
        BranchingMergingIndividualNodeCandidateLinker,
        CandidateLinkerId,
        branching_merging_candidate_linker,
        branching_merging_candidate_linker_mut,
        alloc_branching_merging_candidate_linker
    );
    arena_accessors!(
        process_asserted_data_literal_linkers,
        ProcessAssertedDataLiteralLinker,
        ProcessAssertedDataLiteralLinkerId,
        process_asserted_data_literal_linker,
        process_asserted_data_literal_linker_mut,
        alloc_process_asserted_data_literal_linker
    );
    arena_accessors!(
        additional_role_assertion_linkers,
        AdditionalProcessRoleAssertionsLinker,
        AdditionalRoleAssertionsLinkerId,
        additional_role_assertion_linker,
        additional_role_assertion_linker_mut,
        alloc_additional_role_assertion_linker
    );
    arena_accessors!(
        additional_data_assertion_linkers,
        AdditionalProcessDataAssertionsLinker,
        AdditionalDataAssertionsLinkerId,
        additional_data_assertion_linker,
        additional_data_assertion_linker_mut,
        alloc_additional_data_assertion_linker
    );

    /// `CIndividualDepthProcessingQueue::takeNextProcessIndividual` — disjoint
    /// borrow of the depth-queue arena (mut) + the node arena (read).
    pub fn indi_depth_queue_take_next(&mut self, qid: IndividualDepthProcessingQueueId) -> NodeId {
        let ProcessContext {
            ref mut indi_depth_proc_queues,
            ref nodes,
            ..
        } = *self;
        indi_depth_proc_queues
            .get_mut_journaled(qid)
            .take_next_process_individual(nodes)
    }

    /// `CIndividualDepthProcessingQueue::insertProcessIndiviudal` — disjoint borrow.
    pub fn indi_depth_queue_insert(
        &mut self,
        qid: IndividualDepthProcessingQueueId,
        individual: NodeId,
    ) {
        let ProcessContext {
            ref mut indi_depth_proc_queues,
            ref nodes,
            ..
        } = *self;
        indi_depth_proc_queues
            .get_mut_journaled(qid)
            .insert_process_indiviudal(nodes, individual);
    }

    /// `CIndividualProcessingQueue::insertIndiviudalProcessDescriptor` — disjoint borrow.
    pub fn indi_processing_queue_insert_descriptor(
        &mut self,
        qid: IndividualProcessingQueueId,
        desc: IndividualProcessNodeDescriptorId,
    ) {
        let ProcessContext {
            ref mut indi_proc_queues,
            ref indi_proc_node_descs,
            ref nodes,
            ..
        } = *self;
        indi_proc_queues
            .get_mut_journaled(qid)
            .insert_indiviudal_process_descriptor(indi_proc_node_descs, nodes, desc);
    }

    /// `CIndividualProcessingQueue::takeNextProcessIndividualDescriptor`.
    pub fn indi_processing_queue_take_next_descriptor(
        &mut self,
        qid: IndividualProcessingQueueId,
    ) -> IndividualProcessNodeDescriptorId {
        let ProcessContext {
            ref mut indi_proc_queues,
            ref indi_proc_node_descs,
            ref nodes,
            ..
        } = *self;
        indi_proc_queues
            .get_mut_journaled(qid)
            .take_next_process_individual_descriptor(indi_proc_node_descs, nodes)
    }

    /// `CIndividualProcessingQueue::isIndividualQueued` — disjoint borrow.
    pub fn indi_processing_queue_is_individual_queued(
        &mut self,
        qid: IndividualProcessingQueueId,
        individual: NodeId,
    ) -> bool {
        let ProcessContext {
            ref mut indi_proc_queues,
            ref nodes,
            ..
        } = *self;
        indi_proc_queues
            .get_mut_journaled(qid)
            .is_individual_queued(nodes, individual)
    }

    /// `CIndividualCustomPriorityProcessingQueue::takeNextProcessIndividual`.
    pub fn indi_custom_priority_queue_take_next(
        &mut self,
        qid: IndividualCustomPriorityProcessingQueueId,
    ) -> NodeId {
        self.indi_custom_priority_proc_queue_mut(qid)
            .take_next_process_individual()
    }

    /// `CIndividualCustomPriorityProcessingQueue::insertIndiviudal`.
    pub fn indi_custom_priority_queue_insert(
        &mut self,
        qid: IndividualCustomPriorityProcessingQueueId,
        priority: f64,
        individual: NodeId,
    ) {
        self.indi_custom_priority_proc_queue_mut(qid)
            .insert_indiviudal(priority, individual);
    }

    /// `CIndividualReactivationProcessingQueue::insertReactivationIndiviudal` — disjoint borrow.
    pub fn indi_reactivation_queue_insert(
        &mut self,
        qid: IndividualReactivationProcessingQueueId,
        individual: NodeId,
        force_reactivation: bool,
    ) -> bool {
        let ProcessContext {
            ref mut indi_reactivation_proc_queues,
            ref nodes,
            ..
        } = *self;
        indi_reactivation_proc_queues
            .get_mut_journaled(qid)
            .insert_reactivation_indiviudal(nodes, individual, force_reactivation)
    }

    /// `CIndividualReactivationProcessingQueue::hasQueuedIndividual` — disjoint borrow.
    pub fn indi_reactivation_queue_has_queued_individual(
        &self,
        qid: IndividualReactivationProcessingQueueId,
        individual: NodeId,
    ) -> bool {
        let ProcessContext {
            ref indi_reactivation_proc_queues,
            ref nodes,
            ..
        } = *self;
        indi_reactivation_proc_queues
            .get(qid)
            .has_queued_individual(nodes, individual)
    }

    /// `CIndividualConceptBatchProcessingQueue::takeNextConceptProcessIndividual`.
    pub fn indi_concept_batch_queue_take_next(
        &mut self,
        qid: IndividualConceptBatchProcessingQueueId,
        onto: &super::super::model::ontology::OntologyArenas,
    ) -> Option<(super::super::model::ConceptId, NodeId, ConProcDescId)> {
        let ProcessContext {
            ref mut indi_concept_batch_proc_queues,
            ref nodes,
            ref con_proc_descs,
            ref con_descs,
            ..
        } = *self;
        indi_concept_batch_proc_queues
            .get_mut_journaled(qid)
            .take_next_concept_process_individual(nodes, con_proc_descs, con_descs, onto)
    }

    /// `CIndividualConceptBatchProcessingQueue::insertIndiviudalForConcept`.
    pub fn indi_concept_batch_queue_insert_indiviudal_for_concept(
        &mut self,
        qid: IndividualConceptBatchProcessingQueueId,
        onto: &super::super::model::ontology::OntologyArenas,
        concept: super::super::model::ConceptId,
        individual: NodeId,
        con_pro_des: ConProcDescId,
    ) {
        let ProcessContext {
            ref mut indi_concept_batch_proc_queues,
            ref nodes,
            ref con_proc_descs,
            ..
        } = *self;
        indi_concept_batch_proc_queues
            .get_mut_journaled(qid)
            .insert_indiviudal_for_concept(
                nodes,
                con_proc_descs,
                onto,
                concept,
                individual,
                con_pro_des,
            );
    }

    /// `CIndividualConceptBatchProcessingQueue::insertIndiviudalForBindingCount`.
    pub fn indi_concept_batch_queue_insert_indiviudal_for_binding_count(
        &mut self,
        qid: IndividualConceptBatchProcessingQueueId,
        onto: &super::super::model::ontology::OntologyArenas,
        concept: super::super::model::ConceptId,
        bind_count: Cint64,
        individual: NodeId,
        con_pro_des: ConProcDescId,
    ) {
        let ProcessContext {
            ref mut indi_concept_batch_proc_queues,
            ref nodes,
            ref con_proc_descs,
            ref con_descs,
            ..
        } = *self;
        indi_concept_batch_proc_queues
            .get_mut_journaled(qid)
            .insert_indiviudal_for_binding_count(
                nodes,
                con_proc_descs,
                con_descs,
                onto,
                concept,
                bind_count,
                individual,
                con_pro_des,
            );
    }

    /// Allocate a fresh `CIndividualUnsortedProcessingQueue` and run
    /// `initProcessingQueue(prev)` (the db3 `getXxx(create)` allocation site).
    pub fn alloc_unsorted_proc_queue_from_prev(
        &mut self,
        prev: IndividualUnsortedProcessingQueueId,
    ) -> IndividualUnsortedProcessingQueueId {
        let mut q = IndividualUnsortedProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_unsorted_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_unsorted_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualLinkerRotationProcessingQueue` + init from prev.
    pub fn alloc_rotation_proc_queue_from_prev(
        &mut self,
        prev: IndividualLinkerRotationProcessingQueueId,
    ) -> IndividualLinkerRotationProcessingQueueId {
        let mut q = IndividualLinkerRotationProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_rotation_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_rotation_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualDepthProcessingQueue` + init from prev.
    pub fn alloc_depth_proc_queue_from_prev(
        &mut self,
        prev: IndividualDepthProcessingQueueId,
    ) -> IndividualDepthProcessingQueueId {
        let mut q = IndividualDepthProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_depth_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_depth_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualProcessingQueue` + init from prev.
    pub fn alloc_individual_processing_queue_from_prev(
        &mut self,
        prev: IndividualProcessingQueueId,
    ) -> IndividualProcessingQueueId {
        let mut q = IndividualProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualCustomPriorityProcessingQueue` + init from prev.
    pub fn alloc_custom_priority_proc_queue_from_prev(
        &mut self,
        prev: IndividualCustomPriorityProcessingQueueId,
    ) -> IndividualCustomPriorityProcessingQueueId {
        let mut q = IndividualCustomPriorityProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_custom_priority_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_custom_priority_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualConceptBatchProcessingQueue` + init from prev.
    pub fn alloc_concept_batch_proc_queue_from_prev(
        &mut self,
        prev: IndividualConceptBatchProcessingQueueId,
    ) -> IndividualConceptBatchProcessingQueueId {
        let mut q = IndividualConceptBatchProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_concept_batch_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_concept_batch_proc_queue(q)
    }

    /// Allocate a fresh `CIndividualReactivationProcessingQueue` + init from prev.
    pub fn alloc_reactivation_proc_queue_from_prev(
        &mut self,
        prev: IndividualReactivationProcessingQueueId,
    ) -> IndividualReactivationProcessingQueueId {
        let mut q = IndividualReactivationProcessingQueue::new();
        if prev.is_some() {
            let prev_val = self.indi_reactivation_proc_queue(prev).clone();
            q.init_processing_queue(Some(&prev_val));
        } else {
            q.init_processing_queue(None);
        }
        self.alloc_indi_reactivation_proc_queue(q)
    }

    /// Allocate a fresh `CSignatureBlockingReviewSet` + init from prev.
    pub fn alloc_signature_blocking_review_set_from_prev(
        &mut self,
        prev: SignatureBlockingReviewSetId,
    ) -> SignatureBlockingReviewSetId {
        let mut set = SignatureBlockingReviewSet::new();
        if prev.is_some() {
            let prev_val = self.signature_blocking_review_set(prev).clone();
            set.init_signature_blocking_review_set(Some(&prev_val));
        } else {
            set.init_signature_blocking_review_set(None);
        }
        self.alloc_signature_blocking_review_set(set)
    }

    /// Allocate a fresh `CReusingReviewData` + init from prev.
    pub fn alloc_reusing_review_data_from_prev(
        &mut self,
        prev: ReusingReviewDataId,
    ) -> ReusingReviewDataId {
        let mut data = ReusingReviewData::new();
        if prev.is_some() {
            let prev_val = self.reusing_review_data(prev).clone();
            data.init_review_data(Some(&prev_val));
        } else {
            data.init_review_data(None);
        }
        self.alloc_reusing_review_data(data)
    }

    /// Allocate a fresh `CNodeSwitchHistory` + init from prev.
    pub fn alloc_node_switch_history_from_prev(
        &mut self,
        prev: NodeSwitchHistoryId,
    ) -> NodeSwitchHistoryId {
        let mut history = NodeSwitchHistory::new(INVALID);
        if prev.is_some() {
            let prev_val = self.node_switch_history(prev).clone();
            history.init_switch_history(Some(&prev_val));
        } else {
            history.init_switch_history(None);
        }
        self.alloc_node_switch_history(history)
    }

    /// Allocate a fresh `CBranchingTree` + init from prev.
    pub fn alloc_branching_tree_from_prev(&mut self, prev: BranchingTreeId) -> BranchingTreeId {
        let mut tree = BranchingTree::new(INVALID);
        if prev.is_some() {
            let prev_val = self.branching_tree(prev).clone();
            tree.init_branching_tree(Some(&prev_val));
        } else {
            tree.init_branching_tree(None);
        }
        self.alloc_branching_tree(tree)
    }

    /// Allocate a fresh `CReusingIndividualNodeConceptExpansionData` + init from prev.
    pub fn alloc_reusing_con_exp_data_from_prev(
        &mut self,
        prev: ReusingIndividualNodeConceptExpansionDataId,
    ) -> ReusingIndividualNodeConceptExpansionDataId {
        let mut data = ReusingIndividualNodeConceptExpansionData::new();
        if prev.is_some() {
            let prev_val = self.reusing_con_exp_data(prev).clone();
            data.init_reusing_expansion_data(Some(&prev_val));
        } else {
            data.init_reusing_expansion_data(None);
        }
        self.alloc_reusing_con_exp_data(data)
    }

    /// Allocate a fresh `CBackendNeighbourExpansionControllingData` + init from prev.
    pub fn alloc_backend_neighbour_expansion_controlling_data_from_prev(
        &mut self,
        prev: BackendNeighbourExpansionControllingDataId,
    ) -> BackendNeighbourExpansionControllingDataId {
        let mut data = BackendNeighbourExpansionControllingData::new();
        if prev.is_some() {
            let prev_val = self
                .backend_neighbour_expansion_controlling_data(prev)
                .clone();
            data.init_expansion_controlling_data(Some(&prev_val));
        } else {
            data.init_expansion_controlling_data(None);
        }
        self.alloc_backend_neighbour_expansion_controlling_data(data)
    }

    /// Allocate a fresh `CIndividualNodeRepresentativeMemoryBackendCacheSynchronisationData`
    /// and initialize it from the previous snapshot.
    pub fn alloc_backend_sync_data_from_prev(
        &mut self,
        prev: BackendSyncDataId,
    ) -> BackendSyncDataId {
        let mut data = IndividualNodeBackendCacheSynchronisationData::new();
        if prev.is_some() {
            let prev_val = self.backend_sync_data(prev).clone();
            data.init_synchronisation_data(Some(&prev_val));
        } else {
            data.init_synchronisation_data(None);
        }
        self.alloc_backend_sync_data(data)
    }

    /// Port of `CIndividualProcessNode::getConceptProcessingQueue` (the lazy-alloc
    /// create path), lifted to the context because the allocation needs the
    /// `concept_proc_queues` arena that lives here (the W3b node-lazy-getter
    /// convention). Returns `mUseConceptProcessingQueue` (`Id::NONE` when absent and
    /// `create` is false).
    pub fn node_concept_processing_queue(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> ConceptProcessingQueueId {
        if create && self.node(node).concept_processing_queue.is_none() {
            let prev = self.node(node).prev_concept_processing_queue;
            // initProcessingQueue(prev): deep-copy the parent's contents.
            let init_val = if prev.is_some() {
                let mut q = ConceptProcessingQueue::new();
                let prev_val = self.concept_proc_queue(prev).clone();
                q.init_processing_queue(Some(&prev_val));
                q
            } else {
                let mut q = ConceptProcessingQueue::new();
                q.init_processing_queue(None);
                q
            };
            let qid = self.alloc_concept_proc_queue(init_val);
            let n = self.node_mut(node);
            n.concept_processing_queue = qid;
            n.use_concept_processing_queue = qid;
        }
        self.node(node).use_concept_processing_queue
    }

    // --- the accessor trios (the C++ `obj->method()` deref replacement) ---
    arena_accessors!(
        nodes,
        IndividualProcessNode,
        NodeId,
        node,
        node_mut,
        alloc_node
    );
    /// Port-facing individual process-node arena size.
    #[inline]
    /// End of a retained-base class job: release the job's dependency spine.
    ///
    /// The spine arenas (track points, dependency nodes and links, clash and
    /// concept descriptors, branch-tree nodes) are epoch-exempt so DDB marks
    /// survive alternative pops WITHIN a job. Konclude allocates a class
    /// task's spine from that task's memory pool and frees it with the task;
    /// keeping it across every class job of the bridge made these arenas grow
    /// without bound (ore_ont_2792: 29.7M track points after 4,800 jobs, then a
    /// 3.5 GB reallocation failure). The caller has already rolled every
    /// journaled arena back to the retained base, whose state references only
    /// spine ids below `watermark`, and resets every per-job algorithm field.
    pub fn truncate_dependency_spine(&mut self, watermark: [usize; 6]) {
        self.track_points.truncate_to(watermark[0]);
        self.dep_nodes.truncate_to(watermark[1]);
        self.dep_links.truncate_to(watermark[2]);
        self.clash_descs.truncate_to(watermark[3]);
        self.con_descs.truncate_to(watermark[4]);
        self.branch_nodes.truncate_to(watermark[5]);
    }

    /// Debug check for `truncate_dependency_spine`: no surviving track point
    /// may reference a clash list allocated by a released job.
    pub fn retained_spine_dangling_clashes(&self, watermark: [usize; 6]) -> usize {
        (0..watermark[0].min(self.track_points.len()))
            .filter(|&index| {
                let clashes = self
                    .track_points
                    .get(TrackPointId::new(index as Cint64))
                    .clashes;
                clashes.is_some() && clashes.index() >= watermark[3]
            })
            .count()
    }

    /// Diagnostic: lengths of the append-only dependency-spine arenas.
    pub fn spine_lens(&self) -> [usize; 6] {
        [
            self.track_points.len(),
            self.dep_nodes.len(),
            self.dep_links.len(),
            self.clash_descs.len(),
            self.con_descs.len(),
            self.branch_nodes.len(),
        ]
    }

    // --- retained consistency leaf (docs/HYBRID-CB-HT.md §16) ---------------
    /// Open a JOURNALED epoch on the six dependency-spine arenas, which
    /// `push_branch_epoch` leaves epoch-exempt. Inside it the spine still
    /// behaves as watermark memory for the branch epochs of a job (DDB marks
    /// survive alternative pops), but the first change to a spine entry that
    /// existed when the epoch opened saves a rollback copy, so
    /// [`Self::pop_spine_journal_epoch`] restores the opening state exactly:
    /// the marks a class job puts on the retained leaf's nondeterministic
    /// track points do not survive into the next job.
    pub fn push_spine_journal_epoch(&mut self) {
        self.track_points.push_epoch();
        self.dep_nodes.push_epoch();
        self.dep_links.push_epoch();
        self.clash_descs.push_epoch();
        self.con_descs.push_epoch();
        self.branch_nodes.push_epoch();
    }

    /// Close the innermost [`Self::push_spine_journal_epoch`]: restore every
    /// spine entry changed since it opened and drop every entry allocated
    /// since.
    pub fn pop_spine_journal_epoch(&mut self) {
        self.track_points.pop_epoch();
        self.dep_nodes.pop_epoch();
        self.dep_links.pop_epoch();
        self.clash_descs.pop_epoch();
        self.con_descs.pop_epoch();
        self.branch_nodes.pop_epoch();
    }

    #[inline]
    pub fn spine_epoch_depth(&self) -> usize {
        self.con_descs.open_depth()
    }

    #[inline]
    pub fn retained_singleton_base_unmodified(
        &self,
        node_count: usize,
        label_set_count: usize,
        con_desc_count: usize,
        base_epoch_depth: usize,
        base_spine_depth: usize,
    ) -> bool {
        self.nodes.len() >= node_count
            && self.label_sets.len() >= label_set_count
            && self.con_descs.len() >= con_desc_count
            && self.branch_epoch_depth >= base_epoch_depth
            && self.con_descs.open_depth() >= base_spine_depth
            && !self.nodes.has_matching_save_below_since_depth(
                node_count,
                base_epoch_depth,
                |_, orig, cur| {
                    cur.reapply_con_label_set != orig.reapply_con_label_set
                        || cur.has_merged_into_individual_node_id()
                            != orig.has_merged_into_individual_node_id()
                        || cur.has_purged_blocked_processing_restriction_flags()
                            != orig.has_purged_blocked_processing_restriction_flags()
                },
            )
            && !self.label_sets.has_saves_below_since_depth(label_set_count, base_epoch_depth)
            && !self.con_descs.has_saves_below_since_depth(con_desc_count, base_spine_depth)
    }

    #[inline]
    pub fn retained_blocking_base_unmodified(
        &self,
        node_count: usize,
        label_set_count: usize,
        base_epoch_depth: usize,
    ) -> bool {
        self.nodes.len() >= node_count
            && self.label_sets.len() >= label_set_count
            && self.branch_epoch_depth >= base_epoch_depth
            && !self.label_sets.has_saves_below_since_depth(label_set_count, base_epoch_depth)
            && !self.nodes.has_matching_save_below_since_depth(
                node_count,
                base_epoch_depth,
                |_, orig, cur| {
                    cur.use_reapply_con_label_set != orig.use_reapply_con_label_set
                        || cur.has_merged_into_individual_node_id()
                            != orig.has_merged_into_individual_node_id()
                        || cur.is_blockable_individual() != orig.is_blockable_individual()
                },
            )
    }

    /// For a graph that grew from a retained base (`node_count` nodes, epoch
    /// depth `base_epoch_depth`): every node that is new, or whose own data,
    /// label or links may differ from the base. `owners` belongs to the base.
    ///
    /// The journal saves each object at its first mutation after the base. A
    /// node record and a role hash are compared with the saved original,
    /// because many writes to them leave what the blocking test reads as it was:
    /// - a node record that differs only in `blocked_individuals_linker`, the
    ///   list of nodes that it blocks. The test does not read it; it is used to
    ///   queue those nodes again;
    /// - a role hash in which a lookup built an index of the links
    ///   (`same_content_as_base`).
    pub(crate) fn nodes_changed_since_retained_base(
        &self,
        owners: &BaseSatelliteOwners,
        node_count: usize,
        base_epoch_depth: usize,
    ) -> Vec<NodeId> {
        use crate::konclude_ht::model::substrate::ArenaStore;
        fn add<T, S: ArenaStore<T>>(
            out: &mut Vec<NodeId>,
            arena: &Arena<T, S>,
            depth: usize,
            owners: &crate::fxhash::FxHashMap<usize, Vec<NodeId>>,
        ) {
            for ix in arena.saves_below_since_depth(usize::MAX, depth) {
                out.extend(owners.get(&ix).into_iter().flatten());
            }
        }
        let mut out: Vec<NodeId> =
            (node_count..self.nodes.len()).map(|ix| Id::new(ix as Cint64)).collect();
        for (ix, original) in self.nodes.originals_since_depth(base_epoch_depth) {
            let current = self.node(Id::new(ix as Cint64));
            let mut original = original.clone();
            original.blocked_individuals_linker = current.blocked_individuals_linker.clone();
            if original != *current {
                out.push(Id::new(ix as Cint64));
            }
        }
        for ix in self.edges.saves_below_since_depth(usize::MAX, base_epoch_depth) {
            let edge = self.edge(Id::new(ix as Cint64));
            for end in [edge.get_source_individual(), edge.get_destination_individual()] {
                if end.is_some() {
                    out.push(end);
                }
            }
        }
        for (ix, original) in self.role_succ_hashes.originals_since_depth(base_epoch_depth) {
            if !self
                .role_succ_hash(Id::new(ix as Cint64))
                .same_content_as_base(original.as_ref())
            {
                out.extend(owners.role_succ_hashes.get(&ix).into_iter().flatten());
            }
        }
        add(&mut out, &self.label_sets, base_epoch_depth, &owners.label_sets);
        add(&mut out, &self.succ_role_hashes, base_epoch_depth, &owners.succ_role_hashes);
        add(&mut out, &self.conn_succ_sets, base_epoch_depth, &owners.conn_succ_sets);
        add(&mut out, &self.disjoint_succ_role_hashes, base_epoch_depth, &owners.disjoint_succ_role_hashes);
        out
    }

    /// The nodes that use each label set and each table of links now.
    pub(crate) fn satellite_owners(&self) -> BaseSatelliteOwners {
        let mut owners = BaseSatelliteOwners::default();
        for ix in 0..self.nodes.len() {
            let node: NodeId = Id::new(ix as Cint64);
            let n = self.node(node);
            for (map, used) in [
                (&mut owners.label_sets, n.use_reapply_con_label_set.raw),
                (&mut owners.role_succ_hashes, n.use_reapply_role_succ_hash.raw),
                (&mut owners.succ_role_hashes, n.use_succ_role_hash.raw),
                (&mut owners.conn_succ_sets, n.use_conn_succ_set.raw),
                (&mut owners.disjoint_succ_role_hashes, n.use_disjoint_succ_role_hash.raw),
            ] {
                if used >= 0 {
                    map.entry(used as usize).or_default().push(node);
                }
            }
        }
        owners
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    /// Backing capacity retained by per-probe completion-node pool reuse.
    #[cfg(test)]
    #[inline]
    pub fn node_arena_capacity(&self) -> usize {
        self.nodes.capacity()
    }
    arena_accessors!(
        sat_nodes,
        IndividualSaturationProcessNode,
        SatNodeId,
        sat_node,
        sat_node_mut,
        alloc_sat_node
    );
    /// Port-facing `CIndividualSaturationProcessNodeVector::getItemCount`.
    #[inline]
    pub fn sat_node_count(&self) -> usize {
        self.sat_nodes.len()
    }
    arena_accessors!(
        edges,
        IndividualLinkEdge,
        EdgeId,
        edge,
        edge_mut,
        alloc_edge
    );
    /// Whole-arena borrow of the individual-link edge pool for role-successor
    /// iterator snapshots.
    #[inline]
    pub fn edges(&self) -> &Arena<IndividualLinkEdge> {
        &self.edges
    }
    arena_accessors!(
        distinct_edges,
        DistinctEdge,
        DistinctEdgeId,
        distinct_edge,
        distinct_edge_mut,
        alloc_distinct_edge
    );
    /// Whole-arena borrow of the distinct-edge pool (the `CDistinctIterator`
    /// deref path threads `&Arena<DistinctEdge>`, mirroring rs1).
    #[inline]
    pub fn distinct_edges(&self) -> &Arena<DistinctEdge> {
        &self.distinct_edges
    }
    arena_accessors!(
        disjoint_edges,
        DisjointEdge,
        DisjointEdgeId,
        disjoint_edge,
        disjoint_edge_mut,
        alloc_disjoint_edge
    );
    #[inline]
    pub fn con_desc(&self, id: ConDescId) -> &ConceptDescriptor { self.con_descs.get(id) }
    #[inline]
    pub fn con_desc_mut(&mut self, id: ConDescId) -> &mut ConceptDescriptor {
        // Record the first semantic state before an old descriptor is
        // borrowed. Intrusive `next` edits do not change label membership;
        // recycling, polarity changes and dependency changes still invalidate.
        // Descriptors on the free list have `concept == NONE` and are not
        // referenced by any label set until initialized.
        if self.singleton_descriptor_limit.is_some_and(|limit| id.index() < limit) {
            let d = self.con_descs.get(id);
            if d.get_concept().is_some() {
                self.singleton_descriptor_changes.entry(id.index()).or_insert((
                    d.get_concept(), d.is_negated(), d.get_dependency_track_point()));
            }
        }
        self.con_descs.get_mut_journaled(id)
    }
    #[inline]
    pub fn release_con_desc_to_pool(&mut self, id: ConDescId) {
        self.singleton_descriptor_changes.remove(&id.index());
        let d = self.con_descs.get_mut_journaled(id);
        d.concept = ConceptId::NONE;
        d.negated = false;
        d.next = ConDescId::NONE;
        d.dep_track_point = TrackPointId::NONE;
    }
    #[inline]
    pub fn alloc_con_desc(&mut self, value: ConceptDescriptor) -> ConDescId { self.con_descs.push(value) }
    pub(crate) fn singleton_cache_scan_epoch(&mut self) -> u64 {
        let mut changed = false;
        for (index, previous) in self.singleton_descriptor_changes.drain() {
            let d = self.con_descs.get(Id::new(index as Cint64));
            if previous != (d.get_concept(),d.is_negated(),d.get_dependency_track_point()) {
                changed = true;
                self.singleton_changed_descriptors.push(index);
            }
        }
        if changed {
            self.singleton_descriptor_epoch = self.singleton_descriptor_epoch.checked_add(1)
                .expect("singleton descriptor epoch overflow");
        }
        self.singleton_descriptor_limit = Some(self.con_descs.len());
        self.singleton_descriptor_epoch
    }
    pub(crate) fn take_singleton_changed_descriptors(&mut self) -> Vec<usize> {
        std::mem::take(&mut self.singleton_changed_descriptors)
    }
    pub(crate) fn singleton_cache_has_semantic_descriptor_changes(&mut self) -> bool {
        let any_changed = self.singleton_descriptor_changes.iter().any(|(&index, &previous)| {
            let d = self.con_descs.get(Id::new(index as Cint64));
            previous != (d.get_concept(), d.is_negated(), d.get_dependency_track_point())
        });
        if !any_changed {
            self.singleton_descriptor_changes.clear();
            self.singleton_descriptor_limit = Some(self.con_descs.len());
        }
        any_changed
    }
    pub(crate) fn end_singleton_cache_scope(&mut self) {
        self.singleton_descriptor_limit = None;
        self.singleton_descriptor_changes.clear();
        self.singleton_changed_descriptors.clear();
    }

    /// Retain every COW label object that owns a map visible through this label.
    /// Shared aliases are resolved afresh, including aliases of additional maps.
    /// Whether `snapshot` equals `singleton_label_snapshot(id)` (pointer
    /// identity and mutation stamp of every label object in the alias chain),
    /// without building the vector or touching reference counts.
    pub(crate) fn singleton_label_snapshot_matches(
        &self,
        id: LabelSetId,
        snapshot: &[(*const ReapplyConceptLabelSet, u64)],
    ) -> bool {
        let mut parts = snapshot.iter();
        let Some(&(first_ptr, first_stamp)) = parts.next() else { return false };
        let first_arc = self.label_sets.get(Id::new(id.raw));
        if std::sync::Arc::as_ptr(first_arc) != first_ptr || first_arc.singleton_stamp != first_stamp {
            return false;
        }
        let mut next = match &self.label_set(id).additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Shared(alias) => Some(*alias), _ => None,
        };
        while let Some(alias) = next {
            let Some(&(part_ptr, part_stamp)) = parts.next() else { return false };
            let part_arc = self.label_sets.get(Id::new(alias.label_set.raw));
            if std::sync::Arc::as_ptr(part_arc) != part_ptr || part_arc.singleton_stamp != part_stamp {
                return false;
            }
            next = match alias.which {
                AdditionalMapSlot::Main => None,
                AdditionalMapSlot::Additional => match &self.label_set(alias.label_set).additional_concept_des_dep_map {
                    AdditionalDesDepMapRef::Shared(alias) => Some(*alias), _ => None,
                },
            };
        }
        parts.next().is_none()
    }

    pub(crate) fn singleton_label_snapshot(&self, id: LabelSetId)
        -> Vec<(*const ReapplyConceptLabelSet, u64)> {
        let first_arc = self.label_sets.get(Id::new(id.raw));
        let mut result = vec![(std::sync::Arc::as_ptr(first_arc), first_arc.singleton_stamp)];
        let mut next = match &self.label_set(id).additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Shared(alias) => Some(*alias), _ => None,
        };
        while let Some(alias) = next {
            let part_arc = self.label_sets.get(Id::new(alias.label_set.raw));
            result.push((std::sync::Arc::as_ptr(part_arc), part_arc.singleton_stamp));
            next = match alias.which {
                AdditionalMapSlot::Main => None,
                AdditionalMapSlot::Additional => match &self.label_set(alias.label_set).additional_concept_des_dep_map {
                    AdditionalDesDepMapRef::Shared(alias) => Some(*alias), _ => None,
                },
            };
        }
        result
    }
    /// Port-facing concept descriptor arena size.
    #[inline]
    pub fn con_desc_count(&self) -> usize {
        self.con_descs.len()
    }
    /// Clash descriptor arena size (for bounds-safe diagnostic dumps after epoch rollback).
    #[inline]
    pub fn clash_desc_count(&self) -> usize {
        self.clash_descs.len()
    }
    /// Dependency track-point arena size.
    #[inline]
    pub fn track_point_count(&self) -> usize {
        self.track_points.len()
    }
    /// Branch-node arena size.
    #[inline]
    pub fn branch_node_count(&self) -> usize {
        self.branch_nodes.len()
    }
    /// Dependency-node arena size.
    #[inline]
    pub fn dep_node_count(&self) -> usize {
        self.dep_nodes.len()
    }
    /// Dependency-link arena size.
    #[inline]
    pub fn dep_link_count(&self) -> usize {
        self.dep_links.len()
    }
    arena_accessors!(
        con_proc_descs,
        ConceptProcessDescriptor,
        ConProcDescId,
        con_proc_desc,
        con_proc_desc_mut,
        alloc_con_proc_desc
    );
    arena_accessors!(
        concept_process_linkers,
        ConceptProcessLinker,
        ConceptProcessLinkerId,
        concept_process_linker,
        concept_process_linker_mut,
        alloc_concept_process_linker
    );
    arena_accessors!(
        individual_process_node_linkers,
        IndividualProcessNodeLinker,
        IndividualProcessNodeLinkerId,
        individual_process_node_linker,
        individual_process_node_linker_mut,
        alloc_individual_process_node_linker
    );

    /// Port of `CIndividualProcessNodeLinker::append(oldHead)` for arena ids.
    pub fn append_individual_process_node_linker_chain(
        &mut self,
        linker: IndividualProcessNodeLinkerId,
        appending_list: IndividualProcessNodeLinkerId,
    ) -> IndividualProcessNodeLinkerId {
        if linker.is_none() {
            return appending_list;
        }
        let mut last = linker;
        loop {
            let next = self.individual_process_node_linker(last).get_next();
            if next.is_none() {
                break;
            }
            last = next;
        }
        self.individual_process_node_linker_mut(last)
            .set_next(appending_list);
        linker
    }
    arena_accessors!(
        backward_prop_links,
        BackwardPropagationLink,
        BackwardPropagationLinkId,
        backward_prop_link,
        backward_prop_link_mut,
        alloc_backward_prop_link
    );
    arena_accessors!(
        backward_prop_reapply_descs,
        BackwardPropagationReapplyDescriptor,
        BackwardPropagationReapplyDescriptorId,
        backward_prop_reapply_desc,
        backward_prop_reapply_desc_mut,
        alloc_backward_prop_reapply_desc
    );
    arena_accessors!(
        role_backward_prop_hashes,
        RoleBackwardPropagationHash,
        RoleBackwardPropagationHashId,
        role_backward_prop_hash,
        role_backward_prop_hash_mut,
        alloc_role_backward_prop_hash
    );

    /// Port of `CBackwardPropagationLink::append(oldHead)` for arena ids.
    pub fn append_backward_propagation_link_chain(
        &mut self,
        head: BackwardPropagationLinkId,
        old_head: BackwardPropagationLinkId,
    ) -> BackwardPropagationLinkId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.backward_prop_link(tail).next.is_some() {
            tail = self.backward_prop_link(tail).next;
        }
        self.backward_prop_link_mut(tail).next = old_head;
        head
    }

    /// Port of `CBackwardPropagationReapplyDescriptor::append(oldHead)` for arena ids.
    pub fn append_backward_propagation_reapply_descriptor_chain(
        &mut self,
        head: BackwardPropagationReapplyDescriptorId,
        old_head: BackwardPropagationReapplyDescriptorId,
    ) -> BackwardPropagationReapplyDescriptorId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.backward_prop_reapply_desc(tail).next.is_some() {
            tail = self.backward_prop_reapply_desc(tail).next;
        }
        self.backward_prop_reapply_desc_mut(tail).next = old_head;
        head
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleBackwardPropagationHash`.
    pub fn node_role_backward_propagation_hash(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> RoleBackwardPropagationHashId {
        if node.is_none() {
            return RoleBackwardPropagationHashId::NONE;
        }
        if self.node(node).role_back_prop_hash.is_none() && create {
            let hash =
                self.alloc_role_backward_prop_hash(RoleBackwardPropagationHash::new(INVALID));
            self.node_mut(node).role_back_prop_hash = hash;
        }
        self.node(node).role_back_prop_hash
    }

    /// Context-threaded port of `CRoleBackwardPropagationHash::addBackwardPropagationLink`.
    pub fn role_backward_prop_hash_add_backward_propagation_link(
        &mut self,
        hash: RoleBackwardPropagationHashId,
        role: RoleId,
        link: BackwardPropagationLinkId,
    ) -> BackwardPropagationReapplyDescriptorId {
        if hash.is_none() || link.is_none() {
            return BackwardPropagationReapplyDescriptorId::NONE;
        }
        let (old_head, reapply_linker) = {
            let data = self
                .role_backward_prop_hash(hash)
                .role_back_prop_data_hash
                .get(&role);
            let old_head = data
                .map(|data| data.link_linker)
                .unwrap_or(BackwardPropagationLinkId::NONE);
            let reapply_linker = data
                .map(|data| data.reapply_linker)
                .unwrap_or(BackwardPropagationReapplyDescriptorId::NONE);
            (old_head, reapply_linker)
        };

        if old_head.is_some()
            && self.backward_prop_link(old_head).get_source_individual()
                == self.backward_prop_link(link).get_source_individual()
        {
            return BackwardPropagationReapplyDescriptorId::NONE;
        }

        let new_head = self.append_backward_propagation_link_chain(link, old_head);
        self.role_backward_prop_hash_mut(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardPropagationHashData::new)
            .link_linker = new_head;
        reapply_linker
    }

    /// Context-threaded port of
    /// `CRoleBackwardPropagationHash::addBackwardPropagationConceptDescriptor`.
    pub fn role_backward_prop_hash_add_backward_propagation_concept_descriptor(
        &mut self,
        hash: RoleBackwardPropagationHashId,
        role: RoleId,
        reapply_con_des: BackwardPropagationReapplyDescriptorId,
    ) -> BackwardPropagationLinkId {
        if hash.is_none() || reapply_con_des.is_none() {
            return BackwardPropagationLinkId::NONE;
        }
        let (old_head, link_linker) = {
            let data = self
                .role_backward_prop_hash(hash)
                .role_back_prop_data_hash
                .get(&role);
            let old_head = data
                .map(|data| data.reapply_linker)
                .unwrap_or(BackwardPropagationReapplyDescriptorId::NONE);
            let link_linker = data
                .map(|data| data.link_linker)
                .unwrap_or(BackwardPropagationLinkId::NONE);
            (old_head, link_linker)
        };
        let new_head =
            self.append_backward_propagation_reapply_descriptor_chain(reapply_con_des, old_head);
        self.role_backward_prop_hash_mut(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardPropagationHashData::new)
            .reapply_linker = new_head;
        link_linker
    }
    arena_accessors!(
        clash_descs,
        ClashDescriptor,
        ClashDescId,
        clash_desc,
        clash_desc_mut,
        alloc_clash_desc
    );

    /// Port of `CClashedDependencyDescriptor::append(oldHead)` for arena ids.
    pub fn append_clash_descriptor_chain(
        &mut self,
        head: ClashDescId,
        old_head: ClashDescId,
    ) -> ClashDescId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.clash_desc(tail).next.is_some() {
            tail = self.clash_desc(tail).next;
        }
        self.clash_desc_mut(tail).next = old_head;
        head
    }
    arena_accessors!(
        dep_nodes,
        DependencyNode,
        DependencyId,
        dep_node,
        dep_node_mut,
        alloc_dep_node
    );
    arena_accessors!(
        track_points,
        DependencyTrackPoint,
        TrackPointId,
        track_point,
        track_point_mut,
        alloc_track_point
    );
    arena_accessors!(
        dep_links,
        DependencyLink,
        DepLinkId,
        dep_link,
        dep_link_mut,
        alloc_dep_link
    );
    arena_accessors!(
        branch_nodes,
        BranchTreeNode,
        BranchNodeId,
        branch_node,
        branch_node_mut,
        alloc_branch_node
    );
    /// Port-owned helper for `CBranchingTree::getBranchTreeNode` child creation.
    pub fn alloc_branch_child_node(
        &mut self,
        parent_branch_tree_node: BranchNodeId,
        sat_calc_task: Cint64,
    ) -> BranchNodeId {
        let branch_node = self.alloc_branch_node(BranchTreeNode::new());
        if parent_branch_tree_node.is_some() {
            BranchTreeNode::init_branching_child_node(
                &mut self.branch_nodes,
                branch_node,
                parent_branch_tree_node,
                sat_calc_task,
            );
        } else {
            self.branch_node_mut(branch_node)
                .init_branching_root_node(branch_node, sat_calc_task);
        }
        branch_node
    }
    /// Port-owned helper for
    /// `CNonDeterministicDependencyNode::getDependencyTrackPointBranch`.
    pub fn dependency_track_point_branch(&mut self, dependency_node: DependencyId) -> TrackPointId {
        self.dep_nodes
            .get_mut_journaled(dependency_node)
            .get_dependency_track_point_branch(dependency_node, &mut self.track_points)
    }

    /// Port-owned helper for `CDeterministicDependencyNode::updateBranchingTag`.
    pub fn update_dependency_branching_tag(&mut self, dependency_node: DependencyId) -> bool {
        self.dep_nodes
            .get_mut_journaled(dependency_node)
            .update_branching_tag(&self.track_points, &self.dep_links)
    }

    /// Port-owned helper for `CNonDeterministicDependencyNode::updateBranchingTags`.
    pub fn update_dependency_branching_tags(&mut self, dependency_node: DependencyId) -> bool {
        self.dep_nodes
            .get_mut_journaled(dependency_node)
            .update_branching_tags(&mut self.track_points, &self.dep_links)
    }
    arena_accessors!(
        branch_instrs,
        BranchingInstruction,
        BranchInstrId,
        branch_instr,
        branch_instr_mut,
        alloc_branch_instr
    );
    // Hand-written Arc-COW accessors (see the KONCLUDE-PORT-NOTE[cow] on the
    // field): same signatures the macro would generate, so no call-site
    // changes — the read path derefs the Arc, the mutate path journals the
    // O(1) Arc clone and deep-copies only when the slot is shared.
    /// Resolve an id to a shared borrow (the `obj->` read path).
    /// (`LabelSetId` stays phantom-typed by the INNER type; the Arc wrapper is
    /// an arena-internal representation detail, hence the raw-index rebuild.)
    #[inline]
    pub fn label_set(&self, id: LabelSetId) -> &ReapplyConceptLabelSet {
        self.label_sets.get(Id::new(id.raw)).as_ref()
    }
    /// Resolve an id to a mutable borrow — copy-on-write when shared.
    #[inline]
    pub fn label_set_mut(&mut self, id: LabelSetId) -> &mut ReapplyConceptLabelSet {
        let stamp = self.next_label_singleton_stamp;
        self.next_label_singleton_stamp += 1;
        let ls = std::sync::Arc::make_mut(self.label_sets.get_mut_journaled(Id::new(id.raw)));
        ls.singleton_stamp = stamp;
        ls
    }
    /// Pool-allocate a new label set, returning its stable id.
    #[inline]
    pub fn alloc_label_set(&mut self, mut v: ReapplyConceptLabelSet) -> LabelSetId {
        v.singleton_stamp = self.next_label_singleton_stamp;
        self.next_label_singleton_stamp += 1;
        Id::new(self.label_sets.push(std::sync::Arc::new(v)).raw)
    }
    arena_accessors!(
        core_con_descs,
        CoreConceptDescriptor,
        CoreConceptDescriptorId,
        core_con_desc,
        core_con_desc_mut,
        alloc_core_con_desc
    );
    /// Port-facing concept label-set arena size.
    #[inline]
    pub fn label_set_count(&self) -> usize {
        self.label_sets.len()
    }

    /// Context-threaded port of
    /// `CCoreConceptDescriptor::initCoreConceptDescriptor` +
    /// `CReapplyConceptLabelSet::addCoreConceptDescriptor`.
    pub fn label_set_add_core_concept_descriptor(
        &mut self,
        label_set: LabelSetId,
        concept_descriptor: ConDescId,
    ) -> CoreConceptDescriptorId {
        let mut core_con_des = CoreConceptDescriptor::new();
        core_con_des.init_core_concept_descriptor(concept_descriptor);
        let core_con_des = self.alloc_core_con_desc(core_con_des);
        let old_head = self
            .label_set(label_set)
            .get_core_concept_descriptor_linker();
        self.core_con_desc_mut(core_con_des).append(old_head);
        self.label_set_mut(label_set)
            .add_core_concept_descriptor(core_con_des);
        core_con_des
    }
    // Hand-written Arc-COW accessors (see the KONCLUDE-PORT-NOTE[cow] on the
    // `label_sets` field): same signatures the macro generated, raw-index id
    // rebuild at the Arc boundary.
    /// Resolve an id to a shared borrow (the `obj->` read path).
    #[inline]
    pub fn role_succ_hash(&self, id: RoleSuccHashId) -> &ReapplyRoleSuccessorHash {
        self.role_succ_hashes.get(Id::new(id.raw)).as_ref()
    }
    /// Resolve an id to a mutable borrow — copy-on-write when shared.
    #[inline]
    pub fn role_succ_hash_mut(&mut self, id: RoleSuccHashId) -> &mut ReapplyRoleSuccessorHash {
        std::sync::Arc::make_mut(self.role_succ_hashes.get_mut_journaled(Id::new(id.raw)))
    }
    /// Pool-allocate a new role-successor hash, returning its stable id.
    #[inline]
    pub fn alloc_role_succ_hash(&mut self, v: ReapplyRoleSuccessorHash) -> RoleSuccHashId {
        Id::new(self.role_succ_hashes.push(std::sync::Arc::new(v)).raw)
    }
    arena_accessors!(
        restriction_specs,
        BranchingMergingProcessingRestrictionSpecification,
        RestrictionSpecId,
        restriction_spec,
        restriction_spec_mut,
        alloc_restriction_spec
    );
    arena_accessors!(
        indi_sat_block_datas,
        IndividualNodeSaturationBlockingData,
        IndiSatBlockDataId,
        indi_sat_block_data,
        indi_sat_block_data_mut,
        alloc_indi_sat_block_data
    );
    arena_accessors!(
        sat_exp_storing_datas,
        IndividualNodeSatisfiableExpandingCacheStoringData,
        IndividualNodeSatisfiableExpandingCacheStoringDataId,
        sat_exp_storing_data,
        sat_exp_storing_data_mut,
        alloc_sat_exp_storing_data
    );
    arena_accessors!(
        extended_con_ref_linking_datas,
        ExtendedConceptReferenceLinkingData,
        super::stubs::ExtendedConceptReferenceLinkingDataId,
        extended_con_ref_linking_data,
        extended_con_ref_linking_data_mut,
        alloc_extended_con_ref_linking_data
    );
    /// Port-facing saturation concept-reference arena size.
    #[inline]
    pub fn extended_con_ref_linking_data_count(&self) -> usize {
        self.extended_con_ref_linking_datas.len()
    }

    // --- W2.7 variable-binding-path satellite trios ---
    arena_accessors!(
        var_bindings,
        VariableBinding,
        VarBindingId,
        var_binding,
        var_binding_mut,
        alloc_var_binding
    );
    arena_accessors!(
        var_binding_descs,
        VariableBindingDescriptor,
        VarBindingDescriptorId,
        var_binding_des,
        var_binding_des_mut,
        alloc_var_binding_des
    );
    arena_accessors!(
        var_binding_paths,
        VariableBindingPath,
        VarBindingPathId,
        vbpath,
        vbpath_mut,
        alloc_vbpath
    );
    arena_accessors!(
        var_binding_path_descs,
        VariableBindingPathDescriptor,
        VarBindingPathDescriptorId,
        vbpath_des,
        vbpath_des_mut,
        alloc_vbpath_des
    );
    arena_accessors!(
        var_binding_path_sets,
        VariableBindingPathSet,
        VarBindingPathSetId,
        vbpath_set,
        vbpath_set_mut,
        alloc_vbpath_set
    );
    arena_accessors!(
        var_binding_path_join_datas,
        VariableBindingPathJoiningData,
        VarBindingPathJoiningDataId,
        vbpath_join_data,
        vbpath_join_data_mut,
        alloc_vbpath_join_data
    );
    arena_accessors!(
        var_binding_path_join_hashes,
        VariableBindingPathJoiningHash,
        VariableBindingPathJoiningHashId,
        vbpath_join_hash,
        vbpath_join_hash_mut,
        alloc_vbpath_join_hash
    );
    arena_accessors!(
        var_binding_path_merging_hashes,
        VariableBindingPathMergingHash,
        VariableBindingPathMergingHashId,
        vbpath_merging_hash,
        vbpath_merging_hash_mut,
        alloc_vbpath_merging_hash
    );
    arena_accessors!(
        var_binding_trigger_linkers,
        VariableBindingTriggerLinker,
        VarBindingTriggerLinkerId,
        vbtrigger_linker,
        vbtrigger_linker_mut,
        alloc_vbtrigger_linker
    );
    arena_accessors!(
        var_binding_trigger_hashes,
        VariableBindingTriggerHash,
        VariableBindingTriggerHashId,
        vbtrigger_hash,
        vbtrigger_hash_mut,
        alloc_vbtrigger_hash
    );
    arena_accessors!(
        concept_nominal_schema_grounding_datas,
        ConceptNominalSchemaGroundingData,
        ConceptNominalSchemaGroundingDataId,
        grounding_data,
        grounding_data_mut,
        alloc_grounding_data
    );
    arena_accessors!(
        concept_nominal_schema_grounding_hashes,
        ConceptNominalSchemaGroundingHash,
        ConceptNominalSchemaGroundingHashId,
        grounding_hash,
        grounding_hash_mut,
        alloc_grounding_hash
    );

    // --- W2.7 distinct / connection-successor / disjoint-role satellite trios ---
    // Hand-written Arc-COW accessors (see the KONCLUDE-PORT-NOTE[cow] on the
    // `label_sets` field).
    /// Resolve an id to a shared borrow (the `obj->` read path).
    #[inline]
    pub fn distinct_hash(&self, id: DistinctHashId) -> &DistinctHash {
        self.distinct_hashes.get(Id::new(id.raw)).as_ref()
    }
    /// Resolve an id to a mutable borrow — copy-on-write when shared.
    #[inline]
    pub fn distinct_hash_mut(&mut self, id: DistinctHashId) -> &mut DistinctHash {
        std::sync::Arc::make_mut(self.distinct_hashes.get_mut_journaled(Id::new(id.raw)))
    }
    /// Pool-allocate a new distinct hash, returning its stable id.
    #[inline]
    pub fn alloc_distinct_hash(&mut self, v: DistinctHash) -> DistinctHashId {
        Id::new(self.distinct_hashes.push(std::sync::Arc::new(v)).raw)
    }
    /// Number of per-node distinct hashes currently live in this probe's arena
    /// (reset to 0 between independent probes and truncated on backtracking).
    #[inline]
    pub fn distinct_hash_count(&self) -> usize {
        self.distinct_hashes.len()
    }
    arena_accessors!(
        conn_succ_sets,
        ConnectionSuccessorSet,
        ConnectionSuccessorSetId,
        conn_succ_set,
        conn_succ_set_mut,
        alloc_conn_succ_set
    );
    arena_accessors!(
        conn_succ_corr_hashes,
        ConnectionSuccessorCorrectionHash,
        ConnectionSuccessorCorrectionHashId,
        conn_succ_corr_hash,
        conn_succ_corr_hash_mut,
        alloc_conn_succ_corr_hash
    );
    arena_accessors!(
        disjoint_succ_role_hashes,
        DisjointSuccessorRoleHash,
        DisjointSuccessorRoleHashId,
        disjoint_succ_role_hash,
        disjoint_succ_role_hash_mut,
        alloc_disjoint_succ_role_hash
    );
    arena_accessors!(
        nominal_conn_sets,
        SuccessorConnectedNominalSet,
        SuccessorConnectedNominalSetId,
        nominal_conn_set,
        nominal_conn_set_mut,
        alloc_nominal_conn_set
    );
    arena_accessors!(
        blocking_follow_sets,
        BlockingFollowSet,
        BlockingFollowSetId,
        blocking_follow_set,
        blocking_follow_set_mut,
        alloc_blocking_follow_set
    );
    arena_accessors!(
        analized_con_exp_datas,
        IndividualNodeAnalizedConceptExpansionData,
        IndividualNodeAnalizedConceptExpansionDataId,
        analized_con_exp_data,
        analized_con_exp_data_mut,
        alloc_analized_con_exp_data
    );
    arena_accessors!(
        analized_con_exp_linkers,
        AnalizedConceptExpansionLinker,
        AnalizedConceptExpansionLinkerId,
        analized_con_exp_linker,
        analized_con_exp_linker_mut,
        alloc_analized_con_exp_linker
    );

    /// Port-facing helper for `CLinkerBase::getCount` on a
    /// `CAnalizedConceptExpansionLinker` chain.
    pub fn analized_con_exp_linker_count(
        &self,
        mut linker: AnalizedConceptExpansionLinkerId,
    ) -> Cint64 {
        let mut count = 0;
        while linker.is_some() {
            count += 1;
            linker = self.analized_con_exp_linker(linker).get_next();
        }
        count
    }

    /// Port-facing helper for `CLinkerBase::append` on
    /// `CAnalizedConceptExpansionLinker`.
    pub fn analized_con_exp_linker_append(
        &mut self,
        linker: AnalizedConceptExpansionLinkerId,
        appending_list: AnalizedConceptExpansionLinkerId,
    ) -> AnalizedConceptExpansionLinkerId {
        if linker.is_none() {
            return appending_list;
        }
        let mut last = linker;
        loop {
            let next = self.analized_con_exp_linker(last).get_next();
            if next.is_none() {
                self.analized_con_exp_linker_mut(last)
                    .set_next(appending_list);
                return linker;
            }
            last = next;
        }
    }
    arena_accessors!(
        sat_nominal_handling_datas,
        SaturationIndividualNodeNominalHandlingData,
        SaturationIndividualNodeNominalHandlingDataId,
        sat_nominal_handling_data,
        sat_nominal_handling_data_mut,
        alloc_sat_nominal_handling_data
    );
    arena_accessors!(
        nominal_caching_loss_reactivation_datas,
        NominalCachingLossReactivationData,
        NominalCachingLossReactivationDataId,
        nominal_caching_loss_reactivation_data,
        nominal_caching_loss_reactivation_data_mut,
        alloc_nominal_caching_loss_reactivation_data
    );
    arena_accessors!(
        nominal_caching_loss_reactivation_hashes,
        NominalCachingLossReactivationHash,
        NominalCachingLossReactivationHashId,
        nominal_caching_loss_reactivation_hash,
        nominal_caching_loss_reactivation_hash_mut,
        alloc_nominal_caching_loss_reactivation_hash
    );
    arena_accessors!(
        sat_succ_ext_ind_node_proc_queues,
        SaturationSuccessorExtensionIndividualNodeProcessingQueue,
        SaturationSuccessorExtensionIndividualNodeProcessingQueueId,
        sat_succ_ext_ind_node_proc_queue,
        sat_succ_ext_ind_node_proc_queue_mut,
        alloc_sat_succ_ext_ind_node_proc_queue
    );
    arena_accessors!(
        sat_critical_ind_node_proc_queues,
        CriticalIndividualNodeProcessingQueue,
        CriticalIndividualNodeProcessingQueueId,
        sat_critical_ind_node_proc_queue,
        sat_critical_ind_node_proc_queue_mut,
        alloc_sat_critical_ind_node_proc_queue
    );
    arena_accessors!(
        sat_critical_ind_node_con_test_sets,
        CriticalIndividualNodeConceptTestSet,
        CriticalIndividualNodeConceptTestSetId,
        sat_critical_ind_node_con_test_set,
        sat_critical_ind_node_con_test_set_mut,
        alloc_sat_critical_ind_node_con_test_set
    );
    arena_accessors!(
        critical_sat_concept_queues,
        CriticalSaturationConceptQueue,
        CriticalSaturationConceptQueueId,
        critical_sat_concept_queue,
        critical_sat_concept_queue_mut,
        alloc_critical_sat_concept_queue
    );
    arena_accessors!(
        critical_sat_concept_type_queues,
        CriticalSaturationConceptTypeQueues,
        CriticalSaturationConceptTypeQueuesId,
        critical_sat_concept_type_queues,
        critical_sat_concept_type_queues_mut,
        alloc_critical_sat_concept_type_queues
    );
    arena_accessors!(
        sat_influenced_nominal_sets,
        SaturationInfluencedNominalSet,
        SaturationInfluencedNominalSetId,
        sat_influenced_nominal_set,
        sat_influenced_nominal_set_mut,
        alloc_sat_influenced_nominal_set
    );
    arena_accessors!(
        sat_nominal_dependent_node_hashes,
        SaturationNominalDependentNodeHash,
        SaturationNominalDependentNodeHashId,
        sat_nominal_dependent_node_hash,
        sat_nominal_dependent_node_hash_mut,
        alloc_sat_nominal_dependent_node_hash
    );
    arena_accessors!(
        sat_nominal_dependent_node_datas,
        SaturationNominalDependentNodeData,
        SaturationNominalDependentNodeDataId,
        sat_nominal_dependent_node_data,
        sat_nominal_dependent_node_data_mut,
        alloc_sat_nominal_dependent_node_data
    );
    arena_accessors!(
        successor_individual_atmost_reactivation_datas,
        SuccessorIndividualATMOSTReactivationData,
        ATMOSTReactivationDataId,
        successor_individual_atmost_reactivation_data,
        successor_individual_atmost_reactivation_data_mut,
        alloc_successor_individual_atmost_reactivation_data
    );
    arena_accessors!(
        datatypes_value_space_datas,
        DatatypesValueSpaceData,
        DatatypesValueSpaceDataId,
        datatypes_value_space_data,
        datatypes_value_space_data_mut,
        alloc_datatypes_value_space_data
    );

    // --- W2.7 reapply / signature-blocking / incremental-expansion satellite trios ---
    arena_accessors!(
        sig_block_cand_hashes,
        SignatureBlockingCandidateHash,
        SigBlockCandHashId,
        sig_block_cand_hash,
        sig_block_cand_hash_mut,
        alloc_sig_block_cand_hash
    );
    arena_accessors!(
        blocking_test_datas,
        IndividualNodeBlockingTestData,
        BlockingTestDataId,
        blocking_test_data,
        blocking_test_data_mut,
        alloc_blocking_test_data
    );
    arena_accessors!(
        blocking_alt_datas,
        BlockingAlternativeSignatureBlockingCandidateData,
        BlockingAltDataId,
        blocking_alt_data,
        blocking_alt_data_mut,
        alloc_blocking_alt_data
    );
    arena_accessors!(
        inc_exp_datas,
        IndividualNodeIncrementalExpansionData,
        IncrementalExpansionDataId,
        inc_exp_data,
        inc_exp_data_mut,
        alloc_inc_exp_data
    );
    arena_accessors!(
        cond_reapply_con_descs,
        CondensedReapplyConceptDescriptor,
        CondensedReapplyConceptDescriptorId,
        cond_reapply_con_desc,
        cond_reapply_con_desc_mut,
        alloc_cond_reapply_con_desc
    );
    arena_accessors!(
        reapply_con_descs,
        ReapplyConceptDescriptor,
        ReapplyConceptDescriptorId,
        reapply_con_desc,
        reapply_con_desc_mut,
        alloc_reapply_con_desc
    );

    // --- W3b node-owned binding-set container hash trios ---
    arena_accessors!(
        con_var_bind_path_set_hashes,
        ConceptVariableBindingPathSetHash,
        ConceptVariableBindingPathSetHashId,
        con_var_bind_path_set_hash,
        con_var_bind_path_set_hash_mut,
        alloc_con_var_bind_path_set_hash
    );
    arena_accessors!(
        con_prop_binding_set_hashes,
        ConceptPropagationBindingSetHash,
        ConceptPropagationBindingSetHashId,
        con_prop_binding_set_hash,
        con_prop_binding_set_hash_mut,
        alloc_con_prop_binding_set_hash
    );

    // --- W3c propagation-binding subsystem trios ---
    arena_accessors!(
        prop_bindings,
        PropagationBinding,
        PropagationBindingId,
        prop_binding,
        prop_binding_mut,
        alloc_prop_binding
    );
    arena_accessors!(
        prop_binding_descs,
        PropagationBindingDescriptor,
        PropagationBindingDescriptorId,
        prop_binding_des,
        prop_binding_des_mut,
        alloc_prop_binding_des
    );
    arena_accessors!(
        prop_binding_reapply_con_descs,
        PropagationBindingReapplyConceptDescriptor,
        PropagationBindingReapplyConceptDescriptorId,
        prop_binding_reapply_con_des,
        prop_binding_reapply_con_des_mut,
        alloc_prop_binding_reapply_con_des
    );
    arena_accessors!(
        prop_binding_reapply_con_hashes,
        PropagationBindingReapplyConceptHash,
        PropagationBindingReapplyConceptHashId,
        prop_binding_reapply_con_hash,
        prop_binding_reapply_con_hash_mut,
        alloc_prop_binding_reapply_con_hash
    );
    arena_accessors!(
        prop_binding_sets,
        PropagationBindingSet,
        PropagationBindingSetId,
        prop_binding_set,
        prop_binding_set_mut,
        alloc_prop_binding_set
    );
    arena_accessors!(
        prop_var_bind_trans_exts,
        PropagationVariableBindingTransitionExtension,
        PropagationVariableBindingTransitionExtensionId,
        prop_var_bind_trans_ext,
        prop_var_bind_trans_ext_mut,
        alloc_prop_var_bind_trans_ext
    );
    arena_accessors!(
        prop_rep_trans_exts,
        PropagationRepresentativeTransitionExtension,
        PropagationRepresentativeTransitionExtensionId,
        prop_rep_trans_ext,
        prop_rep_trans_ext_mut,
        alloc_prop_rep_trans_ext
    );

    // --- W3.5r representative variable-binding-path-set subsystem trios ---
    arena_accessors!(
        rep_var_bind_path_set_datas,
        RepresentativeVariableBindingPathSetData,
        RepresentativeVariableBindingPathSetDataId,
        rep_var_bind_path_set_data,
        rep_var_bind_path_set_data_mut,
        alloc_rep_var_bind_path_set_data
    );
    arena_accessors!(
        rep_var_bind_path_set_migrate_datas,
        RepresentativeVariableBindingPathSetMigrateData,
        RepresentativeVariableBindingPathSetMigrateDataId,
        rep_var_bind_path_set_migrate_data,
        rep_var_bind_path_set_migrate_data_mut,
        alloc_rep_var_bind_path_set_migrate_data
    );
    arena_accessors!(
        rep_var_bind_path_joining_key_datas,
        RepresentativeVariableBindingPathJoiningKeyData,
        RepresentativeVariableBindingPathJoiningKeyDataId,
        rep_var_bind_path_joining_key_data,
        rep_var_bind_path_joining_key_data_mut,
        alloc_rep_var_bind_path_joining_key_data
    );
    arena_accessors!(
        rep_var_bind_path_joining_key_hashes,
        RepresentativeVariableBindingPathJoiningKeyHash,
        RepresentativeVariableBindingPathJoiningKeyHashId,
        rep_var_bind_path_joining_key_hash,
        rep_var_bind_path_joining_key_hash_mut,
        alloc_rep_var_bind_path_joining_key_hash
    );
    arena_accessors!(
        rep_var_bind_path_set_hashes,
        RepresentativeVariableBindingPathSetHash,
        RepresentativeVariableBindingPathSetHashId,
        rep_var_bind_path_set_hash,
        rep_var_bind_path_set_hash_mut,
        alloc_rep_var_bind_path_set_hash
    );
    arena_accessors!(
        rep_var_bind_path_hashes,
        RepresentativeVariableBindingPathHash,
        RepresentativeVariableBindingPathHashId,
        rep_var_bind_path_hash,
        rep_var_bind_path_hash_mut,
        alloc_rep_var_bind_path_hash
    );
    arena_accessors!(
        rep_var_bind_path_set_joining_datas,
        RepresentativeVariableBindingPathSetJoiningData,
        RepresentativeVariableBindingPathSetJoiningDataId,
        rep_var_bind_path_set_joining_data,
        rep_var_bind_path_set_joining_data_mut,
        alloc_rep_var_bind_path_set_joining_data
    );
    arena_accessors!(
        rep_var_bind_path_set_joining_hashes,
        RepresentativeVariableBindingPathSetJoiningHash,
        RepresentativeVariableBindingPathSetJoiningHashId,
        rep_var_bind_path_set_joining_hash,
        rep_var_bind_path_set_joining_hash_mut,
        alloc_rep_var_bind_path_set_joining_hash
    );
    arena_accessors!(
        rep_joining_datas,
        RepresentativeJoiningData,
        RepresentativeJoiningDataId,
        rep_joining_data,
        rep_joining_data_mut,
        alloc_rep_joining_data
    );
    arena_accessors!(
        rep_joining_hashes,
        RepresentativeJoiningHash,
        RepresentativeJoiningHashId,
        rep_joining_hash,
        rep_joining_hash_mut,
        alloc_rep_joining_hash
    );
    arena_accessors!(
        rep_prop_descs,
        RepresentativePropagationDescriptor,
        RepresentativePropagationDescriptorId,
        rep_prop_des,
        rep_prop_des_mut,
        alloc_rep_prop_des
    );
    arena_accessors!(
        rep_prop_sets,
        RepresentativePropagationSet,
        RepresentativePropagationSetId,
        rep_prop_set,
        rep_prop_set_mut,
        alloc_rep_prop_set
    );
    arena_accessors!(
        con_rep_prop_set_hashes,
        ConceptRepresentativePropagationSetHash,
        ConceptRepresentativePropagationSetHashId,
        con_rep_prop_set_hash,
        con_rep_prop_set_hash_mut,
        alloc_con_rep_prop_set_hash
    );

    // --- backend-neighbour expansion controlling data trios ---
    arena_accessors!(
        backend_neighbour_expansion_controlling_datas,
        BackendNeighbourExpansionControllingData,
        BackendNeighbourExpansionControllingDataId,
        backend_neighbour_expansion_controlling_data,
        backend_neighbour_expansion_controlling_data_mut,
        alloc_backend_neighbour_expansion_controlling_data
    );
    arena_accessors!(
        backend_sync_datas,
        IndividualNodeBackendCacheSynchronisationData,
        BackendSyncDataId,
        backend_sync_data,
        backend_sync_data_mut,
        alloc_backend_sync_data
    );

    // --- W3.5b blocking-individual-node candidate + signature-blocking concept-expansion trios ---
    arena_accessors!(
        blocking_indi_node_cand_hashes,
        BlockingIndividualNodeCandidateHash,
        BlockingIndividualNodeCandidateHashId,
        blocking_indi_node_cand_hash,
        blocking_indi_node_cand_hash_mut,
        alloc_blocking_indi_node_cand_hash
    );
    arena_accessors!(
        blocking_indi_node_cand_datas,
        BlockingIndividualNodeCandidateData,
        BlockingIndividualNodeCandidateDataId,
        blocking_indi_node_cand_data,
        blocking_indi_node_cand_data_mut,
        alloc_blocking_indi_node_cand_data
    );
    arena_accessors!(
        blocking_indi_node_linked_cand_hashes,
        BlockingIndividualNodeLinkedCandidateHash,
        BlockingIndividualNodeLinkedCandidateHashId,
        blocking_indi_node_linked_cand_hash,
        blocking_indi_node_linked_cand_hash_mut,
        alloc_blocking_indi_node_linked_cand_hash
    );
    arena_accessors!(
        blocking_indi_node_linked_cand_datas,
        BlockingIndividualNodeLinkedCandidateData,
        BlockingIndividualNodeLinkedCandidateDataId,
        blocking_indi_node_linked_cand_data,
        blocking_indi_node_linked_cand_data_mut,
        alloc_blocking_indi_node_linked_cand_data
    );
    arena_accessors!(
        blocking_indi_node_linkers,
        BlockingIndividualNodeLinker,
        BlockingIndividualNodeLinkerId,
        blocking_indi_node_linker,
        blocking_indi_node_linker_mut,
        alloc_blocking_indi_node_linker
    );

    /// Context-threaded port helper for
    /// `CBlockingIndividualNodeCandidateData::insertBlockingCandidateIndividualNode`.
    pub fn blocking_indi_node_cand_data_insert_blocking_candidate_individual_node(
        &mut self,
        data: BlockingIndividualNodeCandidateDataId,
        candidate_indi: NodeId,
    ) {
        let candidate_individual_id = self.node(candidate_indi).individual_node_id();
        self.blocking_indi_node_cand_data_mut(data)
            .candidate_indi_map
            .insert(-candidate_individual_id, candidate_indi);
    }

    /// Context-threaded port helper for
    /// `CBlockingIndividualNodeLinkedCandidateData::addBlockingCandidateIndividualNode`.
    pub fn blocking_indi_node_linked_cand_data_add_blocking_candidate_individual_node(
        &mut self,
        data: BlockingIndividualNodeLinkedCandidateDataId,
        candidate_indi: NodeId,
    ) {
        let mut linker = BlockingIndividualNodeLinker::new();
        linker.init_blocking_individual_node_linker(candidate_indi);
        let linker = self.alloc_blocking_indi_node_linker(linker);
        let old_head = self
            .blocking_indi_node_linked_cand_data(data)
            .get_blocking_candidates_individual_node_linker();
        self.blocking_indi_node_linker_mut(linker).append(old_head);
        let data_ref = self.blocking_indi_node_linked_cand_data_mut(data);
        data_ref.cand_linker = linker;
        data_ref.candidate_count += 1;
    }
    arena_accessors!(
        sig_block_con_exp_datas,
        SignatureBlockingIndividualNodeConceptExpansionData,
        SignatureBlockingIndividualNodeConceptExpansionDataId,
        sig_block_con_exp_data,
        sig_block_con_exp_data_mut,
        alloc_sig_block_con_exp_data
    );
    arena_accessors!(
        reusing_con_exp_datas,
        ReusingIndividualNodeConceptExpansionData,
        ReusingIndividualNodeConceptExpansionDataId,
        reusing_con_exp_data,
        reusing_con_exp_data_mut,
        alloc_reusing_con_exp_data
    );
    arena_accessors!(
        signature_blocking_review_sets,
        SignatureBlockingReviewSet,
        SignatureBlockingReviewSetId,
        signature_blocking_review_set,
        signature_blocking_review_set_mut,
        alloc_signature_blocking_review_set
    );
    arena_accessors!(
        reusing_review_datas,
        ReusingReviewData,
        ReusingReviewDataId,
        reusing_review_data,
        reusing_review_data_mut,
        alloc_reusing_review_data
    );
    arena_accessors!(
        node_switch_histories,
        NodeSwitchHistory,
        NodeSwitchHistoryId,
        node_switch_history,
        node_switch_history_mut,
        alloc_node_switch_history
    );
    arena_accessors!(
        branching_trees,
        BranchingTree,
        BranchingTreeId,
        branching_tree,
        branching_tree_mut,
        alloc_branching_tree
    );

    /// Context-threaded port of
    /// `CBranchingTree::getBranchTreeNode(CSatisfiableCalculationTask*, bool)`.
    pub fn branching_tree_branch_tree_node(
        &mut self,
        tree_id: BranchingTreeId,
        sat_calc_task: Cint64,
        force_branch_creation: bool,
    ) -> BranchNodeId {
        let mut curr_node = self.branching_tree(tree_id).curr_node;
        if curr_node.is_some() {
            if self
                .branch_node(curr_node)
                .get_satisfiable_calculation_task()
                != sat_calc_task
            {
                let branch_node = self.alloc_branch_node(BranchTreeNode::new());
                BranchTreeNode::init_branching_copy_node(
                    &mut self.branch_nodes,
                    branch_node,
                    curr_node,
                    sat_calc_task,
                );
                curr_node = branch_node;
                let branch_node_is_root = self.branch_node(branch_node).is_root_node();
                let tree = self.branching_tree_mut(tree_id);
                tree.curr_node = branch_node;
                tree.prev_curr_node = branch_node;
                if branch_node_is_root {
                    tree.root_node = branch_node;
                }
            }
            if force_branch_creation {
                let branch_node = self.alloc_branch_node(BranchTreeNode::new());
                BranchTreeNode::init_branching_child_node(
                    &mut self.branch_nodes,
                    branch_node,
                    curr_node,
                    sat_calc_task,
                );
                let tree = self.branching_tree_mut(tree_id);
                tree.curr_node = branch_node;
                tree.prev_curr_node = branch_node;
                curr_node = branch_node;
            }
        } else {
            let prev_curr_node = self.branching_tree(tree_id).prev_curr_node;
            let branch_node = if prev_curr_node.is_some() {
                let branch_node = self.alloc_branch_node(BranchTreeNode::new());
                BranchTreeNode::init_branching_child_node(
                    &mut self.branch_nodes,
                    branch_node,
                    prev_curr_node,
                    sat_calc_task,
                );
                branch_node
            } else {
                let branch_node = self.alloc_branch_node(BranchTreeNode::new());
                self.branch_node_mut(branch_node)
                    .init_branching_root_node(branch_node, sat_calc_task);
                self.branching_tree_mut(tree_id).root_node = branch_node;
                branch_node
            };
            let tree = self.branching_tree_mut(tree_id);
            tree.curr_node = branch_node;
            tree.prev_curr_node = branch_node;
            curr_node = branch_node;
        }
        curr_node
    }

    /// Context-threaded port of `CBranchingTree::getBaseDependencyNode`.

    // =======================================================================
    // Branch-epoch COW (in-process stand-in for Konclude's per-task memory
    // pools + copy-on-write databox referencing). One epoch per ACTIVE OR
    // alternative: `pop_branch_epoch` rolls back every allocation AND every
    // in-place mutation made under the alternative — the complete-graph
    // restore the single-node label snapshot could not provide. The
    // dependency track-point and branch-node arenas are WATERMARK-ONLY: their
    // in-place mutations (clash markings, branching tags) are branch-SHARED
    // state in Konclude and must survive the alternative's death (the DDB
    // learning / all-siblings-clashed propagation).
    // =======================================================================

    /// Open a branch epoch across every arena.
    pub fn push_branch_epoch(&mut self) {
        self.additional_data_assertion_linkers.push_epoch();
        self.additional_role_assertion_linkers.push_epoch();
        self.analized_con_exp_datas.push_epoch();
        self.analized_con_exp_linkers.push_epoch();
        self.backend_neighbour_expansion_controlling_datas
            .push_epoch();
        self.backend_sync_datas.push_epoch();
        self.backward_prop_links.push_epoch();
        self.backward_prop_reapply_descs.push_epoch();
        self.backward_sat_prop_links.push_epoch();
        self.backward_sat_prop_reapply_descs.push_epoch();
        self.blocking_alt_datas.push_epoch();
        self.blocking_follow_sets.push_epoch();
        self.blocking_indi_node_cand_datas.push_epoch();
        self.blocking_indi_node_cand_hashes.push_epoch();
        self.blocking_indi_node_linked_cand_datas.push_epoch();
        self.blocking_indi_node_linked_cand_hashes.push_epoch();
        self.blocking_indi_node_linkers.push_epoch();
        self.blocking_test_datas.push_epoch();
        self.branching_merging_candidate_linkers.push_epoch();
        self.branching_trees.push_epoch();
        self.branch_instrs.push_epoch();
        // clash_descs is epoch-EXEMPT: the DDB marks (`set_clashes`) store
        // ClashDescId lists on track points that SURVIVE alternative pops
        // (watermark-only arenas) — truncating the descriptors would leave
        // dangling ids in surviving branch memory (Konclude allocates these
        // from the branch-shared pool for exactly this reason). Append-only;
        // persists until the probe environment is dropped.
        self.concept_nominal_schema_grounding_datas.push_epoch();
        self.concept_nominal_schema_grounding_hashes.push_epoch();
        self.concept_process_linkers.push_epoch();
        self.concept_proc_queues.push_epoch();
        // con_descs: epoch-exempt — persisted DDB marks reference concept
        // descriptors transitively (tracked-copy hasher/tag reads); label
        // CONTENT is governed by the journaled label-set map, and ported
        // label descriptors do not chain `.next`, so persistence cannot leak
        // popped concepts back into a restored label.
        self.cond_reapply_con_descs.push_epoch();
        self.conn_succ_corr_hashes.push_epoch();
        self.conn_succ_sets.push_epoch();
        self.con_proc_descs.push_epoch();
        self.con_prop_binding_set_hashes.push_epoch();
        self.con_rep_prop_set_hashes.push_epoch();
        self.con_sat_descs.push_epoch();
        self.con_sat_proc_linkers.push_epoch();
        self.con_var_bind_path_set_hashes.push_epoch();
        self.core_con_descs.push_epoch();
        self.critical_pred_role_card_datas.push_epoch();
        self.critical_pred_role_card_hashes.push_epoch();
        self.critical_sat_concept_queues.push_epoch();
        self.critical_sat_concept_type_queues.push_epoch();
        self.datatypes_value_space_datas.push_epoch();
        self.data_value_role_assertion_linkers.push_epoch();
        // dep_links: epoch-exempt — dependency spine is branch-SHARED memory
        // dep_nodes: epoch-exempt — dependency spine is branch-SHARED memory
        self.disjoint_edges.push_epoch();
        self.disjoint_succ_role_hashes.push_epoch();
        self.distinct_edges.push_epoch();
        self.distinct_hashes.push_epoch();
        self.edges.push_epoch();
        self.extended_con_ref_linking_datas.push_epoch();
        self.imp_reapply_con_sat_descs.push_epoch();
        self.inc_exp_datas.push_epoch();
        self.indi_concept_batch_proc_queues.push_epoch();
        self.indi_custom_priority_proc_queues.push_epoch();
        self.indi_depth_proc_queues.push_epoch();
        self.indi_proc_node_descs.push_epoch();
        self.indi_proc_queues.push_epoch();
        self.indi_reactivation_proc_queues.push_epoch();
        self.indi_rotation_proc_queues.push_epoch();
        self.indi_sat_block_datas.push_epoch();
        self.indi_sat_node_ext_datas.push_epoch();
        self.indi_sat_process_node_linkers.push_epoch();
        self.indi_sat_succ_link_data_linkers.push_epoch();
        self.indi_unsorted_proc_queues.push_epoch();
        self.individual_merging_hashes.push_epoch();
        self.individual_process_node_linkers.push_epoch();
        self.label_sets.push_epoch();
        self.linked_data_value_assertion_datas.push_epoch();
        self.linked_role_sat_succ_datas.push_epoch();
        self.linked_role_sat_succ_hashes.push_epoch();
        self.marker_indi_node_datas.push_epoch();
        self.marker_indi_node_hashes.push_epoch();
        self.nodes.push_epoch();
        self.node_switch_histories.push_epoch();
        self.nominal_caching_loss_reactivation_datas.push_epoch();
        self.nominal_caching_loss_reactivation_hashes.push_epoch();
        self.nominal_conn_sets.push_epoch();
        self.process_asserted_data_literal_linkers.push_epoch();
        self.prop_binding_descs.push_epoch();
        self.prop_binding_reapply_con_descs.push_epoch();
        self.prop_binding_reapply_con_hashes.push_epoch();
        self.prop_bindings.push_epoch();
        self.prop_binding_sets.push_epoch();
        self.prop_rep_trans_exts.push_epoch();
        self.prop_var_bind_trans_exts.push_epoch();
        self.reapply_con_descs.push_epoch();
        self.reapply_con_sat_label_sets.push_epoch();
        self.referred_individual_tracking_vectors.push_epoch();
        self.rep_joining_datas.push_epoch();
        self.rep_joining_hashes.push_epoch();
        self.rep_prop_descs.push_epoch();
        self.rep_prop_sets.push_epoch();
        self.rep_var_bind_path_hashes.push_epoch();
        self.rep_var_bind_path_joining_key_datas.push_epoch();
        self.rep_var_bind_path_joining_key_hashes.push_epoch();
        self.rep_var_bind_path_set_datas.push_epoch();
        self.rep_var_bind_path_set_hashes.push_epoch();
        self.rep_var_bind_path_set_joining_datas.push_epoch();
        self.rep_var_bind_path_set_joining_hashes.push_epoch();
        self.rep_var_bind_path_set_migrate_datas.push_epoch();
        self.restriction_specs.push_epoch();
        self.reusing_con_exp_datas.push_epoch();
        self.reusing_review_datas.push_epoch();
        self.role_backward_prop_hashes.push_epoch();
        self.role_backward_sat_prop_hashes.push_epoch();
        self.role_sat_proc_linkers.push_epoch();
        self.role_succ_hashes.push_epoch();
        self.sat_atmost_successor_merging_datas.push_epoch();
        self.sat_atmost_successor_merging_hashes.push_epoch();
        self.sat_concept_extension_maps.push_epoch();
        self.sat_critical_ind_node_con_test_sets.push_epoch();
        self.sat_critical_ind_node_proc_queues.push_epoch();
        self.sat_disjunct_common_concept_extraction_datas
            .push_epoch();
        self.sat_disjunct_extraction_linkers.push_epoch();
        self.sat_indi_node_all_concept_ext_datas.push_epoch();
        self.sat_indi_node_datatype_datas.push_epoch();
        self.sat_indi_node_ext_resolve_datas.push_epoch();
        self.sat_indi_node_ext_resolve_hashes.push_epoch();
        self.sat_indi_node_functional_concept_ext_datas.push_epoch();
        self.sat_indi_node_succ_ext_datas.push_epoch();
        self.sat_influenced_nominal_sets.push_epoch();
        self.sat_linked_succ_indi_all_concept_ext_datas.push_epoch();
        self.sat_modified_process_update_linkers.push_epoch();
        self.sat_nodes.push_epoch();
        self.sat_nominal_dependent_node_datas.push_epoch();
        self.sat_nominal_dependent_node_hashes.push_epoch();
        self.sat_nominal_handling_datas.push_epoch();
        self.sat_succ_datas.push_epoch();
        self.sat_succ_creation_role_cells.push_epoch();
        self.sat_successor_all_concept_ext_datas.push_epoch();
        self.sat_successor_concept_extension_maps.push_epoch();
        self.sat_successor_functional_concept_ext_datas.push_epoch();
        self.sat_succ_ext_datas.push_epoch();
        self.sat_succ_ext_ind_node_proc_queues.push_epoch();
        self.sat_succ_role_assertion_linkers.push_epoch();
        self.sig_block_cand_hashes.push_epoch();
        self.sig_block_con_exp_datas.push_epoch();
        self.signature_blocking_review_sets.push_epoch();
        self.successor_individual_atmost_reactivation_datas
            .push_epoch();
        self.succ_role_hashes.push_epoch();
        self.unsat_cache_ret_datas.push_epoch();
        self.var_binding_descs.push_epoch();
        self.var_binding_path_descs.push_epoch();
        self.var_binding_path_join_datas.push_epoch();
        self.var_binding_path_join_hashes.push_epoch();
        self.var_binding_path_merging_hashes.push_epoch();
        self.var_binding_paths.push_epoch();
        self.var_binding_path_sets.push_epoch();
        self.var_bindings.push_epoch();
        self.var_binding_trigger_hashes.push_epoch();
        self.var_binding_trigger_linkers.push_epoch();
        // track_points / branch_nodes: epoch-exempt — in Konclude the whole
        // dependency spine (nodes, links, track points, branch tree) lives in
        // branch-SHARED memory that outlives every alternative of the task
        // subtree: the DDB marks stored on surviving track points reference
        // dependency chains transitively, so truncating ANY spine arena per
        // alternative leaves dangling ids in persisted clash sets (measured:
        // ore_ont_541 Plan⊑Particular probe panicked reading a truncated
        // continue track point). Append-only per probe environment.
        self.assign_new_dependency_individuals_to_epochs();
        self.branch_epoch_release_frames.push(EpochReleaseFrame {
            node_len: self.nodes.len(),
            cursor: self.dep_nodes.len(),
            pending: Vec::new(),
        });
        self.branch_epoch_depth += 1;
    }

    /// KM_BRIDGE_SEARCH_LOG diagnostics: verify node→satellite id coherence —
    /// a node surviving a pop must not point at a TRUNCATED satellite slot
    /// (the dangling-id corruption fingerprint: empty/aliased labels →
    /// duplicate ∃-successors → phantom at-most violations).
    pub fn ht_check_dangling_satellites(&self, wher: &str) {
        // Every `pop_branch_epoch` calls this, so the disabled-case cost must
        // be a load, not a `getenv` (see `completion::bridge_search_log_enabled`).
        if !crate::konclude_ht::completion::bridge_search_log_enabled() {
            return;
        }
        let n_ls = self.label_sets.len();
        let n_q = self.concept_proc_queues.len();
        let n_srh = self.succ_role_hashes.len();
        for ix in 0..self.nodes.len() {
            let n = self.nodes.get(super::NodeId::new(ix as Cint64));
            let ls = n.use_reapply_con_label_set;
            if ls.is_some() && ls.index() >= n_ls {
                eprintln!(
                    "SL DANGLING at {wher} node={ix} label_set={} >= len {n_ls}",
                    ls.index()
                );
            }
            let q = n.use_concept_processing_queue;
            if q.is_some() && q.index() >= n_q {
                eprintln!(
                    "SL DANGLING at {wher} node={ix} proc_queue={} >= len {n_q}",
                    q.index()
                );
            }
            let h = n.use_succ_role_hash;
            if h.is_some() && h.index() >= n_srh {
                eprintln!(
                    "SL DANGLING at {wher} node={ix} succ_hash={} >= len {n_srh}",
                    h.index()
                );
            }
        }
    }

    /// Close the innermost branch epoch: journal-rollback + truncate.
    pub fn pop_branch_epoch(&mut self) {
        self.additional_data_assertion_linkers.pop_epoch();
        self.additional_role_assertion_linkers.pop_epoch();
        self.analized_con_exp_datas.pop_epoch();
        self.analized_con_exp_linkers.pop_epoch();
        self.backend_neighbour_expansion_controlling_datas
            .pop_epoch();
        self.backend_sync_datas.pop_epoch();
        self.backward_prop_links.pop_epoch();
        self.backward_prop_reapply_descs.pop_epoch();
        self.backward_sat_prop_links.pop_epoch();
        self.backward_sat_prop_reapply_descs.pop_epoch();
        self.blocking_alt_datas.pop_epoch();
        self.blocking_follow_sets.pop_epoch();
        self.blocking_indi_node_cand_datas.pop_epoch();
        self.blocking_indi_node_cand_hashes.pop_epoch();
        self.blocking_indi_node_linked_cand_datas.pop_epoch();
        self.blocking_indi_node_linked_cand_hashes.pop_epoch();
        self.blocking_indi_node_linkers.pop_epoch();
        self.blocking_test_datas.pop_epoch();
        self.branching_merging_candidate_linkers.pop_epoch();
        self.branching_trees.pop_epoch();
        self.branch_instrs.pop_epoch();
        // clash_descs: epoch-exempt (see push_branch_epoch).
        self.concept_nominal_schema_grounding_datas.pop_epoch();
        self.concept_nominal_schema_grounding_hashes.pop_epoch();
        self.concept_process_linkers.pop_epoch();
        self.concept_proc_queues.pop_epoch();
        // con_descs: epoch-exempt (see push_branch_epoch).
        self.cond_reapply_con_descs.pop_epoch();
        self.conn_succ_corr_hashes.pop_epoch();
        self.conn_succ_sets.pop_epoch();
        self.con_proc_descs.pop_epoch();
        self.con_prop_binding_set_hashes.pop_epoch();
        self.con_rep_prop_set_hashes.pop_epoch();
        self.con_sat_descs.pop_epoch();
        self.con_sat_proc_linkers.pop_epoch();
        self.con_var_bind_path_set_hashes.pop_epoch();
        self.core_con_descs.pop_epoch();
        self.critical_pred_role_card_datas.pop_epoch();
        self.critical_pred_role_card_hashes.pop_epoch();
        self.critical_sat_concept_queues.pop_epoch();
        self.critical_sat_concept_type_queues.pop_epoch();
        self.datatypes_value_space_datas.pop_epoch();
        self.data_value_role_assertion_linkers.pop_epoch();
        // dep_links: epoch-exempt (see push)
        // dep_nodes: epoch-exempt (see push)
        self.disjoint_edges.pop_epoch();
        self.disjoint_succ_role_hashes.pop_epoch();
        self.distinct_edges.pop_epoch();
        self.distinct_hashes.pop_epoch();
        self.edges.pop_epoch();
        self.extended_con_ref_linking_datas.pop_epoch();
        self.imp_reapply_con_sat_descs.pop_epoch();
        self.inc_exp_datas.pop_epoch();
        self.indi_concept_batch_proc_queues.pop_epoch();
        self.indi_custom_priority_proc_queues.pop_epoch();
        self.indi_depth_proc_queues.pop_epoch();
        self.indi_proc_node_descs.pop_epoch();
        self.indi_proc_queues.pop_epoch();
        self.indi_reactivation_proc_queues.pop_epoch();
        self.indi_rotation_proc_queues.pop_epoch();
        self.indi_sat_block_datas.pop_epoch();
        self.indi_sat_node_ext_datas.pop_epoch();
        self.indi_sat_process_node_linkers.pop_epoch();
        self.indi_sat_succ_link_data_linkers.pop_epoch();
        self.indi_unsorted_proc_queues.pop_epoch();
        self.individual_merging_hashes.pop_epoch();
        self.individual_process_node_linkers.pop_epoch();
        self.label_sets.pop_epoch();
        self.linked_data_value_assertion_datas.pop_epoch();
        self.linked_role_sat_succ_datas.pop_epoch();
        self.linked_role_sat_succ_hashes.pop_epoch();
        self.marker_indi_node_datas.pop_epoch();
        self.marker_indi_node_hashes.pop_epoch();
        self.nodes.pop_epoch();
        self.release_dependency_individuals_of_popped_nodes();
        self.node_switch_histories.pop_epoch();
        self.nominal_caching_loss_reactivation_datas.pop_epoch();
        self.nominal_caching_loss_reactivation_hashes.pop_epoch();
        self.nominal_conn_sets.pop_epoch();
        self.process_asserted_data_literal_linkers.pop_epoch();
        self.prop_binding_descs.pop_epoch();
        self.prop_binding_reapply_con_descs.pop_epoch();
        self.prop_binding_reapply_con_hashes.pop_epoch();
        self.prop_bindings.pop_epoch();
        self.prop_binding_sets.pop_epoch();
        self.prop_rep_trans_exts.pop_epoch();
        self.prop_var_bind_trans_exts.pop_epoch();
        self.reapply_con_descs.pop_epoch();
        self.reapply_con_sat_label_sets.pop_epoch();
        self.referred_individual_tracking_vectors.pop_epoch();
        self.rep_joining_datas.pop_epoch();
        self.rep_joining_hashes.pop_epoch();
        self.rep_prop_descs.pop_epoch();
        self.rep_prop_sets.pop_epoch();
        self.rep_var_bind_path_hashes.pop_epoch();
        self.rep_var_bind_path_joining_key_datas.pop_epoch();
        self.rep_var_bind_path_joining_key_hashes.pop_epoch();
        self.rep_var_bind_path_set_datas.pop_epoch();
        self.rep_var_bind_path_set_hashes.pop_epoch();
        self.rep_var_bind_path_set_joining_datas.pop_epoch();
        self.rep_var_bind_path_set_joining_hashes.pop_epoch();
        self.rep_var_bind_path_set_migrate_datas.pop_epoch();
        self.restriction_specs.pop_epoch();
        self.reusing_con_exp_datas.pop_epoch();
        self.reusing_review_datas.pop_epoch();
        self.role_backward_prop_hashes.pop_epoch();
        self.role_backward_sat_prop_hashes.pop_epoch();
        self.role_sat_proc_linkers.pop_epoch();
        self.role_succ_hashes.pop_epoch();
        self.sat_atmost_successor_merging_datas.pop_epoch();
        self.sat_atmost_successor_merging_hashes.pop_epoch();
        self.sat_concept_extension_maps.pop_epoch();
        self.sat_critical_ind_node_con_test_sets.pop_epoch();
        self.sat_critical_ind_node_proc_queues.pop_epoch();
        self.sat_disjunct_common_concept_extraction_datas
            .pop_epoch();
        self.sat_disjunct_extraction_linkers.pop_epoch();
        self.sat_indi_node_all_concept_ext_datas.pop_epoch();
        self.sat_indi_node_datatype_datas.pop_epoch();
        self.sat_indi_node_ext_resolve_datas.pop_epoch();
        self.sat_indi_node_ext_resolve_hashes.pop_epoch();
        self.sat_indi_node_functional_concept_ext_datas.pop_epoch();
        self.sat_indi_node_succ_ext_datas.pop_epoch();
        self.sat_influenced_nominal_sets.pop_epoch();
        self.sat_linked_succ_indi_all_concept_ext_datas.pop_epoch();
        self.sat_modified_process_update_linkers.pop_epoch();
        self.sat_nodes.pop_epoch();
        self.sat_nominal_dependent_node_datas.pop_epoch();
        self.sat_nominal_dependent_node_hashes.pop_epoch();
        self.sat_nominal_handling_datas.pop_epoch();
        self.sat_succ_datas.pop_epoch();
        self.sat_succ_creation_role_cells.pop_epoch();
        self.sat_successor_all_concept_ext_datas.pop_epoch();
        self.sat_successor_concept_extension_maps.pop_epoch();
        self.sat_successor_functional_concept_ext_datas.pop_epoch();
        self.sat_succ_ext_datas.pop_epoch();
        self.sat_succ_ext_ind_node_proc_queues.pop_epoch();
        self.sat_succ_role_assertion_linkers.pop_epoch();
        self.sig_block_cand_hashes.pop_epoch();
        self.sig_block_con_exp_datas.pop_epoch();
        self.signature_blocking_review_sets.pop_epoch();
        self.successor_individual_atmost_reactivation_datas
            .pop_epoch();
        self.succ_role_hashes.pop_epoch();
        self.unsat_cache_ret_datas.pop_epoch();
        self.var_binding_descs.pop_epoch();
        self.var_binding_path_descs.pop_epoch();
        self.var_binding_path_join_datas.pop_epoch();
        self.var_binding_path_join_hashes.pop_epoch();
        self.var_binding_path_merging_hashes.pop_epoch();
        self.var_binding_paths.pop_epoch();
        self.var_binding_path_sets.pop_epoch();
        self.var_bindings.pop_epoch();
        self.var_binding_trigger_hashes.pop_epoch();
        self.var_binding_trigger_linkers.pop_epoch();
        // dependency spine arenas: epoch-exempt (see push_branch_epoch).
        self.branch_epoch_depth -= 1;
    }

    /// Merge all open branch epochs above `target_depth` into `target_depth`
    /// without rolling back their state.
    pub fn coalesce_branch_epochs_to(&mut self, target_depth: usize) {
        if self.branch_epoch_depth <= target_depth {
            return;
        }
        self.assign_new_dependency_individuals_to_epochs();
        while self.branch_epoch_release_frames.len() > target_depth {
            let popped = self.branch_epoch_release_frames.pop().unwrap();
            if let Some(target_frame) = self.branch_epoch_release_frames.last_mut() {
                target_frame.pending.extend(popped.pending);
                target_frame.cursor = popped.cursor;
            }
        }
        self.additional_data_assertion_linkers.coalesce_epochs_to(target_depth);
        self.additional_role_assertion_linkers.coalesce_epochs_to(target_depth);
        self.analized_con_exp_datas.coalesce_epochs_to(target_depth);
        self.analized_con_exp_linkers.coalesce_epochs_to(target_depth);
        self.backend_neighbour_expansion_controlling_datas
            .coalesce_epochs_to(target_depth);
        self.backend_sync_datas.coalesce_epochs_to(target_depth);
        self.backward_prop_links.coalesce_epochs_to(target_depth);
        self.backward_prop_reapply_descs.coalesce_epochs_to(target_depth);
        self.backward_sat_prop_links.coalesce_epochs_to(target_depth);
        self.backward_sat_prop_reapply_descs.coalesce_epochs_to(target_depth);
        self.blocking_alt_datas.coalesce_epochs_to(target_depth);
        self.blocking_follow_sets.coalesce_epochs_to(target_depth);
        self.blocking_indi_node_cand_datas.coalesce_epochs_to(target_depth);
        self.blocking_indi_node_cand_hashes.coalesce_epochs_to(target_depth);
        self.blocking_indi_node_linked_cand_datas.coalesce_epochs_to(target_depth);
        self.blocking_indi_node_linked_cand_hashes.coalesce_epochs_to(target_depth);
        self.blocking_indi_node_linkers.coalesce_epochs_to(target_depth);
        self.blocking_test_datas.coalesce_epochs_to(target_depth);
        self.branching_merging_candidate_linkers.coalesce_epochs_to(target_depth);
        self.branching_trees.coalesce_epochs_to(target_depth);
        self.branch_instrs.coalesce_epochs_to(target_depth);
        self.concept_nominal_schema_grounding_datas.coalesce_epochs_to(target_depth);
        self.concept_nominal_schema_grounding_hashes.coalesce_epochs_to(target_depth);
        self.concept_process_linkers.coalesce_epochs_to(target_depth);
        self.concept_proc_queues.coalesce_epochs_to(target_depth);
        self.cond_reapply_con_descs.coalesce_epochs_to(target_depth);
        self.conn_succ_corr_hashes.coalesce_epochs_to(target_depth);
        self.conn_succ_sets.coalesce_epochs_to(target_depth);
        self.con_proc_descs.coalesce_epochs_to(target_depth);
        self.con_prop_binding_set_hashes.coalesce_epochs_to(target_depth);
        self.con_rep_prop_set_hashes.coalesce_epochs_to(target_depth);
        self.con_sat_descs.coalesce_epochs_to(target_depth);
        self.con_sat_proc_linkers.coalesce_epochs_to(target_depth);
        self.con_var_bind_path_set_hashes.coalesce_epochs_to(target_depth);
        self.core_con_descs.coalesce_epochs_to(target_depth);
        self.critical_pred_role_card_datas.coalesce_epochs_to(target_depth);
        self.critical_pred_role_card_hashes.coalesce_epochs_to(target_depth);
        self.critical_sat_concept_queues.coalesce_epochs_to(target_depth);
        self.critical_sat_concept_type_queues.coalesce_epochs_to(target_depth);
        self.datatypes_value_space_datas.coalesce_epochs_to(target_depth);
        self.data_value_role_assertion_linkers.coalesce_epochs_to(target_depth);
        self.disjoint_edges.coalesce_epochs_to(target_depth);
        self.disjoint_succ_role_hashes.coalesce_epochs_to(target_depth);
        self.distinct_edges.coalesce_epochs_to(target_depth);
        self.distinct_hashes.coalesce_epochs_to(target_depth);
        self.edges.coalesce_epochs_to(target_depth);
        self.extended_con_ref_linking_datas.coalesce_epochs_to(target_depth);
        self.imp_reapply_con_sat_descs.coalesce_epochs_to(target_depth);
        self.inc_exp_datas.coalesce_epochs_to(target_depth);
        self.indi_concept_batch_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_custom_priority_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_depth_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_proc_node_descs.coalesce_epochs_to(target_depth);
        self.indi_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_reactivation_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_rotation_proc_queues.coalesce_epochs_to(target_depth);
        self.indi_sat_block_datas.coalesce_epochs_to(target_depth);
        self.indi_sat_node_ext_datas.coalesce_epochs_to(target_depth);
        self.indi_sat_process_node_linkers.coalesce_epochs_to(target_depth);
        self.indi_sat_succ_link_data_linkers.coalesce_epochs_to(target_depth);
        self.indi_unsorted_proc_queues.coalesce_epochs_to(target_depth);
        self.individual_merging_hashes.coalesce_epochs_to(target_depth);
        self.individual_process_node_linkers.coalesce_epochs_to(target_depth);
        self.label_sets.coalesce_epochs_to(target_depth);
        self.linked_data_value_assertion_datas.coalesce_epochs_to(target_depth);
        self.linked_role_sat_succ_datas.coalesce_epochs_to(target_depth);
        self.linked_role_sat_succ_hashes.coalesce_epochs_to(target_depth);
        self.marker_indi_node_datas.coalesce_epochs_to(target_depth);
        self.marker_indi_node_hashes.coalesce_epochs_to(target_depth);
        self.nodes.coalesce_epochs_to(target_depth);
        self.node_switch_histories.coalesce_epochs_to(target_depth);
        self.nominal_caching_loss_reactivation_datas.coalesce_epochs_to(target_depth);
        self.nominal_caching_loss_reactivation_hashes.coalesce_epochs_to(target_depth);
        self.nominal_conn_sets.coalesce_epochs_to(target_depth);
        self.process_asserted_data_literal_linkers.coalesce_epochs_to(target_depth);
        self.prop_binding_descs.coalesce_epochs_to(target_depth);
        self.prop_binding_reapply_con_descs.coalesce_epochs_to(target_depth);
        self.prop_binding_reapply_con_hashes.coalesce_epochs_to(target_depth);
        self.prop_bindings.coalesce_epochs_to(target_depth);
        self.prop_binding_sets.coalesce_epochs_to(target_depth);
        self.prop_rep_trans_exts.coalesce_epochs_to(target_depth);
        self.prop_var_bind_trans_exts.coalesce_epochs_to(target_depth);
        self.reapply_con_descs.coalesce_epochs_to(target_depth);
        self.reapply_con_sat_label_sets.coalesce_epochs_to(target_depth);
        self.referred_individual_tracking_vectors.coalesce_epochs_to(target_depth);
        self.rep_joining_datas.coalesce_epochs_to(target_depth);
        self.rep_joining_hashes.coalesce_epochs_to(target_depth);
        self.rep_prop_descs.coalesce_epochs_to(target_depth);
        self.rep_prop_sets.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_hashes.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_joining_key_datas.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_joining_key_hashes.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_set_datas.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_set_hashes.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_set_joining_datas.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_set_joining_hashes.coalesce_epochs_to(target_depth);
        self.rep_var_bind_path_set_migrate_datas.coalesce_epochs_to(target_depth);
        self.restriction_specs.coalesce_epochs_to(target_depth);
        self.reusing_con_exp_datas.coalesce_epochs_to(target_depth);
        self.reusing_review_datas.coalesce_epochs_to(target_depth);
        self.role_backward_prop_hashes.coalesce_epochs_to(target_depth);
        self.role_backward_sat_prop_hashes.coalesce_epochs_to(target_depth);
        self.role_sat_proc_linkers.coalesce_epochs_to(target_depth);
        self.role_succ_hashes.coalesce_epochs_to(target_depth);
        self.sat_atmost_successor_merging_datas.coalesce_epochs_to(target_depth);
        self.sat_atmost_successor_merging_hashes.coalesce_epochs_to(target_depth);
        self.sat_concept_extension_maps.coalesce_epochs_to(target_depth);
        self.sat_critical_ind_node_con_test_sets.coalesce_epochs_to(target_depth);
        self.sat_critical_ind_node_proc_queues.coalesce_epochs_to(target_depth);
        self.sat_disjunct_common_concept_extraction_datas
            .coalesce_epochs_to(target_depth);
        self.sat_disjunct_extraction_linkers.coalesce_epochs_to(target_depth);
        self.sat_indi_node_all_concept_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_indi_node_datatype_datas.coalesce_epochs_to(target_depth);
        self.sat_indi_node_ext_resolve_datas.coalesce_epochs_to(target_depth);
        self.sat_indi_node_ext_resolve_hashes.coalesce_epochs_to(target_depth);
        self.sat_indi_node_functional_concept_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_indi_node_succ_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_influenced_nominal_sets.coalesce_epochs_to(target_depth);
        self.sat_linked_succ_indi_all_concept_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_modified_process_update_linkers.coalesce_epochs_to(target_depth);
        self.sat_nodes.coalesce_epochs_to(target_depth);
        self.sat_nominal_dependent_node_datas.coalesce_epochs_to(target_depth);
        self.sat_nominal_dependent_node_hashes.coalesce_epochs_to(target_depth);
        self.sat_nominal_handling_datas.coalesce_epochs_to(target_depth);
        self.sat_succ_datas.coalesce_epochs_to(target_depth);
        self.sat_succ_creation_role_cells.coalesce_epochs_to(target_depth);
        self.sat_successor_all_concept_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_successor_concept_extension_maps.coalesce_epochs_to(target_depth);
        self.sat_successor_functional_concept_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_succ_ext_datas.coalesce_epochs_to(target_depth);
        self.sat_succ_ext_ind_node_proc_queues.coalesce_epochs_to(target_depth);
        self.sat_succ_role_assertion_linkers.coalesce_epochs_to(target_depth);
        self.sig_block_cand_hashes.coalesce_epochs_to(target_depth);
        self.sig_block_con_exp_datas.coalesce_epochs_to(target_depth);
        self.signature_blocking_review_sets.coalesce_epochs_to(target_depth);
        self.successor_individual_atmost_reactivation_datas
            .coalesce_epochs_to(target_depth);
        self.succ_role_hashes.coalesce_epochs_to(target_depth);
        self.unsat_cache_ret_datas.coalesce_epochs_to(target_depth);
        self.var_binding_descs.coalesce_epochs_to(target_depth);
        self.var_binding_path_descs.coalesce_epochs_to(target_depth);
        self.var_binding_path_join_datas.coalesce_epochs_to(target_depth);
        self.var_binding_path_join_hashes.coalesce_epochs_to(target_depth);
        self.var_binding_path_merging_hashes.coalesce_epochs_to(target_depth);
        self.var_binding_paths.coalesce_epochs_to(target_depth);
        self.var_binding_path_sets.coalesce_epochs_to(target_depth);
        self.var_bindings.coalesce_epochs_to(target_depth);
        self.var_binding_trigger_hashes.coalesce_epochs_to(target_depth);
        self.var_binding_trigger_linkers.coalesce_epochs_to(target_depth);
        self.branch_epoch_depth = target_depth;
    }

    /// The dependency spine is epoch-exempt, the node arena is not: a
    /// dependency node created inside a popped epoch can name a node that
    /// the pop just truncated (a deterministic consequence derived inside a
    /// refuted alternative, kept in that alternative's stored refutation).
    /// Konclude keeps the node object alive in the task's memory; the port
    /// cannot, and a later DDB analysis that walks such a dependency read the
    /// truncated slot (index out of bounds) or a node that took the slot
    /// since. Clear the individual of every such dependency node, so that the
    /// analysis takes Konclude's path for a dependency without an appropriate
    /// individual, and record it (docs/HYBRID-CB-HT.md section 18.2).
    ///
    /// Each dependency is examined once: `assign_new_dependency_individuals_to_epochs`
    /// files it under the innermost open epoch whose push-time node length is
    /// at most its node's index (the epoch that allocated the node), and this
    /// pop releases the dependencies filed under the popped epoch. A rescan
    /// of every dependency above the epoch's mark at every pop was quadratic
    /// in the nesting depth (a 120-decision consistency leaf).
    fn release_dependency_individuals_of_popped_nodes(&mut self) {
        self.assign_new_dependency_individuals_to_epochs();
        let Some(frame) = self.branch_epoch_release_frames.pop() else {
            return;
        };
        let node_len = self.nodes.len();
        let dep_len = self.dep_nodes.len();
        for index in frame.pending {
            if index >= dep_len {
                continue;
            }
            let id = DependencyId::new(index as Cint64);
            let individual = self.dep_nodes.get(id).base().individual_node;
            // Self-validating: a filed index may have been reused after a
            // spine truncation; only a dependency that names a truncated
            // node is released.
            if individual.is_some() && individual.index() >= node_len {
                self.dep_nodes.get_mut_journaled(id).base_mut().individual_node = NodeId::NONE;
                self.released_dependency_individuals.insert(index);
            }
        }
        if let Some(top) = self.branch_epoch_release_frames.last_mut() {
            top.cursor = dep_len;
        }
    }

    /// File every dependency created since the innermost frame's cursor under
    /// the epoch that allocated its node (see
    /// `release_dependency_individuals_of_popped_nodes`). A dependency whose
    /// node predates every open epoch is never released by a pop.
    fn assign_new_dependency_individuals_to_epochs(&mut self) {
        let dep_len = self.dep_nodes.len();
        let Some(top) = self.branch_epoch_release_frames.last() else {
            return;
        };
        let start = top.cursor.min(dep_len);
        for index in start..dep_len {
            let individual = self
                .dep_nodes
                .get(DependencyId::new(index as Cint64))
                .base()
                .individual_node;
            if individual.is_none() {
                continue;
            }
            let node_index = individual.index();
            let owner = self
                .branch_epoch_release_frames
                .partition_point(|frame| frame.node_len <= node_index);
            if owner > 0 {
                self.branch_epoch_release_frames[owner - 1].pending.push(index);
            }
        }
        if let Some(top) = self.branch_epoch_release_frames.last_mut() {
            top.cursor = dep_len;
        }
    }

    /// Release one dependency's individual at read time: the guard for a
    /// dependency whose individual was set after it was filed, so that no
    /// pop examined it (`release_dependency_individuals_of_popped_nodes`).
    pub fn release_dependency_individual(&mut self, dep_node: DependencyId) {
        if dep_node.is_none() {
            return;
        }
        self.dep_nodes.get_mut_journaled(dep_node).base_mut().individual_node = NodeId::NONE;
        self.released_dependency_individuals.insert(dep_node.index());
    }

    /// True when `dep_node`'s appropriate individual was released by
    /// [`Self::release_dependency_individuals_of_popped_nodes`].
    pub fn dependency_individual_released(&self, dep_node: DependencyId) -> bool {
        dep_node.is_some() && self.released_dependency_individuals.contains(&dep_node.index())
    }

    /// Open branch epochs (0 = none).
    #[inline]
    pub fn branch_epoch_depth(&self) -> usize {
        self.branch_epoch_depth
    }

    pub fn branching_tree_base_dependency_node(
        &mut self,
        tree_id: BranchingTreeId,
        create: bool,
    ) -> DependencyId {
        let base_dep_node = self.branching_tree(tree_id).base_dep_node;
        if base_dep_node.is_none() && create {
            let dep_node = self.alloc_independent_base_dependency_node();
            self.dep_node_mut(dep_node)
                .init_independent_base_dependency_node();
            self.branching_tree_mut(tree_id).base_dep_node = dep_node;
            dep_node
        } else {
            base_dep_node
        }
    }
    arena_accessors!(
        marker_indi_node_hashes,
        MarkerIndividualNodeHash,
        MarkerIndividualNodeHashId,
        marker_indi_node_hash,
        marker_indi_node_hash_mut,
        alloc_marker_indi_node_hash
    );
    arena_accessors!(
        marker_indi_node_datas,
        MarkerIndividualNodeData,
        MarkerIndividualNodeDataId,
        marker_indi_node_data,
        marker_indi_node_data_mut,
        alloc_marker_indi_node_data
    );
    arena_accessors!(
        unsat_cache_ret_datas,
        IndividualNodeUnsatisfiableOccurenceCacheRetrievalData,
        IndividualNodeUnsatisfiableOccurenceCacheRetrievalDataId,
        unsat_cache_ret_data,
        unsat_cache_ret_data_mut,
        alloc_unsat_cache_ret_data
    );
    arena_accessors!(
        referred_individual_tracking_vectors,
        ReferredIndividualTrackingVector,
        ReferredIndividualTrackingVectorId,
        referred_individual_tracking_vector,
        referred_individual_tracking_vector_mut,
        alloc_referred_individual_tracking_vector
    );

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getMarkerIndividualNodeHash(true)`.
    pub fn processing_data_box_marker_individual_node_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create_or_force_localisation: bool,
    ) -> MarkerIndividualNodeHashId {
        if create_or_force_localisation && data_box.loc_marker_indi_node_hash.is_none() {
            let prev = data_box.use_marker_indi_node_hash;
            let new_hash = self.alloc_marker_indi_node_hash(MarkerIndividualNodeHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.marker_indi_node_hash_mut(prev),
                    MarkerIndividualNodeHash::new(INVALID),
                );
                self.marker_indi_node_hash_mut(new_hash)
                    .init_marker_individual_node_hash(Some(&taken));
                *self.marker_indi_node_hash_mut(prev) = taken;
            } else {
                self.marker_indi_node_hash_mut(new_hash)
                    .init_marker_individual_node_hash(None);
            }
            data_box.loc_marker_indi_node_hash = new_hash;
            data_box.use_marker_indi_node_hash = new_hash;
        }
        data_box.use_marker_indi_node_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSaturationSucessorExtensionIndividualNodeProcessingQueue(true)`.
    pub fn processing_data_box_saturation_successor_extension_individual_node_processing_queue(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> SaturationSuccessorExtensionIndividualNodeProcessingQueueId {
        if data_box.sat_succ_ext_ind_node_proc_queue.is_none() && create {
            let queue = self.alloc_sat_succ_ext_ind_node_proc_queue(
                SaturationSuccessorExtensionIndividualNodeProcessingQueue::new(INVALID),
            );
            self.sat_succ_ext_ind_node_proc_queue_mut(queue)
                .init_processing_queue(None);
            data_box.sat_succ_ext_ind_node_proc_queue = queue;
        }
        data_box.sat_succ_ext_ind_node_proc_queue
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSaturationCriticalIndividualNodeProcessingQueue(true)`.
    pub fn processing_data_box_saturation_critical_individual_node_processing_queue(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> CriticalIndividualNodeProcessingQueueId {
        if data_box.sat_critical_indi_node_proc_queue.is_none() && create {
            let queue = self.alloc_sat_critical_ind_node_proc_queue(
                CriticalIndividualNodeProcessingQueue::new(INVALID),
            );
            self.sat_critical_ind_node_proc_queue_mut(queue)
                .init_processing_queue(None);
            data_box.sat_critical_indi_node_proc_queue = queue;
        }
        data_box.sat_critical_indi_node_proc_queue
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSaturationCriticalIndividualNodeConceptTestSet(true)`.
    pub fn processing_data_box_saturation_critical_individual_node_concept_test_set(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> CriticalIndividualNodeConceptTestSetId {
        if data_box.sat_critical_indi_node_con_test_set.is_none() && create {
            let set = self.alloc_sat_critical_ind_node_con_test_set(
                CriticalIndividualNodeConceptTestSet::new(INVALID),
            );
            self.sat_critical_ind_node_con_test_set_mut(set)
                .init_individual_node_concept_test_set(None);
            data_box.sat_critical_indi_node_con_test_set = set;
        }
        data_box.sat_critical_indi_node_con_test_set
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getNominalCachingLossReactivationHash(true)`.
    pub fn processing_data_box_nominal_caching_loss_reactivation_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create_or_force_localisation: bool,
    ) -> NominalCachingLossReactivationHashId {
        if data_box.loc_nom_caching_loss_react_hash.is_none() && create_or_force_localisation {
            let prev = data_box.use_nom_caching_loss_react_hash;
            let hash = self.alloc_nominal_caching_loss_reactivation_hash(
                NominalCachingLossReactivationHash::new(INVALID),
            );
            if prev.is_some() {
                let prev_hash = self.nominal_caching_loss_reactivation_hash(prev).clone();
                self.nominal_caching_loss_reactivation_hash_mut(hash)
                    .init_nominal_dependent_node_hash(Some(&prev_hash));
            } else {
                self.nominal_caching_loss_reactivation_hash_mut(hash)
                    .init_nominal_dependent_node_hash(None);
            }
            data_box.loc_nom_caching_loss_react_hash = hash;
            data_box.use_nom_caching_loss_react_hash = hash;
        }
        data_box.use_nom_caching_loss_react_hash
    }

    /// Context-threaded port of
    /// `CNominalCachingLossReactivationHash::getNominalCachingLossReactivationData(cint64, bool)`.
    pub fn nominal_caching_loss_reactivation_hash_get_data(
        &mut self,
        hash: NominalCachingLossReactivationHashId,
        nominal_id: Cint64,
        create: bool,
    ) -> NominalCachingLossReactivationDataId {
        if hash.is_none() {
            return NominalCachingLossReactivationDataId::NONE;
        }
        if !create {
            return self
                .nominal_caching_loss_reactivation_hash(hash)
                .get_nominal_caching_loss_reactivation_data(nominal_id);
        }

        let (current, prev) = {
            let data = self
                .nominal_caching_loss_reactivation_hash_mut(hash)
                .nominal_reactivation_data_hash
                .entry(nominal_id)
                .or_default();
            (data.reactivation_data, data.prev_reactivation_data)
        };
        if current.is_some() {
            return current;
        }

        let prev_data = if prev.is_some() {
            Some(self.nominal_caching_loss_reactivation_data(prev).clone())
        } else {
            None
        };
        let new_data = self.alloc_nominal_caching_loss_reactivation_data(
            NominalCachingLossReactivationData::new(INVALID),
        );
        self.nominal_caching_loss_reactivation_data_mut(new_data)
            .init_nominal_caching_loss_reactivation_data(nominal_id, prev_data.as_ref());
        let data = self
            .nominal_caching_loss_reactivation_hash_mut(hash)
            .nominal_reactivation_data_hash
            .entry(nominal_id)
            .or_default();
        data.reactivation_data = new_data;
        data.prev_reactivation_data = new_data;
        new_data
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSaturationInfluencedNominalSet(true)`.
    pub fn processing_data_box_saturation_influenced_nominal_set(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> SaturationInfluencedNominalSetId {
        if data_box.sat_influenced_nominal_set.is_none() && create {
            let set =
                self.alloc_sat_influenced_nominal_set(SaturationInfluencedNominalSet::new(INVALID));
            self.sat_influenced_nominal_set_mut(set)
                .init_influenced_nominal_set(None);
            data_box.sat_influenced_nominal_set = set;
        }
        data_box.sat_influenced_nominal_set
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSaturationNominalDependentNodeHash(true)`.
    pub fn processing_data_box_saturation_nominal_dependent_node_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> SaturationNominalDependentNodeHashId {
        if data_box.sat_nominal_dependent_node_hash.is_none() && create {
            let hash = self.alloc_sat_nominal_dependent_node_hash(
                SaturationNominalDependentNodeHash::new(INVALID),
            );
            self.sat_nominal_dependent_node_hash_mut(hash)
                .init_nominal_dependent_node_hash(None);
            data_box.sat_nominal_dependent_node_hash = hash;
        }
        data_box.sat_nominal_dependent_node_hash
    }

    /// Context-threaded port of
    /// `CSaturationNominalDependentNodeHash::addNominalDependentNode`.
    pub fn sat_nominal_dependent_node_hash_add_nominal_dependent_node(
        &mut self,
        hash: SaturationNominalDependentNodeHashId,
        nominal_id: Cint64,
        dependent_node: SatNodeId,
        connection_type: SaturationNominalConnectionType,
    ) -> SaturationNominalDependentNodeDataId {
        let data = self.alloc_sat_nominal_dependent_node_data(
            SaturationNominalDependentNodeData::new(INVALID),
        );
        self.sat_nominal_dependent_node_data_mut(data)
            .init_nominal_dependent_node_data(dependent_node, connection_type);
        let old_head = self
            .sat_nominal_dependent_node_hash_mut(hash)
            .add_nominal_dependent_node_data(nominal_id, data);
        self.sat_nominal_dependent_node_data_mut(data)
            .append(old_head);
        data
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getConceptNominalSchemaGroundingHash(true)`.
    pub fn processing_data_box_concept_nominal_schema_grounding_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> ConceptNominalSchemaGroundingHashId {
        if force_localisation && data_box.loc_grounding_hash.is_none() {
            let prev = data_box.use_grounding_hash;
            let new_hash =
                self.alloc_grounding_hash(ConceptNominalSchemaGroundingHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.grounding_hash_mut(prev),
                    ConceptNominalSchemaGroundingHash::new(INVALID),
                );
                self.grounding_hash_mut(new_hash)
                    .init_concept_nominal_schema_grounding_hash(Some(&taken));
                *self.grounding_hash_mut(prev) = taken;
            } else {
                self.grounding_hash_mut(new_hash)
                    .init_concept_nominal_schema_grounding_hash(None);
            }
            data_box.loc_grounding_hash = new_hash;
            data_box.use_grounding_hash = new_hash;
        }
        data_box.use_grounding_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getVariableBindingPathMergingHash(true)`.
    pub fn processing_data_box_variable_binding_path_merging_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> VariableBindingPathMergingHashId {
        if force_localisation && data_box.loc_var_binding_path_merging_hash.is_none() {
            let prev = data_box.use_var_binding_path_merging_hash;
            let new_hash =
                self.alloc_vbpath_merging_hash(VariableBindingPathMergingHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.vbpath_merging_hash_mut(prev),
                    VariableBindingPathMergingHash::new(INVALID),
                );
                self.vbpath_merging_hash_mut(new_hash)
                    .init_variable_binding_path_merging_hash(Some(&taken));
                *self.vbpath_merging_hash_mut(prev) = taken;
            } else {
                self.vbpath_merging_hash_mut(new_hash)
                    .init_variable_binding_path_merging_hash(None);
            }
            data_box.loc_var_binding_path_merging_hash = new_hash;
            data_box.use_var_binding_path_merging_hash = new_hash;
        }
        data_box.use_var_binding_path_merging_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getRepresentativeVariableBindingPathSetHash(true)`.
    pub fn processing_data_box_representative_variable_binding_path_set_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> RepresentativeVariableBindingPathSetHashId {
        if force_localisation && data_box.loc_rep_var_bind_path_set_hash.is_none() {
            let prev = data_box.use_rep_var_bind_path_set_hash;
            let new_hash = self.alloc_rep_var_bind_path_set_hash(
                RepresentativeVariableBindingPathSetHash::new(INVALID),
            );
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.rep_var_bind_path_set_hash_mut(prev),
                    RepresentativeVariableBindingPathSetHash::new(INVALID),
                );
                self.rep_var_bind_path_set_hash_mut(new_hash)
                    .init_representative_variable_binding_path_set_hash(Some(&taken));
                *self.rep_var_bind_path_set_hash_mut(prev) = taken;
            } else {
                self.rep_var_bind_path_set_hash_mut(new_hash)
                    .init_representative_variable_binding_path_set_hash(None);
            }
            data_box.loc_rep_var_bind_path_set_hash = new_hash;
            data_box.use_rep_var_bind_path_set_hash = new_hash;
        }
        data_box.use_rep_var_bind_path_set_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getRepresentativeVariableBindingPathHash(true)`.
    pub fn processing_data_box_representative_variable_binding_path_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> RepresentativeVariableBindingPathHashId {
        if force_localisation && data_box.loc_rep_var_bind_path_hash.is_none() {
            let prev = data_box.use_rep_var_bind_path_hash;
            let new_hash = self
                .alloc_rep_var_bind_path_hash(RepresentativeVariableBindingPathHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.rep_var_bind_path_hash_mut(prev),
                    RepresentativeVariableBindingPathHash::new(INVALID),
                );
                self.rep_var_bind_path_hash_mut(new_hash)
                    .init_representative_variable_binding_path_hash(Some(&taken));
                *self.rep_var_bind_path_hash_mut(prev) = taken;
            } else {
                self.rep_var_bind_path_hash_mut(new_hash)
                    .init_representative_variable_binding_path_hash(None);
            }
            data_box.loc_rep_var_bind_path_hash = new_hash;
            data_box.use_rep_var_bind_path_hash = new_hash;
        }
        data_box.use_rep_var_bind_path_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getRepresentativeVariableBindingPathJoiningKeyHash(true)`.
    pub fn processing_data_box_representative_variable_binding_path_joining_key_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> RepresentativeVariableBindingPathJoiningKeyHashId {
        if force_localisation && data_box.loc_rep_var_bind_path_joining_key_hash.is_none() {
            let prev = data_box.use_rep_var_bind_path_joining_key_hash;
            let new_hash = self.alloc_rep_var_bind_path_joining_key_hash(
                RepresentativeVariableBindingPathJoiningKeyHash::new(INVALID),
            );
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.rep_var_bind_path_joining_key_hash_mut(prev),
                    RepresentativeVariableBindingPathJoiningKeyHash::new(INVALID),
                );
                self.rep_var_bind_path_joining_key_hash_mut(new_hash)
                    .init_representative_variable_binding_path_joining_key_hash(Some(&taken));
                *self.rep_var_bind_path_joining_key_hash_mut(prev) = taken;
            } else {
                self.rep_var_bind_path_joining_key_hash_mut(new_hash)
                    .init_representative_variable_binding_path_joining_key_hash(None);
            }
            data_box.loc_rep_var_bind_path_joining_key_hash = new_hash;
            data_box.use_rep_var_bind_path_joining_key_hash = new_hash;
        }
        data_box.use_rep_var_bind_path_joining_key_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getRepresentativeJoiningHash(true)`.
    pub fn processing_data_box_representative_joining_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        force_localisation: bool,
    ) -> RepresentativeJoiningHashId {
        if force_localisation && data_box.loc_rep_joining_hash.is_none() {
            let prev = data_box.use_rep_joining_hash;
            let new_hash = self.alloc_rep_joining_hash(RepresentativeJoiningHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.rep_joining_hash_mut(prev),
                    RepresentativeJoiningHash::new(INVALID),
                );
                self.rep_joining_hash_mut(new_hash)
                    .init_representative_joining_hash(Some(&taken));
                *self.rep_joining_hash_mut(prev) = taken;
            } else {
                self.rep_joining_hash_mut(new_hash)
                    .init_representative_joining_hash(None);
            }
            data_box.loc_rep_joining_hash = new_hash;
            data_box.use_rep_joining_hash = new_hash;
        }
        data_box.use_rep_joining_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSignatureBlockingCandidateHash(true)`.
    pub fn processing_data_box_signature_blocking_candidate_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> SigBlockCandHashId {
        if data_box.signature_blocking_candidate_hash.is_none() && create {
            let prev = data_box.prev_signature_blocking_candidate_hash;
            let new_hash =
                self.alloc_sig_block_cand_hash(SignatureBlockingCandidateHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.sig_block_cand_hash_mut(prev),
                    SignatureBlockingCandidateHash::new(INVALID),
                );
                self.sig_block_cand_hash_mut(new_hash)
                    .init_signature_blocking_candidate_hash(Some(&taken));
                *self.sig_block_cand_hash_mut(prev) = taken;
            } else {
                self.sig_block_cand_hash_mut(new_hash)
                    .init_signature_blocking_candidate_hash(None);
            }
            data_box.signature_blocking_candidate_hash = new_hash;
            data_box.use_signature_blocking_candidate_hash = new_hash;
        }
        data_box.use_signature_blocking_candidate_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getSignatureNominalDelayingCandidateHash(true)`.
    pub fn processing_data_box_signature_nominal_delaying_candidate_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> SigBlockCandHashId {
        if data_box.signature_nominal_delaying_candidate_hash.is_none() && create {
            let prev = data_box.prev_signature_nominal_delaying_candidate_hash;
            let new_hash =
                self.alloc_sig_block_cand_hash(SignatureBlockingCandidateHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.sig_block_cand_hash_mut(prev),
                    SignatureBlockingCandidateHash::new(INVALID),
                );
                self.sig_block_cand_hash_mut(new_hash)
                    .init_signature_blocking_candidate_hash(Some(&taken));
                *self.sig_block_cand_hash_mut(prev) = taken;
            } else {
                self.sig_block_cand_hash_mut(new_hash)
                    .init_signature_blocking_candidate_hash(None);
            }
            data_box.signature_nominal_delaying_candidate_hash = new_hash;
            data_box.use_signature_nominal_delaying_candidate_hash = new_hash;
        }
        data_box.use_signature_nominal_delaying_candidate_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getBlockingIndividualNodeCandidateHash(true)`.
    pub fn processing_data_box_blocking_individual_node_candidate_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> BlockingIndividualNodeCandidateHashId {
        if data_box.blocking_indi_node_candidate_hash.is_none() && create {
            let prev = data_box.prev_blocking_indi_node_candidate_hash;
            let new_hash = self.alloc_blocking_indi_node_cand_hash(
                BlockingIndividualNodeCandidateHash::new(INVALID),
            );
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.blocking_indi_node_cand_hash_mut(prev),
                    BlockingIndividualNodeCandidateHash::new(INVALID),
                );
                self.blocking_indi_node_cand_hash_mut(new_hash)
                    .init_blocking_individual_node_candidate_hash(Some(&taken));
                *self.blocking_indi_node_cand_hash_mut(prev) = taken;
            } else {
                self.blocking_indi_node_cand_hash_mut(new_hash)
                    .init_blocking_individual_node_candidate_hash(None);
            }
            data_box.blocking_indi_node_candidate_hash = new_hash;
            data_box.use_blocking_indi_node_candidate_hash = new_hash;
        }
        data_box.use_blocking_indi_node_candidate_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getBlockingIndividualNodeLinkedCandidateHash(true)`.
    pub fn processing_data_box_blocking_individual_node_linked_candidate_hash(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> BlockingIndividualNodeLinkedCandidateHashId {
        if data_box.blocking_indi_node_linked_candidate_hash.is_none() && create {
            let prev = data_box.prev_blocking_indi_node_linked_candidate_hash;
            let new_hash = self.alloc_blocking_indi_node_linked_cand_hash(
                BlockingIndividualNodeLinkedCandidateHash::new(INVALID),
            );
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.blocking_indi_node_linked_cand_hash_mut(prev),
                    BlockingIndividualNodeLinkedCandidateHash::new(INVALID),
                );
                self.blocking_indi_node_linked_cand_hash_mut(new_hash)
                    .init_blocking_individual_node_candidate_hash(Some(&taken));
                *self.blocking_indi_node_linked_cand_hash_mut(prev) = taken;
            } else {
                self.blocking_indi_node_linked_cand_hash_mut(new_hash)
                    .init_blocking_individual_node_candidate_hash(None);
            }
            data_box.blocking_indi_node_linked_candidate_hash = new_hash;
            data_box.use_blocking_indi_node_linked_candidate_hash = new_hash;
        }
        data_box.use_blocking_indi_node_linked_candidate_hash
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getNodeSwitchHistory(true)`.
    pub fn processing_data_box_node_switch_history(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> NodeSwitchHistoryId {
        if data_box.node_switch_history.is_none() && create {
            let history =
                self.alloc_node_switch_history_from_prev(data_box.prev_node_switch_history);
            data_box.node_switch_history = history;
            data_box.use_node_switch_history = history;
        }
        data_box.use_node_switch_history
    }

    /// Context-threaded port helper for
    /// `CProcessingDataBox::getBranchingTree(true)`.
    pub fn processing_data_box_branching_tree(
        &mut self,
        data_box: &mut super::databox::ProcessingDataBox,
        create: bool,
    ) -> BranchingTreeId {
        if data_box.branching_tree.is_none() && create {
            let tree = self.alloc_branching_tree_from_prev(data_box.prev_branching_tree);
            data_box.branching_tree = tree;
            data_box.use_branching_tree = tree;
        }
        data_box.use_branching_tree
    }

    // --- W4.5 saturation-layer per-test satellite trios ---
    arena_accessors!(
        con_sat_descs,
        ConceptSaturationDescriptor,
        ConceptSaturationDescriptorId,
        con_sat_desc,
        con_sat_desc_mut,
        alloc_con_sat_desc
    );
    /// Port-facing saturation concept descriptor arena size.
    #[inline]
    pub fn con_sat_desc_count(&self) -> usize {
        self.con_sat_descs.len()
    }

    /// Diagnostic arena sizes for exact KM/Konclude saturation comparisons.
    #[inline]
    pub fn con_sat_proc_linker_count(&self) -> usize {
        self.con_sat_proc_linkers.len()
    }

    #[inline]
    pub fn backward_sat_prop_link_count(&self) -> usize {
        self.backward_sat_prop_links.len()
    }

    #[inline]
    pub fn backward_sat_prop_reapply_desc_count(&self) -> usize {
        self.backward_sat_prop_reapply_descs.len()
    }

    #[inline]
    pub fn role_backward_sat_prop_hash_count(&self) -> usize {
        self.role_backward_sat_prop_hashes.len()
    }

    #[inline]
    pub fn imp_reapply_con_sat_desc_count(&self) -> usize {
        self.imp_reapply_con_sat_descs.len()
    }

    /// Logical main/additional label entries.  Additional hashes can be shared,
    /// so the second value is intentionally a logical count rather than a byte
    /// estimate; it exposes copy-shape divergence without walking heap internals.
    pub fn reapply_con_sat_label_entry_counts(&self) -> (usize, usize) {
        self.reapply_con_sat_label_sets
            .iter()
            .fold((0, 0), |(main, additional), label| {
                (
                    main + label.concept_des_dep_hash.len(),
                    additional
                        + if label.has_additional_concept_des_dep_hash {
                            label.additional_concept_des_dep_hash.len()
                        } else {
                            0
                        },
                )
            })
    }

    /// Order-independent fingerprint of the physical concept-label contents.
    /// This deliberately includes inherited shadow entries: it is a diagnostic
    /// for locating the first state divergence between two saturation runs,
    /// not a semantic taxonomy hash. It runs only behind the opt-in census flag.
    pub fn saturation_label_state_fingerprint(&self) -> (u64, u64, usize) {
        #[inline]
        fn mix(mut value: u64) -> u64 {
            value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
            value ^ (value >> 31)
        }

        let mut xor = 0u64;
        let mut sum = 0u64;
        let mut count = 0usize;
        for (label_index, label) in self.reapply_con_sat_label_sets.iter().enumerate() {
            let mut visit = |tag: Cint64, data: ConceptSaturationDescriptorReapplyData| {
                let (concept, negated) = if data.con_sat_des().is_some()
                    && data.con_sat_des().index() < self.con_sat_descs.len()
                {
                    let descriptor = self.con_sat_descs.get(data.con_sat_des());
                    (descriptor.get_concept().raw as u64, u64::from(descriptor.get_negation()))
                } else {
                    (u64::MAX, 0)
                };
                let item = mix(label_index as u64)
                    ^ mix(tag as u64).rotate_left(11)
                    ^ mix(concept).rotate_left(29)
                    ^ mix(negated).rotate_left(47)
                    ^ mix(data.imp_reapply_con_sat_des().raw as u64).rotate_left(53);
                xor ^= item;
                sum = sum.wrapping_add(item);
                count += 1;
            };
            for (&tag, &data) in &label.concept_des_dep_hash {
                visit(tag, data);
            }
            if label.has_additional_concept_des_dep_hash {
                for (&tag, &data) in label.additional_concept_des_dep_hash.iter() {
                    visit(tag, data);
                }
            }
        }
        (xor, sum, count)
    }

    /// Diagnostic only (`KM_SAT_W4_CENSUS`). `copies` holds the nodes created
    /// by successor resolution, `owners` maps an ALL-extension record to the
    /// node it belongs to. Reports how many copies are still the resolved
    /// successor of a node reachable from a non-copy node ("live"), and how the
    /// label entries split into role-chain automaton states and the rest.
    pub fn w4_saturation_census(
        &self,
        onto: &super::super::model::ontology::OntologyArenas,
        copies: &HashSet<Cint64>,
        owners: &HashMap<Cint64, SatNodeId>,
    ) -> String {
        #[inline]
        fn mix(mut value: u64) -> u64 {
            value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
            value ^ (value >> 31)
        }
        // liveness
        let mut edges: HashMap<Cint64, Vec<Cint64>> = HashMap::default();
        let mut linked: HashSet<Cint64> = HashSet::default();
        let mut ext_records = 0usize;
        let mut ext_resolved_to_copy = 0usize;
        for (index, ext) in self.sat_successor_all_concept_ext_datas.iter().enumerate() {
            ext_records += 1;
            let target = ext.last_resolved_indi_proc_sat_node;
            if target.is_none() || !copies.contains(&target.raw) {
                continue;
            }
            ext_resolved_to_copy += 1;
            linked.insert(target.raw);
            if let Some(owner) = owners.get(&(index as Cint64)) {
                edges.entry(owner.raw).or_default().push(target.raw);
            }
        }
        let mut live: HashSet<Cint64> = HashSet::default();
        let mut stack: Vec<Cint64> = Vec::new();
        for (owner, targets) in &edges {
            if !copies.contains(owner) {
                for &target in targets {
                    if live.insert(target) {
                        stack.push(target);
                    }
                }
            }
        }
        while let Some(node) = stack.pop() {
            if let Some(targets) = edges.get(&node) {
                for &target in targets {
                    if live.insert(target) {
                        stack.push(target);
                    }
                }
            }
        }
        // labels: index 0 base nodes, 1 live copies, 2 other copies
        let mut nodes = [0usize; 3];
        let mut entries = [0usize; 3];
        let mut automaton = [0usize; 3];
        let mut distinct_full: [HashSet<(u64, u64, usize)>; 3] = Default::default();
        let mut distinct_other: [HashSet<(u64, u64, usize)>; 3] = Default::default();
        let mut distinct_auto: [HashSet<(u64, u64, usize)>; 3] = Default::default();
        let mut all_other: HashSet<(u64, u64, usize)> = HashSet::default();
        let mut all_auto: HashSet<(u64, u64, usize)> = HashSet::default();
        let mut auto_set_entries = 0usize;
        let mut base_xor = 0u64;
        let mut base_sum = 0u64;
        let mut seen_tags: HashSet<Cint64> = HashSet::default();
        // Hash-consed radix tries of the automaton sets (64 ids per leaf).
        let mut trie_leaves: HashMap<(u32, u64), u32> = HashMap::default();
        let mut trie_inner: HashMap<(u32, u32), u32> = HashMap::default();
        let mut trie_unshared = 0usize;
        let mut auto_sets: Vec<Vec<u32>> = Vec::with_capacity(self.sat_nodes.len());
        fn trie_build(
            items: &[(u32, u32)],
            inner: &mut HashMap<(u32, u32), u32>,
            unshared: &mut usize,
        ) -> u32 {
            if items.len() == 1 {
                return items[0].1 << 1;
            }
            let difference = items[0].0 ^ items[items.len() - 1].0;
            let bit = 31 - difference.leading_zeros();
            let split = items.partition_point(|item| (item.0 >> bit) & 1 == 0);
            let left = trie_build(&items[..split], inner, unshared);
            let right = trie_build(&items[split..], inner, unshared);
            *unshared += 1;
            let next = inner.len() as u32;
            (*inner.entry((left, right)).or_insert(next) << 1) | 1
        }
        for (index, node) in self.sat_nodes.iter().enumerate() {
            let raw = index as Cint64;
            let mut auto_ids: Vec<u32> = Vec::new();
            let class = if !copies.contains(&raw) {
                0
            } else if live.contains(&raw) {
                1
            } else {
                2
            };
            nodes[class] += 1;
            let label_id = node.reapply_con_sat_label_set;
            if label_id.is_none() || label_id.index() >= self.reapply_con_sat_label_sets.len() {
                continue;
            }
            let label = self.reapply_con_sat_label_sets.get(label_id);
            seen_tags.clear();
            let mut sig_other = (0u64, 0u64, 0usize);
            let mut sig_auto = (0u64, 0u64, 0usize);
            let mut visit = |tag: Cint64, data: ConceptSaturationDescriptorReapplyData| {
                if data.con_sat_des().is_none()
                    || data.con_sat_des().index() >= self.con_sat_descs.len()
                    || !seen_tags.insert(tag)
                {
                    return;
                }
                let descriptor = self.con_sat_descs.get(data.con_sat_des());
                if descriptor.get_concept().is_none() {
                    return;
                }
                let code = onto.concept(descriptor.get_concept()).get_operator_code();
                let item = mix(descriptor.get_concept().raw as u64)
                    ^ mix(u64::from(descriptor.get_negation())).rotate_left(47);
                let sig = if matches!(
                    code,
                    10 | 11 | -11 | 12 | 19 | 20 | 24 | 25 | 32 | 33 | 41 | 42 | 47 | 48
                ) {
                    auto_ids.push(
                        ((descriptor.get_concept().raw as u32) << 1) | u32::from(descriptor.get_negation()),
                    );
                    &mut sig_auto
                } else {
                    &mut sig_other
                };
                sig.0 ^= item;
                sig.1 = sig.1.wrapping_add(item);
                sig.2 += 1;
            };
            for (&tag, &data) in &label.concept_des_dep_hash {
                visit(tag, data);
            }
            if label.has_additional_concept_des_dep_hash {
                for (&tag, &data) in label.additional_concept_des_dep_hash.iter() {
                    visit(tag, data);
                }
            }
            auto_ids.sort_unstable();
            if !auto_ids.is_empty() {
                let mut blocks: Vec<(u32, u32)> = Vec::new();
                let mut position = 0usize;
                while position < auto_ids.len() {
                    let block = auto_ids[position] >> 6;
                    let mut word = 0u64;
                    while position < auto_ids.len() && auto_ids[position] >> 6 == block {
                        word |= 1u64 << (auto_ids[position] & 63);
                        position += 1;
                    }
                    let next = trie_leaves.len() as u32;
                    blocks.push((block, *trie_leaves.entry((block, word)).or_insert(next)));
                }
                trie_unshared += blocks.len();
                trie_build(&blocks, &mut trie_inner, &mut trie_unshared);
            }
            while auto_sets.len() < index {
                auto_sets.push(Vec::new());
            }
            auto_sets.push(auto_ids);
            entries[class] += sig_other.2 + sig_auto.2;
            automaton[class] += sig_auto.2;
            let full = (
                sig_other.0 ^ sig_auto.0.rotate_left(1),
                sig_other.1.wrapping_add(sig_auto.1.rotate_left(1)),
                sig_other.2 + sig_auto.2,
            );
            distinct_full[class].insert(full);
            distinct_other[class].insert(sig_other);
            distinct_auto[class].insert(sig_auto);
            all_other.insert(sig_other);
            if all_auto.insert(sig_auto) {
                auto_set_entries += sig_auto.2;
            }
            if class == 0 {
                let item = mix(node.get_individual_id() as u64)
                    ^ mix(full.0).rotate_left(13)
                    ^ mix(full.1).rotate_left(31);
                base_xor ^= item;
                base_sum = base_sum.wrapping_add(item);
            }
        }
        // What a copy adds to the automaton set of the node it was copied from.
        let mut copy_nodes = 0usize;
        let mut copy_delta_entries = 0usize;
        let mut copy_delta_distinct: HashSet<(u64, u64, usize)> = HashSet::default();
        let mut copy_delta_distinct_entries = 0usize;
        for (index, node) in self.sat_nodes.iter().enumerate() {
            let base = node.copy_indi_node;
            if base.is_none() || base.index() >= auto_sets.len() || index >= auto_sets.len() {
                continue;
            }
            copy_nodes += 1;
            let own = &auto_sets[index];
            let inherited = &auto_sets[base.index()];
            let mut sig = (0u64, 0u64, 0usize);
            let mut cursor = 0usize;
            for &id in own {
                while cursor < inherited.len() && inherited[cursor] < id {
                    cursor += 1;
                }
                if cursor < inherited.len() && inherited[cursor] == id {
                    continue;
                }
                let item = mix(u64::from(id));
                sig.0 ^= item;
                sig.1 = sig.1.wrapping_add(item);
                sig.2 += 1;
            }
            copy_delta_entries += sig.2;
            if copy_delta_distinct.insert(sig) {
                copy_delta_distinct_entries += sig.2;
            }
        }
        let mut out = format!(
            "trie-leaves={} trie-inner={} trie-unshared={} copy-nodes={} copy-delta-entries={} copy-delta-distinct={} copy-delta-distinct-entries={} ",
            trie_leaves.len(),
            trie_inner.len(),
            trie_unshared,
            copy_nodes,
            copy_delta_entries,
            copy_delta_distinct.len(),
            copy_delta_distinct_entries,
        );
        out += &format!(
            "nodes={} copies={} ext-records={} ext-on-copy={} linked-copies={} live-copies={} base-fingerprint={:016x}/{:016x} distinct-other-all={} distinct-automaton-sets-all={} automaton-set-entries-if-shared={}",
            self.sat_nodes.len(),
            copies.len(),
            ext_records,
            ext_resolved_to_copy,
            linked.len(),
            live.len(),
            base_xor,
            base_sum,
            all_other.len(),
            all_auto.len(),
            auto_set_entries,
        );
        for (class, name) in ["base", "live", "dead"].iter().enumerate() {
            out.push_str(&format!(
                " {}:{{nodes={} entries={} automaton={} distinct={} distinct-other={} distinct-automaton={}}}",
                name,
                nodes[class],
                entries[class],
                automaton[class],
                distinct_full[class].len(),
                distinct_other[class].len(),
                distinct_auto[class].len(),
            ));
        }
        out
    }

    /// Diagnostic only (`KM_SAT_W4_CENSUS`): replays, on the present labels, the
    /// hottest step of saturation with the factored kernel of
    /// `saturation::w4_sets`. For every ALL-extension record with a known owner
    /// it computes the set of automaton states the owner pushes to that
    /// successor (image of the owner's state set under every super-role of the
    /// creation role) and the set the resolved successor sends back (image under
    /// the inverse super-roles). Reports the time and the sizes of the shared
    /// structures. Changes nothing.
    pub fn w4_factored_simulation(
        &self,
        onto: &super::super::model::ontology::OntologyArenas,
        owners: &HashMap<Cint64, SatNodeId>,
    ) -> String {
        use super::super::model::op::{
            CCALL, CCAND, CCAQALL, CCAQAND, CCBRANCHALL, CCBRANCHAQALL, CCBRANCHAQAND, CCIMPLALL,
            CCIMPLAQALL, CCIMPLAQAND,
        };
        use super::super::saturation::w4_sets::{StateSets, EMPTY};
        fn is_automaton(code: Cint64) -> bool {
            matches!(code, 10 | 11 | -11 | 12 | 19 | 20 | 24 | 25 | 32 | 33 | 41 | 42 | 47 | 48)
        }
        let started = std::time::Instant::now();
        let mut sets = StateSets::new();
        let mut node_sets: Vec<u32> = Vec::with_capacity(self.sat_nodes.len());
        let mut ids: Vec<u32> = Vec::new();
        let mut seen_tags: HashSet<Cint64> = HashSet::default();
        let mut state_entries = 0u64;
        for node in self.sat_nodes.iter() {
            ids.clear();
            let label_id = node.reapply_con_sat_label_set;
            if label_id.is_some() && label_id.index() < self.reapply_con_sat_label_sets.len() {
                let label = self.reapply_con_sat_label_sets.get(label_id);
                seen_tags.clear();
                let mut visit = |tag: Cint64, data: ConceptSaturationDescriptorReapplyData| {
                    if data.con_sat_des().is_none()
                        || data.con_sat_des().index() >= self.con_sat_descs.len()
                        || !seen_tags.insert(tag)
                    {
                        return;
                    }
                    let descriptor = self.con_sat_descs.get(data.con_sat_des());
                    if descriptor.get_concept().is_none() || descriptor.get_negation() {
                        return;
                    }
                    if is_automaton(onto.concept(descriptor.get_concept()).get_operator_code()) {
                        ids.push(descriptor.get_concept().raw as u32);
                    }
                };
                for (&tag, &data) in &label.concept_des_dep_hash {
                    visit(tag, data);
                }
                if label.has_additional_concept_des_dep_hash {
                    for (&tag, &data) in label.additional_concept_des_dep_hash.iter() {
                        visit(tag, data);
                    }
                }
            }
            state_entries += ids.len() as u64;
            node_sets.push(sets.from_ids(&mut ids));
        }
        let build_seconds = started.elapsed().as_secs_f64();
        let (build_leaves, build_inner) = (sets.leaf_count(), sets.inner_count());

        // step(q, role): the automaton states that the universal restriction q
        // sends along `role` (its operands, conjunctions unfolded).
        let mut step_memo: HashMap<u32, (u32, Vec<u32>)> = HashMap::default();
        let concept_count = onto.concept_count() as usize;
        let mut step = |state: u32, role: u32, out: &mut Vec<u32>| {
            let entry = step_memo.entry(state).or_insert_with(|| {
                let concept = ConceptId::new(Cint64::from(state));
                let mut targets: Vec<u32> = Vec::new();
                if (state as usize) >= concept_count {
                    return (u32::MAX, targets);
                }
                let code = onto.concept(concept).get_operator_code();
                if !matches!(
                    code,
                    CCALL | CCAQALL | CCIMPLALL | CCBRANCHALL | CCBRANCHAQALL | CCIMPLAQALL
                ) {
                    return (u32::MAX, targets);
                }
                let mut stack: Vec<(ConceptId, bool)> = onto
                    .concept(concept)
                    .get_operand_list()
                    .iter()
                    .map(|link| (link.target, link.negated))
                    .collect();
                let mut seen: HashSet<Cint64> = HashSet::default();
                while let Some((current, negated)) = stack.pop() {
                    if negated
                        || current.is_none()
                        || current.index() >= concept_count
                        || !seen.insert(current.raw)
                    {
                        continue;
                    }
                    let current_code = onto.concept(current).get_operator_code();
                    if matches!(current_code, CCAND | CCAQAND | CCIMPLAQAND | CCBRANCHAQAND) {
                        for link in onto.concept(current).get_operand_list() {
                            stack.push((link.target, link.negated));
                        }
                    } else if is_automaton(current_code) {
                        targets.push(current.raw as u32);
                    }
                }
                (onto.concept(concept).get_role().raw as u32, targets)
            });
            if entry.0 == role {
                out.extend_from_slice(&entry.1);
            }
        };

        let simulation_started = std::time::Instant::now();
        let mut records = 0u64;
        let mut forward_states = 0u64;
        let mut backward_states = 0u64;
        let mut map_entries = 0u64;
        let mut distinct_forward: HashSet<u32> = HashSet::default();
        for (index, ext) in self.sat_successor_all_concept_ext_datas.iter().enumerate() {
            let Some(owner) = owners.get(&(index as Cint64)) else {
                continue;
            };
            let creation_role = ext.role;
            if creation_role.is_none() || owner.index() >= node_sets.len() {
                continue;
            }
            records += 1;
            let owner_set = node_sets[owner.index()];
            let target = if ext.last_resolved_indi_proc_sat_node.is_some() {
                ext.last_resolved_indi_proc_sat_node
            } else {
                ext.indi_proc_sat_node
            };
            let target_set = if target.is_some() && target.index() < node_sets.len() {
                node_sets[target.index()]
            } else {
                EMPTY
            };
            let mut forward = sets.image(owner_set, creation_role.raw as u32, &mut step);
            let mut backward = EMPTY;
            for link in onto.role(creation_role).get_indirect_super_role_list() {
                if link.target == creation_role && !link.negated {
                    continue;
                }
                if link.negated {
                    let image = sets.image(target_set, link.target.raw as u32, &mut step);
                    backward = sets.union(backward, image);
                } else {
                    let image = sets.image(owner_set, link.target.raw as u32, &mut step);
                    forward = sets.union(forward, image);
                }
            }
            forward_states += sets.size(forward);
            backward_states += sets.size(backward);
            distinct_forward.insert(forward);
            if ext.concept_extension_map.is_some() {
                map_entries += self
                    .sat_successor_concept_extension_map(ext.concept_extension_map)
                    .concept_extension_map
                    .len() as u64;
            }
        }
        format!(
            "sim-nodes={} sim-state-entries={} sim-build-s={:.2} sim-build-leaves={} sim-build-inner={} sim-records={} sim-s={:.2} sim-image-calls={} sim-image-leaf-misses={} sim-union-calls={} sim-leaves={} sim-inner={} sim-image-memo={} sim-union-memo={} sim-forward-states={} sim-distinct-forward-sets={} sim-backward-states={} sim-engine-map-entries={}",
            node_sets.len(),
            state_entries,
            build_seconds,
            build_leaves,
            build_inner,
            records,
            simulation_started.elapsed().as_secs_f64(),
            sets.image_calls,
            sets.image_leaf_misses,
            sets.union_calls,
            sets.leaf_count(),
            sets.inner_count(),
            sets.image_memo_len(),
            sets.union_memo_len(),
            forward_states,
            distinct_forward.len(),
            backward_states,
            map_entries,
        )
    }

    /// Physical saturation-label storage census. Unlike the logical count
    /// above, shared layer vectors and chunks are counted once by allocation
    /// identity. This is used only by opt-in ORE memory diagnostics.
    pub fn reapply_con_sat_label_physical_storage_counts(
        &self,
    ) -> (usize, usize, usize, usize, usize, usize, usize, usize) {
        let mut main_entries = 0usize;
        let mut main_capacity = 0usize;
        let mut layer_references = 0usize;
        let mut vector_ids = HashSet::default();
        let mut vector_slots = 0usize;
        let mut chunk_ids = HashSet::default();
        let mut chunk_entries = 0usize;
        let mut chunk_capacity = 0usize;

        for label in self.reapply_con_sat_label_sets.iter() {
            main_entries += label.concept_des_dep_hash.len();
            main_capacity += label.concept_des_dep_hash.capacity();
            let (vector_id, layer_count, vector_capacity) = label
                .additional_concept_des_dep_hash
                .diagnostic_vector_storage();
            layer_references += layer_count;
            if vector_ids.insert(vector_id) {
                vector_slots += vector_capacity;
            }
            for (chunk_id, entries, capacity) in label
                .additional_concept_des_dep_hash
                .diagnostic_chunk_storage()
            {
                if chunk_ids.insert(chunk_id) {
                    chunk_entries += entries;
                    chunk_capacity += capacity;
                }
            }
        }
        (
            main_entries,
            main_capacity,
            layer_references,
            vector_ids.len(),
            vector_slots,
            chunk_ids.len(),
            chunk_entries,
            chunk_capacity,
        )
    }

    /// Primary-vector allocation census for the saturation subsystem. This is
    /// diagnostic-only and excludes nested maps/vectors, which are counted by
    /// subsystem-specific census code such as the saturation-label report.
    pub fn saturation_arena_storage_rows(&self) -> Vec<(&'static str, usize, usize, usize, usize)> {
        let mut rows = Vec::new();
        macro_rules! row {
            ($name:literal, $field:ident) => {{
                let arena = &self.$field;
                rows.push((
                    $name,
                    arena.len(),
                    arena.capacity(),
                    arena.item_size(),
                    arena.reserved_item_bytes(),
                ));
            }};
        }
        row!("sat_nodes", sat_nodes);
        row!("con_sat_descs", con_sat_descs);
        row!("con_sat_proc_linkers", con_sat_proc_linkers);
        row!("role_sat_proc_linkers", role_sat_proc_linkers);
        row!("backward_sat_prop_links", backward_sat_prop_links);
        row!(
            "backward_sat_prop_reapply_descs",
            backward_sat_prop_reapply_descs
        );
        row!(
            "role_backward_sat_prop_hashes",
            role_backward_sat_prop_hashes
        );
        row!("sat_succ_datas", sat_succ_datas);
        row!("sat_succ_creation_role_cells", sat_succ_creation_role_cells);
        row!("sat_succ_ext_datas", sat_succ_ext_datas);
        row!(
            "indi_sat_succ_link_data_linkers",
            indi_sat_succ_link_data_linkers
        );
        row!("linked_role_sat_succ_datas", linked_role_sat_succ_datas);
        row!("linked_role_sat_succ_hashes", linked_role_sat_succ_hashes);
        row!("indi_sat_node_ext_datas", indi_sat_node_ext_datas);
        row!("sat_indi_node_succ_ext_datas", sat_indi_node_succ_ext_datas);
        row!(
            "sat_indi_node_all_concept_ext_datas",
            sat_indi_node_all_concept_ext_datas
        );
        row!(
            "sat_linked_succ_indi_all_concept_ext_datas",
            sat_linked_succ_indi_all_concept_ext_datas
        );
        row!(
            "sat_successor_all_concept_ext_datas",
            sat_successor_all_concept_ext_datas
        );
        row!(
            "sat_indi_node_ext_resolve_datas",
            sat_indi_node_ext_resolve_datas
        );
        row!(
            "sat_indi_node_ext_resolve_hashes",
            sat_indi_node_ext_resolve_hashes
        );
        row!("sat_concept_extension_maps", sat_concept_extension_maps);
        row!(
            "sat_successor_concept_extension_maps",
            sat_successor_concept_extension_maps
        );
        row!(
            "sat_indi_node_functional_concept_ext_datas",
            sat_indi_node_functional_concept_ext_datas
        );
        row!(
            "sat_successor_functional_concept_ext_datas",
            sat_successor_functional_concept_ext_datas
        );
        row!(
            "sat_disjunct_common_concept_extraction_datas",
            sat_disjunct_common_concept_extraction_datas
        );
        row!(
            "sat_disjunct_extraction_linkers",
            sat_disjunct_extraction_linkers
        );
        row!(
            "sat_atmost_successor_merging_datas",
            sat_atmost_successor_merging_datas
        );
        row!(
            "sat_atmost_successor_merging_hashes",
            sat_atmost_successor_merging_hashes
        );
        row!(
            "linked_data_value_assertion_datas",
            linked_data_value_assertion_datas
        );
        row!(
            "data_value_role_assertion_linkers",
            data_value_role_assertion_linkers
        );
        row!("sat_indi_node_datatype_datas", sat_indi_node_datatype_datas);
        row!(
            "sat_succ_role_assertion_linkers",
            sat_succ_role_assertion_linkers
        );
        row!(
            "critical_pred_role_card_datas",
            critical_pred_role_card_datas
        );
        row!(
            "critical_pred_role_card_hashes",
            critical_pred_role_card_hashes
        );
        row!("reapply_con_sat_label_sets", reapply_con_sat_label_sets);
        row!("imp_reapply_con_sat_descs", imp_reapply_con_sat_descs);
        row!(
            "sat_modified_process_update_linkers",
            sat_modified_process_update_linkers
        );
        row!(
            "indi_sat_process_node_linkers",
            indi_sat_process_node_linkers
        );
        rows.sort_unstable_by(|left, right| right.4.cmp(&left.4));
        rows
    }

    /// Aggregate nested-container capacity for the largest saturation records.
    /// The byte estimate covers payload slots, excluding allocator metadata and
    /// hash control bytes.
    pub fn saturation_nested_storage_rows(
        &self,
    ) -> Vec<(&'static str, usize, usize, usize, usize)> {
        let mut rows = Vec::new();
        let mut add = |name, len: usize, capacity: usize, entry_size: usize| {
            rows.push((
                name,
                len,
                capacity,
                entry_size,
                capacity.saturating_mul(entry_size),
            ));
        };

        add(
            "sat_succ_creation_roles",
            self.sat_succ_creation_role_cells.len(),
            self.sat_succ_creation_role_cells.capacity(),
            std::mem::size_of::<CreationRoleCell>(),
        );

        // Interned maps share their allocation through Arc. Count each backing
        // once so this diagnostic tracks physical storage rather than logical
        // references to it.
        let mut successor_concept_maps = HashSet::default();
        let (len, capacity) = self
            .sat_successor_concept_extension_maps
            .iter()
            .filter_map(|map| {
                let ptr = std::sync::Arc::as_ptr(&map.concept_extension_map) as usize;
                successor_concept_maps.insert(ptr).then_some((
                    map.concept_extension_map.len(),
                    map.concept_extension_map.capacity(),
                ))
            })
            .fold((0usize, 0usize), |acc, item| {
                (acc.0 + item.0, acc.1 + item.1)
            });
        add(
            "sat_successor_concept_map_entries",
            len,
            capacity,
            std::mem::size_of::<(Cint64, SaturationSuccessorConceptExtensionMapData)>(),
        );

        let (len, capacity) =
            self.sat_linked_succ_indi_all_concept_ext_datas
                .iter()
                .fold((0, 0), |acc, data| {
                    (
                        acc.0 + data.role_concept_extension_hash.len(),
                        acc.1 + data.role_concept_extension_hash.capacity(),
                    )
                });
        add(
            "sat_linked_successor_role_entries",
            len,
            capacity,
            std::mem::size_of::<(RoleId, SaturationSuccessorAllConceptExtensionDataId)>(),
        );

        let (len, capacity) =
            self.role_backward_sat_prop_hashes
                .iter()
                .fold((0, 0), |acc, hash| {
                    (
                        acc.0 + hash.role_back_prop_data_hash.len(),
                        acc.1 + hash.role_back_prop_data_hash.capacity(),
                    )
                });
        add(
            "backward_role_hash_entries",
            len,
            capacity,
            std::mem::size_of::<(RoleId, RoleBackwardSaturationPropagationHashData)>(),
        );

        let (
            concept_len,
            concept_capacity,
            individual_len,
            individual_capacity,
            role_len,
            role_capacity,
        ) = self
            .sat_indi_node_ext_resolve_hashes
            .iter()
            .fold((0, 0, 0, 0, 0, 0), |acc, hash| {
                (
                    acc.0 + hash.concept_resolve_hash.len(),
                    acc.1 + hash.concept_resolve_hash.capacity(),
                    acc.2 + hash.individual_resolve_hash.len(),
                    acc.3 + hash.individual_resolve_hash.capacity(),
                    acc.4 + hash.role_resolve_hash.len(),
                    acc.5 + hash.role_resolve_hash.capacity(),
                )
            });
        add(
            "extension_resolve_concept_entries",
            concept_len,
            concept_capacity,
            std::mem::size_of::<(
                (ConceptId, bool),
                SaturationIndividualNodeExtensionResolveHashData,
            )>(),
        );
        add(
            "extension_resolve_individual_entries",
            individual_len,
            individual_capacity,
            std::mem::size_of::<(SatNodeId, SaturationIndividualNodeExtensionResolveHashData)>(),
        );
        add(
            "extension_resolve_role_entries",
            role_len,
            role_capacity,
            std::mem::size_of::<(RoleId, SaturationIndividualNodeExtensionResolveHashData)>(),
        );

        let (
            depending_len,
            depending_capacity,
            connected_len,
            connected_capacity,
            cardinality_len,
            cardinality_capacity,
        ) = self.sat_nodes.iter().fold((0, 0, 0, 0, 0, 0), |acc, node| {
            (
                acc.0 + node.depending_indi_node_linker.len(),
                acc.1 + node.depending_indi_node_linker.capacity(),
                acc.2 + node.non_inverse_connected_indi_node_linker.len(),
                acc.3 + node.non_inverse_connected_indi_node_linker.capacity(),
                acc.4 + node.multiple_cardinality_ancestor_nodes_linker.len(),
                acc.5 + node.multiple_cardinality_ancestor_nodes_linker.capacity(),
            )
        });
        add(
            "sat_node_depending_entries",
            depending_len,
            depending_capacity,
            std::mem::size_of::<NegLink<SatNodeId>>(),
        );
        add(
            "sat_node_connected_entries",
            connected_len,
            connected_capacity,
            std::mem::size_of::<SatNodeId>(),
        );
        add(
            "sat_node_cardinality_ancestor_entries",
            cardinality_len,
            cardinality_capacity,
            std::mem::size_of::<SatNodeId>(),
        );

        rows.sort_unstable_by(|left, right| right.4.cmp(&left.4));
        rows
    }

    /// Bounded content-duplication sample for successor concept maps.
    ///
    /// The signature is order-independent because the underlying maps are
    /// hash tables. Two independent 64-bit accumulators plus the exact length
    /// make accidental collisions negligible for this diagnostic. Production
    /// never calls this unless `KM_SAT_MAP_DEDUP_CENSUS` is explicitly set.
    pub fn saturation_successor_concept_map_dedup_sample(
        &self,
        max_maps: usize,
    ) -> (usize, usize, usize, usize) {
        let map_count = self.sat_successor_concept_extension_maps.len();
        if map_count == 0 || max_maps == 0 {
            return (0, 0, 0, 0);
        }
        let stride = map_count.div_ceil(max_maps).max(1);
        let mut signatures = HashSet::with_capacity_and_hasher(map_count.div_ceil(stride), Default::default());
        let mut sampled_maps = 0usize;
        let mut sampled_entries = 0usize;
        let mut unique_entries = 0usize;

        for (index, map) in self.sat_successor_concept_extension_maps.iter().enumerate() {
            if index % stride != 0 {
                continue;
            }
            let mut xor = 0u64;
            let mut sum = 0u64;
            for (&tag, data) in map.concept_extension_map.iter() {
                let flags = u64::from(data.positive) | (u64::from(data.negative) << 1);
                let mut value = (tag as u64)
                    ^ (data.concept.raw as u64).rotate_left(21)
                    ^ flags.rotate_left(47);
                value ^= value >> 30;
                value = value.wrapping_mul(0xbf58476d1ce4e5b9);
                value ^= value >> 27;
                value = value.wrapping_mul(0x94d049bb133111eb);
                value ^= value >> 31;
                xor ^= value;
                sum = sum.wrapping_add(value.rotate_left((tag as u32) & 63));
            }
            sampled_maps += 1;
            sampled_entries += map.concept_extension_map.len();
            if signatures.insert((map.concept_extension_map.len(), xor, sum)) {
                unique_entries += map.concept_extension_map.len();
            }
        }
        (
            sampled_maps,
            signatures.len(),
            sampled_entries,
            unique_entries,
        )
    }

    /// Move the SATURATION-side arena state out of `other` into `self` (swap).
    ///
    /// KONCLUDE-PORT-NOTE[api]: in Konclude the approximation-saturation task
    /// stays alive for the whole (pre)computation and the completion tasks
    /// dereference raw pointers into its memory (via the concept↔saturation
    /// reference linkings). The port keeps saturation nodes in the SAME
    /// `ProcessContext` id space as the completion probes, so a probe-env
    /// reset (`bridge::reset_probe_env`) must carry the saturation arenas
    /// over — this method is that carry. The completion probes only READ
    /// these arenas (the saturation drive is the sole writer), so moving
    /// them across resets reproduces Konclude's stable-pointer semantics.
    ///
    /// `indi_sat_block_datas` (the COMPLETION node's saturation-blocking
    /// satellite) is deliberately NOT moved: it is per-probe search state.
    pub fn adopt_saturation_state_from(&mut self, other: &mut ProcessContext) {
        use std::mem::swap;
        swap(&mut self.sat_nodes, &mut other.sat_nodes);
        swap(
            &mut self.sat_nominal_handling_datas,
            &mut other.sat_nominal_handling_datas,
        );
        swap(
            &mut self.sat_succ_ext_ind_node_proc_queues,
            &mut other.sat_succ_ext_ind_node_proc_queues,
        );
        swap(
            &mut self.sat_critical_ind_node_proc_queues,
            &mut other.sat_critical_ind_node_proc_queues,
        );
        swap(
            &mut self.sat_critical_ind_node_con_test_sets,
            &mut other.sat_critical_ind_node_con_test_sets,
        );
        swap(
            &mut self.critical_sat_concept_queues,
            &mut other.critical_sat_concept_queues,
        );
        swap(
            &mut self.critical_sat_concept_type_queues,
            &mut other.critical_sat_concept_type_queues,
        );
        swap(
            &mut self.sat_influenced_nominal_sets,
            &mut other.sat_influenced_nominal_sets,
        );
        swap(
            &mut self.sat_nominal_dependent_node_hashes,
            &mut other.sat_nominal_dependent_node_hashes,
        );
        swap(
            &mut self.sat_nominal_dependent_node_datas,
            &mut other.sat_nominal_dependent_node_datas,
        );
        swap(&mut self.con_sat_descs, &mut other.con_sat_descs);
        swap(&mut self.sat_lane, &mut other.sat_lane);
        swap(
            &mut self.saturation_worktables_released,
            &mut other.saturation_worktables_released,
        );
        swap(
            &mut self.con_sat_proc_linkers,
            &mut other.con_sat_proc_linkers,
        );
        swap(
            &mut self.role_sat_proc_linkers,
            &mut other.role_sat_proc_linkers,
        );
        swap(
            &mut self.backward_sat_prop_links,
            &mut other.backward_sat_prop_links,
        );
        swap(
            &mut self.backward_sat_prop_reapply_descs,
            &mut other.backward_sat_prop_reapply_descs,
        );
        swap(
            &mut self.role_backward_sat_prop_hashes,
            &mut other.role_backward_sat_prop_hashes,
        );
        swap(&mut self.sat_succ_datas, &mut other.sat_succ_datas);
        swap(
            &mut self.sat_succ_creation_role_cells,
            &mut other.sat_succ_creation_role_cells,
        );
        swap(&mut self.sat_succ_ext_datas, &mut other.sat_succ_ext_datas);
        swap(
            &mut self.indi_sat_succ_link_data_linkers,
            &mut other.indi_sat_succ_link_data_linkers,
        );
        swap(
            &mut self.linked_role_sat_succ_datas,
            &mut other.linked_role_sat_succ_datas,
        );
        swap(
            &mut self.linked_role_sat_succ_hashes,
            &mut other.linked_role_sat_succ_hashes,
        );
        swap(
            &mut self.indi_sat_node_ext_datas,
            &mut other.indi_sat_node_ext_datas,
        );
        swap(
            &mut self.sat_indi_node_succ_ext_datas,
            &mut other.sat_indi_node_succ_ext_datas,
        );
        swap(
            &mut self.sat_indi_node_all_concept_ext_datas,
            &mut other.sat_indi_node_all_concept_ext_datas,
        );
        swap(
            &mut self.sat_linked_succ_indi_all_concept_ext_datas,
            &mut other.sat_linked_succ_indi_all_concept_ext_datas,
        );
        swap(
            &mut self.sat_successor_all_concept_ext_datas,
            &mut other.sat_successor_all_concept_ext_datas,
        );
        swap(
            &mut self.sat_indi_node_ext_resolve_datas,
            &mut other.sat_indi_node_ext_resolve_datas,
        );
        swap(
            &mut self.sat_indi_node_ext_resolve_hashes,
            &mut other.sat_indi_node_ext_resolve_hashes,
        );
        swap(
            &mut self.sat_concept_extension_maps,
            &mut other.sat_concept_extension_maps,
        );
        swap(
            &mut self.sat_successor_concept_extension_maps,
            &mut other.sat_successor_concept_extension_maps,
        );
        swap(
            &mut self.sat_successor_concept_map_interner,
            &mut other.sat_successor_concept_map_interner,
        );
        swap(
            &mut self.sat_copy_init_role_linker_interner,
            &mut other.sat_copy_init_role_linker_interner,
        );
        swap(
            &mut self.sat_copy_init_role_linker_sets,
            &mut other.sat_copy_init_role_linker_sets,
        );
        swap(
            &mut self.sat_indi_node_functional_concept_ext_datas,
            &mut other.sat_indi_node_functional_concept_ext_datas,
        );
        swap(
            &mut self.sat_successor_functional_concept_ext_datas,
            &mut other.sat_successor_functional_concept_ext_datas,
        );
        swap(
            &mut self.sat_disjunct_common_concept_extraction_datas,
            &mut other.sat_disjunct_common_concept_extraction_datas,
        );
        swap(
            &mut self.sat_disjunct_extraction_linkers,
            &mut other.sat_disjunct_extraction_linkers,
        );
        swap(
            &mut self.sat_atmost_successor_merging_datas,
            &mut other.sat_atmost_successor_merging_datas,
        );
        swap(
            &mut self.sat_atmost_successor_merging_hashes,
            &mut other.sat_atmost_successor_merging_hashes,
        );
        swap(
            &mut self.sat_indi_node_datatype_datas,
            &mut other.sat_indi_node_datatype_datas,
        );
        swap(
            &mut self.sat_succ_role_assertion_linkers,
            &mut other.sat_succ_role_assertion_linkers,
        );
        swap(
            &mut self.reapply_con_sat_label_sets,
            &mut other.reapply_con_sat_label_sets,
        );
        swap(
            &mut self.imp_reapply_con_sat_descs,
            &mut other.imp_reapply_con_sat_descs,
        );
        swap(
            &mut self.sat_modified_process_update_linkers,
            &mut other.sat_modified_process_update_linkers,
        );
        swap(
            &mut self.indi_sat_process_node_linkers,
            &mut other.indi_sat_process_node_linkers,
        );
        swap(
            &mut self.extended_con_ref_linking_datas,
            &mut other.extended_con_ref_linking_datas,
        );
    }

    arena_accessors!(
        con_sat_proc_linkers,
        ConceptSaturationProcessLinker,
        ConceptSaturationProcessLinkerId,
        con_sat_proc_linker,
        con_sat_proc_linker_mut,
        alloc_con_sat_proc_linker
    );
    arena_accessors!(
        imp_reapply_con_sat_descs,
        ImplicationReapplyConceptSaturationDescriptor,
        ImplicationReapplyConceptSaturationDescriptorId,
        imp_reapply_con_sat_desc,
        imp_reapply_con_sat_desc_mut,
        alloc_imp_reapply_con_sat_desc
    );
    arena_accessors!(
        sat_modified_process_update_linkers,
        SaturationModifiedProcessUpdateLinker,
        SaturationModifiedProcessUpdateLinkerId,
        sat_modified_process_update_linker,
        sat_modified_process_update_linker_mut,
        alloc_sat_modified_process_update_linker
    );

    /// Port of `CConceptSaturationProcessLinker::append(oldHead)` for arena ids.
    pub fn append_concept_saturation_process_linker_chain(
        &mut self,
        head: ConceptSaturationProcessLinkerId,
        old_head: ConceptSaturationProcessLinkerId,
    ) -> ConceptSaturationProcessLinkerId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.con_sat_proc_linker(tail).next.is_some() {
            tail = self.con_sat_proc_linker(tail).next;
        }
        self.con_sat_proc_linker_mut(tail).next = old_head;
        head
    }

    /// Port of `CConceptSaturationDescriptor::append(oldHead)` for arena ids.
    pub fn append_concept_saturation_descriptor_chain(
        &mut self,
        head: ConceptSaturationDescriptorId,
        old_head: ConceptSaturationDescriptorId,
    ) -> ConceptSaturationDescriptorId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.con_sat_desc(tail).get_next_concept_desciptor().is_some() {
            tail = self.con_sat_desc(tail).get_next_concept_desciptor();
        }
        self.con_sat_desc_mut(tail).set_next(old_head);
        head
    }

    /// Port of `CImplicationReapplyConceptSaturationDescriptor::append(oldHead)`.
    pub fn append_implication_reapply_concept_saturation_descriptor_chain(
        &mut self,
        head: ImplicationReapplyConceptSaturationDescriptorId,
        old_head: ImplicationReapplyConceptSaturationDescriptorId,
    ) -> ImplicationReapplyConceptSaturationDescriptorId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.imp_reapply_con_sat_desc(tail).get_next().is_some() {
            tail = self.imp_reapply_con_sat_desc(tail).get_next();
        }
        self.imp_reapply_con_sat_desc_mut(tail).set_next(old_head);
        head
    }

    /// Port of `CSaturationModifiedProcessUpdateLinker::append(oldHead)`.
    pub fn append_saturation_modified_process_update_linker_chain(
        &mut self,
        head: SaturationModifiedProcessUpdateLinkerId,
        old_head: SaturationModifiedProcessUpdateLinkerId,
    ) -> SaturationModifiedProcessUpdateLinkerId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.sat_modified_process_update_linker(tail).next.is_some() {
            tail = self.sat_modified_process_update_linker(tail).next;
        }
        self.sat_modified_process_update_linker_mut(tail).next = old_head;
        head
    }

    /// Context-threaded port of
    /// `CReapplyConceptSaturationLabelSet::addModifiedUpdateLinker`.
    pub fn reapply_con_sat_label_set_add_modified_update_linker(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        mod_update_linker: SaturationModifiedProcessUpdateLinkerId,
    ) -> ReapplyConceptSaturationLabelSetId {
        if label_set.is_none() || mod_update_linker.is_none() {
            return label_set;
        }
        let old_head = self
            .reapply_con_sat_label_set(label_set)
            .get_modified_update_linker();
        let new_head = self
            .append_saturation_modified_process_update_linker_chain(mod_update_linker, old_head);
        self.reapply_con_sat_label_set_mut(label_set)
            .set_modified_update_linker(new_head);
        label_set
    }

    /// Context-threaded port of
    /// `CReapplyConceptSaturationLabelSet::insertConceptReapplicationReturnTriggered`.
    /// KONCLUDE-PORT-NOTE[api-extension]: C++ hardcodes the triggered check to
    /// `mConSatDes && !mConSatDes->isNegated()` (positive presence) because
    /// Konclude's absorption only ever builds implication triggers that wait
    /// for POSITIVE concepts (the trigger linkers store the inverted `¬sub`
    /// polarity). The bridge's clause encoding (`implication()` in bridge.rs)
    /// also emits negative-presence triggers (non-negated linkers), for which
    /// the insert-side reapply match (`linker.negated != con_neg`) is already
    /// polarity-aware — so the wanted presence polarity is threaded through
    /// here as `wanted_negation`. For Konclude-shaped triggers callers pass
    /// `false` and the behaviour is identical to the C++.
    pub fn reapply_con_sat_label_set_insert_concept_reapplication_return_triggered(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
        wanted_negation: bool,
        reapply_imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId,
        con_sat_des: Option<&mut ConceptSaturationDescriptorId>,
    ) -> bool {
        let copy_from_additional = {
            let label_set_ref = self.reapply_con_sat_label_set(label_set);
            let main_missing = label_set_ref
                .concept_des_dep_hash
                .get(&con_tag)
                .map(|data| data.con_sat_des().is_none() && data.imp_reapply_con_sat_des().is_none())
                .unwrap_or(true);
            if main_missing && label_set_ref.has_additional_concept_des_dep_hash {
                label_set_ref
                    .additional_concept_des_dep_hash
                    .get(&con_tag)
                    .copied()
            } else {
                None
            }
        };

        let (old_head, direct_con_sat_des, had_reapply) = {
            let label_set_ref = self.reapply_con_sat_label_set_mut(label_set);
            let data = label_set_ref
                .concept_des_dep_hash
                .entry(con_tag)
                .or_insert_with(ConceptSaturationDescriptorReapplyData::new);
            if data.con_sat_des().is_none() && data.imp_reapply_con_sat_des().is_none() {
                if let Some(prev_data) = copy_from_additional {
                    if prev_data.con_sat_des().is_some() {
                        data.set_con_sat_des(prev_data.con_sat_des());
                    }
                    if prev_data.imp_reapply_con_sat_des().is_some() {
                        data.set_imp_reapply_con_sat_des(prev_data.imp_reapply_con_sat_des());
                    }
                }
            }
            let old_head = data.imp_reapply_con_sat_des();
            let direct_con_sat_des = data.con_sat_des();
            let had_reapply = old_head.is_some();
            (old_head, direct_con_sat_des, had_reapply)
        };
        let direct_con_sat_des = if direct_con_sat_des.is_none()
            && self.sat_lane.mode != 0
            && self.sat_lane.family_desc(con_tag).is_some()
        {
            // w6: the hash now holds an entry of an automaton-family tag; the
            // concept itself may be in the label's automaton set.
            self.sat_lane.note_hash_entry(con_tag);
            if self.sat_label_lane_contains(label_set, con_tag) {
                self.sat_lane.family_desc(con_tag)
            } else {
                direct_con_sat_des
            }
        } else {
            direct_con_sat_des
        };
        let triggered = direct_con_sat_des.is_some()
            && self.con_sat_desc(direct_con_sat_des).get_negation() == wanted_negation;

        if !had_reapply {
            self.reapply_con_sat_label_set_mut(label_set).totel_count += 1;
        }
        if triggered {
            if let Some(con_sat_des) = con_sat_des {
                *con_sat_des = direct_con_sat_des;
            }
        }

        let new_head = self.append_implication_reapply_concept_saturation_descriptor_chain(
            reapply_imp_reapply_con_sat_des,
            old_head,
        );
        self.reapply_con_sat_label_set_mut(label_set)
            .concept_des_dep_hash
            .entry(con_tag)
            .or_insert_with(ConceptSaturationDescriptorReapplyData::new)
            .set_imp_reapply_con_sat_des(new_head);

        triggered
    }

    /// Context-threaded port of
    /// `CReapplyConceptSaturationLabelSet::insertConceptReturnClashed`.
    pub fn reapply_con_sat_label_set_insert_concept_return_clashed(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_sat_des: ConceptSaturationDescriptorId,
        con_tag: Cint64,
        new_insertion: Option<&mut bool>,
        imp_reapply_con_sat_des: Option<&mut ImplicationReapplyConceptSaturationDescriptorId>,
    ) -> bool {
        if self.sat_lane.mode != 0 && self.sat_lane.family_desc(con_tag).is_some() {
            // w6: this insertion of an automaton-family concept goes through
            // the hash (negated polarity, or an entry of the tag exists).
            // Remember the tag, and treat a member of the label's automaton
            // set as the existing positive entry it is.
            self.sat_lane.note_hash_entry(con_tag);
            if self.sat_label_lane_contains(label_set, con_tag) {
                let imp_head = self
                    .reapply_con_sat_label_set(label_set)
                    .implication_reapply_head_in_hash(con_tag);
                if let Some(imp_reapply_con_sat_des) = imp_reapply_con_sat_des {
                    *imp_reapply_con_sat_des = imp_head;
                }
                // existing entry is positive: clash iff the new one is negated
                return self.con_sat_desc(con_sat_des).get_negation();
            }
        }
        let copy_from_additional = {
            let label_set_ref = self.reapply_con_sat_label_set(label_set);
            let main_missing = label_set_ref
                .concept_des_dep_hash
                .get(&con_tag)
                .map(|data| data.con_sat_des().is_none() && data.imp_reapply_con_sat_des().is_none())
                .unwrap_or(true);
            if main_missing && label_set_ref.has_additional_concept_des_dep_hash {
                label_set_ref
                    .additional_concept_des_dep_hash
                    .get(&con_tag)
                    .copied()
            } else {
                None
            }
        };

        let new_negation = self.con_sat_desc(con_sat_des).get_negation();
        let (inserted, existing_con_sat_des, old_head, imp_head) = {
            let label_set_ref = self.reapply_con_sat_label_set_mut(label_set);
            let data = label_set_ref
                .concept_des_dep_hash
                .entry(con_tag)
                .or_insert_with(ConceptSaturationDescriptorReapplyData::new);
            if data.con_sat_des().is_none() && data.imp_reapply_con_sat_des().is_none() {
                if let Some(prev_data) = copy_from_additional {
                    if prev_data.con_sat_des().is_some() {
                        data.set_con_sat_des(prev_data.con_sat_des());
                    }
                    if prev_data.imp_reapply_con_sat_des().is_some() {
                        data.set_imp_reapply_con_sat_des(prev_data.imp_reapply_con_sat_des());
                    }
                }
            }
            if data.con_sat_des().is_none() {
                let old_head = label_set_ref.concept_sat_des_linker;
                data.set_con_sat_des(con_sat_des);
                let imp_head = data.imp_reapply_con_sat_des();
                (
                    true,
                    ConceptSaturationDescriptorId::NONE,
                    old_head,
                    imp_head,
                )
            } else {
                (
                    false,
                    data.con_sat_des(),
                    ConceptSaturationDescriptorId::NONE,
                    data.imp_reapply_con_sat_des(),
                )
            }
        };
        let clashed = existing_con_sat_des.is_some()
            && self.con_sat_desc(existing_con_sat_des).get_negation() != new_negation;

        if inserted {
            if let Some(new_insertion) = new_insertion {
                *new_insertion = true;
            }
            let new_head = self.append_concept_saturation_descriptor_chain(con_sat_des, old_head);
            let label_set_ref = self.reapply_con_sat_label_set_mut(label_set);
            label_set_ref.concept_sat_des_linker = new_head;
            label_set_ref.concept_count += 1;
            label_set_ref.totel_count += 1;
        }
        if let Some(imp_reapply_con_sat_des) = imp_reapply_con_sat_des {
            *imp_reapply_con_sat_des = imp_head;
        }
        clashed
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::addClashedConceptSaturationDescriptorLinker`.
    pub fn sat_node_add_clashed_concept_saturation_descriptor_linker(
        &mut self,
        node: SatNodeId,
        clash_con_sat_des: ConceptSaturationDescriptorId,
    ) {
        let old_head = self.sat_node(node).clashed_con_sat_des_linker;
        let new_head = self.append_concept_saturation_descriptor_chain(clash_con_sat_des, old_head);
        self.sat_node_mut(node).clashed_con_sat_des_linker = new_head;
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::takeConceptSaturationProcessLinker`.
    pub fn sat_node_take_concept_saturation_process_linker(
        &mut self,
        node: SatNodeId,
    ) -> ConceptSaturationProcessLinkerId {
        let con_proc_linker = self.sat_node(node).get_concept_saturation_process_linker();
        if con_proc_linker.is_some() {
            let next = self.con_sat_proc_linker(con_proc_linker).get_next();
            self.sat_node_mut(node)
                .set_concept_saturation_process_linker(next);
        }
        con_proc_linker
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::addConceptSaturationProcessLinker`.
    pub fn sat_node_add_concept_saturation_process_linker(
        &mut self,
        node: SatNodeId,
        con_process_linker: ConceptSaturationProcessLinkerId,
    ) {
        let old_head = self.sat_node(node).get_concept_saturation_process_linker();
        let new_head =
            self.append_concept_saturation_process_linker_chain(con_process_linker, old_head);
        self.sat_node_mut(node)
            .set_concept_saturation_process_linker(new_head);
    }

    /// Context-threaded port of
    /// `CCriticalSaturationConceptQueue::takeNextCriticalConceptDescriptor`.
    pub fn critical_sat_concept_queue_take_next_critical_concept_descriptor(
        &mut self,
        queue: CriticalSaturationConceptQueueId,
    ) -> ConceptSaturationProcessLinkerId {
        let con_des_linker = self
            .critical_sat_concept_queue(queue)
            .get_critical_concept_descriptor_linker();
        if con_des_linker.is_some() {
            let next = self.con_sat_proc_linker(con_des_linker).get_next();
            self.critical_sat_concept_queue_mut(queue)
                .critical_con_des_linker = next;
            self.con_sat_proc_linker_mut(con_des_linker)
                .set_next(ConceptSaturationProcessLinkerId::NONE);
        }
        con_des_linker
    }

    /// Context-threaded port of
    /// `CCriticalSaturationConceptQueue::addCriticalConceptDescriptorLinker`.
    pub fn critical_sat_concept_queue_add_critical_concept_descriptor_linker(
        &mut self,
        queue: CriticalSaturationConceptQueueId,
        con_des_proc_linker: ConceptSaturationProcessLinkerId,
    ) -> CriticalSaturationConceptQueueId {
        let old_head = self
            .critical_sat_concept_queue(queue)
            .get_critical_concept_descriptor_linker();
        let new_head =
            self.append_concept_saturation_process_linker_chain(con_des_proc_linker, old_head);
        self.critical_sat_concept_queue_mut(queue)
            .critical_con_des_linker = new_head;
        queue
    }

    /// Context-threaded port of
    /// `CCriticalSaturationConceptTypeQueues::hasCriticalSaturationConceptsQueued`.
    pub fn critical_sat_concept_type_queues_has_critical_saturation_concepts_queued(
        &self,
        queues: CriticalSaturationConceptTypeQueuesId,
    ) -> bool {
        self.critical_sat_concept_type_queues(queues)
            .has_critical_saturation_concepts_queued(|queue| {
                self.critical_sat_concept_queue(queue)
                    .has_critical_concept_descriptor_linker()
            })
    }

    /// Context-threaded port of
    /// `CCriticalSaturationConceptTypeQueues::getCriticalSaturationConceptQueue`.
    pub fn critical_sat_concept_type_queues_get_critical_saturation_concept_queue(
        &mut self,
        queues: CriticalSaturationConceptTypeQueuesId,
        queue_type: CriticalSaturationConceptQueueType,
        create: bool,
    ) -> CriticalSaturationConceptQueueId {
        let index = queue_type.as_index();
        let queue = self.critical_sat_concept_type_queues(queues).queue_vec[index];
        if queue.is_none() && create {
            let indi_node = self.critical_sat_concept_type_queues(queues).indi_node;
            let queue =
                self.alloc_critical_sat_concept_queue(CriticalSaturationConceptQueue::new(INVALID));
            self.critical_sat_concept_queue_mut(queue)
                .init_critical_saturation_concept_queue(indi_node);
            self.critical_sat_concept_type_queues_mut(queues).queue_vec[index] = queue;
            return queue;
        }
        queue
    }

    arena_accessors!(
        role_sat_proc_linkers,
        RoleSaturationProcessLinker,
        RoleSaturationProcessLinkerId,
        role_sat_proc_linker,
        role_sat_proc_linker_mut,
        alloc_role_sat_proc_linker
    );
    arena_accessors!(
        backward_sat_prop_links,
        BackwardSaturationPropagationLink,
        BackwardSaturationPropagationLinkId,
        backward_sat_prop_link,
        backward_sat_prop_link_mut,
        alloc_backward_sat_prop_link
    );

    /// Port of `CBackwardSaturationPropagationLink::append(oldHead)` for arena ids.
    pub fn append_backward_saturation_propagation_link_chain(
        &mut self,
        head: BackwardSaturationPropagationLinkId,
        old_head: BackwardSaturationPropagationLinkId,
    ) -> BackwardSaturationPropagationLinkId {
        if head.is_none() {
            return old_head;
        }
        let mut tail = head;
        while self.backward_sat_prop_link(tail).get_next().is_some() {
            tail = self.backward_sat_prop_link(tail).get_next();
        }
        self.backward_sat_prop_link_mut(tail).set_next(old_head);
        head
    }

    arena_accessors!(
        backward_sat_prop_reapply_descs,
        BackwardSaturationPropagationReapplyDescriptor,
        BackwardSaturationPropagationReapplyDescriptorId,
        backward_sat_prop_reapply_desc,
        backward_sat_prop_reapply_desc_mut,
        alloc_backward_sat_prop_reapply_desc
    );
    arena_accessors!(
        role_backward_sat_prop_hashes,
        RoleBackwardSaturationPropagationHash,
        RoleBackwardSaturationPropagationHashId,
        role_backward_sat_prop_hash,
        role_backward_sat_prop_hash_mut,
        alloc_role_backward_sat_prop_hash
    );

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getRoleBackwardPropagationHash`.
    pub fn sat_node_role_backward_propagation_hash(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> RoleBackwardSaturationPropagationHashId {
        if node.is_none() {
            return RoleBackwardSaturationPropagationHashId::NONE;
        }
        if self.sat_node(node).role_back_prop_hash.is_none() && create {
            let hash = self.alloc_role_backward_sat_prop_hash(
                RoleBackwardSaturationPropagationHash::new(INVALID),
            );
            self.role_backward_sat_prop_hash_mut(hash)
                .init_role_backward_saturation_propagation_hash();
            self.sat_node_mut(node).role_back_prop_hash = hash;
        }
        self.sat_node(node).role_back_prop_hash
    }

    /// The mutation core of Konclude's
    /// `CRoleBackwardSaturationPropagationHash::addBackwardPropagationLink`.
    ///
    /// Konclude obtains one mutable `mRoleBackPropDataHash[role]` bucket, tests
    /// the current head, prepends the link, and reads the reapply linker from
    /// that same bucket. Keeping this operation on `ProcessContext` lets Rust
    /// borrow the link and hash arenas as disjoint fields and perform the same
    /// update with one role-map lookup.
    pub fn role_backward_saturation_propagation_hash_install_link(
        &mut self,
        hash: RoleBackwardSaturationPropagationHashId,
        role: RoleId,
        link: BackwardSaturationPropagationLinkId,
    ) -> (bool, BackwardSaturationPropagationReapplyDescriptorId) {
        let link_source = self
            .backward_sat_prop_links
            .get(link)
            .get_source_individual();
        let (backward_links, role_hashes) = (
            &mut self.backward_sat_prop_links,
            &mut self.role_backward_sat_prop_hashes,
        );
        let (install_link, reapply_linker) = {
            let data = role_hashes
                .get_mut_journaled(hash)
                .role_back_prop_data_hash
                .entry(role)
                .or_insert_with(RoleBackwardSaturationPropagationHashData::new);
            let old_head = data.link_linker;
            let install_link = old_head.is_none()
                || backward_links.get(old_head).get_source_individual() != link_source;
            if install_link {
                backward_links.get_mut_journaled(link).set_next(old_head);
                data.link_linker = link;
            }
            (install_link, data.reapply_linker)
        };
        if !install_link {
            // Callers construct and arena-allocate the candidate immediately
            // before this operation. A duplicate is never published, so reclaim
            // that tail slot instead of retaining millions of dead candidates.
            backward_links.pop_last_if(link);
        }
        (install_link, reapply_linker)
    }

    /// Port of the predecessor-merging flag tail of
    /// `installBackwardPropagationLink`. This deliberately runs after pending
    /// backward concepts have been reapplied, matching the C++ operation order.
    pub fn role_backward_saturation_propagation_hash_queue_predecessor_merging(
        &mut self,
        hash: RoleBackwardSaturationPropagationHashId,
        role: RoleId,
        queue_functional_processing: bool,
    ) -> bool {
        let data = self
            .role_backward_sat_prop_hashes
            .get_mut_journaled(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardSaturationPropagationHashData::new);
        if data.role_predecessor_merging_queuing_required
            && queue_functional_processing
            && !data.role_predecessor_merging_processing_queued
        {
            data.role_predecessor_merging_processing_queued = true;
            true
        } else {
            false
        }
    }

    /// Port helper for `CRoleBackwardSaturationPropagationHash::addBackwardPropagationLink`.
    pub fn sat_node_add_backward_propagation_link(
        &mut self,
        node: SatNodeId,
        role: RoleId,
        source_individual: SatNodeId,
    ) -> BackwardSaturationPropagationReapplyDescriptorId {
        let hash = self.sat_node_role_backward_propagation_hash(node, true);
        if hash.is_none() {
            return BackwardSaturationPropagationReapplyDescriptorId::NONE;
        }

        let (old_head, reapply_linker) = {
            let data = self
                .role_backward_sat_prop_hash(hash)
                .role_back_prop_data_hash
                .get(&role);
            let old_head = data
                .map(|data| data.link_linker)
                .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
            let reapply_linker = data
                .map(|data| data.reapply_linker)
                .unwrap_or(BackwardSaturationPropagationReapplyDescriptorId::NONE);
            (old_head, reapply_linker)
        };

        if old_head.is_some()
            && self
                .backward_sat_prop_link(old_head)
                .get_source_individual()
                == source_individual
        {
            return BackwardSaturationPropagationReapplyDescriptorId::NONE;
        }

        let mut link = BackwardSaturationPropagationLink::new();
        link.init_backward_propagation_link(source_individual, role)
            .set_next(old_head);
        let link = self.alloc_backward_sat_prop_link(link);
        self.role_backward_sat_prop_hash_mut(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardSaturationPropagationHashData::new)
            .link_linker = link;
        reapply_linker
    }

    /// Port helper for `CRoleBackwardSaturationPropagationHash::addSelfConnectedBackwardPropagationLink`.
    pub fn sat_node_add_self_connected_backward_propagation_link(
        &mut self,
        node: SatNodeId,
        role: RoleId,
        source_individual: SatNodeId,
    ) -> BackwardSaturationPropagationReapplyDescriptorId {
        let hash = self.sat_node_role_backward_propagation_hash(node, true);
        if hash.is_none() {
            return BackwardSaturationPropagationReapplyDescriptorId::NONE;
        }
        // Always mark both the hash and per-role `self_connected` flags.
        // An earlier non-self existential edge `(node, role, node)` (for
        // example `SubClassOf(C, exists p.C)` before `apply_self_rule` for
        // `ReflexiveObjectProperty(p)`) already sits at the head of
        // `link_linker`, causing `sat_node_add_backward_propagation_link` to
        // return early without changing the head; leaving per-role
        // `self_connected` false drops the self edge when a subclass node
        // copies this hash in `copy_role_backward_saturation_propagation_hash`.
        self.role_backward_sat_prop_hash_mut(hash).self_connected = true;
        let reapply = self.sat_node_add_backward_propagation_link(node, role, source_individual);
        self.role_backward_sat_prop_hash_mut(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardSaturationPropagationHashData::new)
            .self_connected = true;
        reapply
    }

    /// Port of `CRoleBackwardSaturationPropagationHash::copyRoleBackwardSaturationPropagationHash`.
    pub fn copy_role_backward_saturation_propagation_hash(
        &mut self,
        target_hash: RoleBackwardSaturationPropagationHashId,
        source_hash: RoleBackwardSaturationPropagationHashId,
        new_indi_node: SatNodeId,
    ) -> RoleBackwardSaturationPropagationHashId {
        if target_hash.is_none() || source_hash.is_none() {
            return target_hash;
        }

        let (self_connected, copied_data): (
            bool,
            Vec<(RoleId, RoleBackwardSaturationPropagationHashData)>,
        ) = {
            let source = self.role_backward_sat_prop_hash(source_hash);
            (
                source.self_connected,
                source
                    .role_back_prop_data_hash
                    .iter()
                    .filter(|(_, data)| data.has_reapply() || data.self_connected)
                    .map(|(role, data)| {
                        (
                            *role,
                            RoleBackwardSaturationPropagationHashData::copy_without_links(data),
                        )
                    })
                    .collect(),
            )
        };

        {
            let target = self.role_backward_sat_prop_hash_mut(target_hash);
            target.role_back_prop_data_hash = copied_data.into_iter().collect();
            target.self_connected = self_connected;
        }

        if self_connected {
            let self_connected_roles: Vec<RoleId> = self
                .role_backward_sat_prop_hash(target_hash)
                .role_back_prop_data_hash
                .iter()
                .filter_map(|(role, data)| data.self_connected.then_some(*role))
                .collect();

            for role in self_connected_roles {
                let old_head = self
                    .role_backward_sat_prop_hash(target_hash)
                    .role_back_prop_data_hash
                    .get(&role)
                    .map(|data| data.link_linker)
                    .unwrap_or(BackwardSaturationPropagationLinkId::NONE);
                let mut self_back_link = BackwardSaturationPropagationLink::new();
                self_back_link
                    .init_backward_propagation_link(new_indi_node, role)
                    .set_next(old_head);
                let self_back_link = self.alloc_backward_sat_prop_link(self_back_link);
                self.role_backward_sat_prop_hash_mut(target_hash)
                    .role_back_prop_data_hash
                    .entry(role)
                    .or_insert_with(RoleBackwardSaturationPropagationHashData::new)
                    .link_linker = self_back_link;
            }
        }

        target_hash
    }

    /// Arena-threaded port of
    /// `CIndividualSaturationProcessNode::initCopingIndividualSaturationProcessNode`.
    pub fn sat_node_init_coping_individual_saturation_process_node(
        &mut self,
        target_node: SatNodeId,
        source_node: SatNodeId,
        try_flat_label_copy: bool,
    ) {
        if target_node.is_none() || source_node.is_none() {
            return;
        }

        let source_role_back_prop_hash = self.sat_node(source_node).role_back_prop_hash;
        if source_role_back_prop_hash.is_some() {
            let target_role_back_prop_hash =
                self.sat_node_role_backward_propagation_hash(target_node, true);
            self.copy_role_backward_saturation_propagation_hash(
                target_role_back_prop_hash,
                source_role_back_prop_hash,
                target_node,
            );
        }

        if self
            .sat_node(source_node)
            .reapply_con_sat_label_set
            .is_some()
        {
            let target_label_set =
                self.sat_node_reapply_concept_saturation_label_set(target_node, true);
            let source_label_set = self.sat_node(source_node).reapply_con_sat_label_set;
            self.copy_reapply_concept_saturation_label_set(
                target_label_set,
                source_label_set,
                try_flat_label_copy,
            );
        }

        let source_successor_connected_nominal_set =
            self.sat_node_successor_connected_nominal_set_existing(source_node);
        if source_successor_connected_nominal_set.is_some() {
            let copied_set = self
                .nominal_conn_set(source_successor_connected_nominal_set)
                .clone();
            let target_successor_connected_nominal_set =
                self.sat_node_successor_connected_nominal_set(target_node, true);
            if target_successor_connected_nominal_set.is_some() {
                self.nominal_conn_set_mut(target_successor_connected_nominal_set)
                    .copy_successor_connected_nominal_set(Some(&copied_set));
            }
        }

        let (source_integrated_nominal_indi, source_nominal_indi, source_data_value_applied) = {
            let source = self.sat_node(source_node);
            (
                source.integrated_nominal_indi,
                source.nominal_indi,
                source.data_value_applied,
            )
        };
        let target_nominal_indi = self.sat_node(target_node).nominal_indi;
        let target = self.sat_node_mut(target_node);
        target.integrated_nominal_indi = source_integrated_nominal_indi;
        if source_nominal_indi.is_some() {
            target.integrated_nominal_indi = source_nominal_indi;
        }
        if target_nominal_indi.is_some() {
            target.integrated_nominal_indi = target_nominal_indi;
        }
        target.data_value_applied = source_data_value_applied;

        let source_applied_datatype_data =
            self.sat_node_ext_applied_datatype_data(source_node, false);
        if source_applied_datatype_data.is_some() {
            let applied_data_literal = self
                .sat_indi_node_datatype_data(source_applied_datatype_data)
                .get_applied_data_literal();
            let applied_datatype = self
                .sat_indi_node_datatype_data(source_applied_datatype_data)
                .get_applied_datatype();
            let target_applied_datatype_data =
                self.sat_node_ext_applied_datatype_data(target_node, true);
            if target_applied_datatype_data.is_some() {
                self.sat_indi_node_datatype_data_mut(target_applied_datatype_data)
                    .set_applied_data_literal(applied_data_literal)
                    .set_applied_datatype(applied_datatype);
            }
        }

        self.sat_node_mut(source_node)
            .add_copy_depending_individual_node_linker(NegLink {
                target: target_node,
                negated: true,
            });
    }

    /// Arena-threaded port of
    /// `CReapplyConceptSaturationLabelSet::copyReapplyConceptSaturationLabelSet`.
    pub fn copy_reapply_concept_saturation_label_set(
        &mut self,
        target_label_set: ReapplyConceptSaturationLabelSetId,
        source_label_set: ReapplyConceptSaturationLabelSetId,
        try_flat_label_copy: bool,
    ) -> ReapplyConceptSaturationLabelSetId {
        if target_label_set.is_none() || source_label_set.is_none() {
            return target_label_set;
        }

        let (source_concept_count, source_total_count, source_concept_flags, source_main_len) = {
            let source = self.reapply_con_sat_label_set(source_label_set);
            (
                source.concept_count,
                source.totel_count,
                source.concept_flags,
                source.concept_des_dep_hash.len(),
            )
        };

        if source_main_len >= saturation_label_copy_threshold()
            || (try_flat_label_copy && source_main_len > 0)
        {
            let source = self.reapply_con_sat_label_set_mut(source_label_set);
            let main = std::mem::take(&mut source.concept_des_dep_hash);
            source.additional_concept_des_dep_hash.push_layer(main);
            source.has_additional_concept_des_dep_hash = true;
        }

        let (
            source_main,
            source_additional,
            source_has_additional,
            source_concept_sat_des_linker,
            source_last_nominal_indep_con_sat_des,
        ) = {
            let source = self.reapply_con_sat_label_set(source_label_set);
            (
                source.concept_des_dep_hash.clone(),
                source.additional_concept_des_dep_hash.clone(),
                source.has_additional_concept_des_dep_hash,
                source.concept_sat_des_linker,
                source.last_nominal_indep_con_sat_des,
            )
        };
        let source_lane_set = self.reapply_con_sat_label_set(source_label_set).lane_set;
        let source_lane_done = self.reapply_con_sat_label_set(source_label_set).lane_done;

        let target = self.reapply_con_sat_label_set_mut(target_label_set);
        target.concept_count = source_concept_count;
        target.totel_count = source_total_count;
        target.concept_flags = source_concept_flags;
        target.concept_des_dep_hash = source_main;
        target.additional_concept_des_dep_hash = source_additional;
        target.has_additional_concept_des_dep_hash = source_has_additional;
        target.concept_sat_des_linker = source_concept_sat_des_linker;
        target.last_nominal_indep_con_sat_des = source_last_nominal_indep_con_sat_des;
        target.lane_set = source_lane_set;
        target.lane_done = source_lane_done;
        target_label_set
    }

    // ===================================================================
    // w6: automaton lane. The positive role-chain automaton concepts
    // (`CCAQAND` states, `CCAQALL` transitions and their `CCIMPL*`/`CCBRANCH*`
    // variants) of a saturation label are kept
    // as one hash-consed set (`ReapplyConceptSaturationLabelSet::lane_set`)
    // instead of one hash entry and one descriptor each. Every reader of a
    // label goes through the functions below, which present the union of the
    // hash and the set.
    // ===================================================================

    /// Operator of a role-chain automaton state: a conjunction (AND rule). The
    /// `IMPL`/`BRANCH` variants are what triggered absorption makes of it; the
    /// saturation treats all three alike.
    #[inline]
    pub fn sat_lane_and_code(code: Cint64) -> bool {
        use super::super::model::op::{CCAQAND, CCBRANCHAQAND, CCIMPLAQAND};
        matches!(code, CCAQAND | CCIMPLAQAND | CCBRANCHAQAND)
    }

    /// Operator of a role-chain automaton transition: a universal restriction
    /// (ALL rule), with the same variants.
    #[inline]
    pub fn sat_lane_all_code(code: Cint64) -> bool {
        use super::super::model::op::{CCAQALL, CCBRANCHAQALL, CCIMPLAQALL};
        matches!(code, CCAQALL | CCIMPLAQALL | CCBRANCHAQALL)
    }

    /// The family of the lane: tag and concept of every positive role-chain
    /// automaton concept (state or transition, see above) of the ontology. `None` when a tag is outside the id range of the sets or two
    /// family concepts share a tag (the lane then stays off).
    pub fn sat_lane_family(
        onto: &super::super::model::ontology::OntologyArenas,
    ) -> Option<Vec<(usize, ConceptId)>> {
        let mut family: Vec<(usize, ConceptId)> = Vec::new();
        for index in 0..onto.concept_count() {
            let concept_id = ConceptId::new(index);
            let concept = onto.concept(concept_id);
            let code = concept.get_operator_code();
            if !Self::sat_lane_and_code(code) && !Self::sat_lane_all_code(code) {
                continue;
            }
            let tag = concept.get_concept_tag();
            if tag < 0 || tag >= (1 << 30) {
                return None;
            }
            family.push((tag as usize, concept_id));
        }
        family.sort_unstable_by_key(|item| item.0);
        if family.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        Some(family)
    }

    /// Switches the lane on for this context (once per saturation state).
    /// `mode` 0 leaves it off.
    pub fn sat_lane_init(&mut self, family: &[(usize, ConceptId)], mode: u8) {
        // (not inside a branch epoch: the shared descriptors must not be
        // rolled back while the lane stays on)
        if mode == 0 || self.sat_lane.mode != 0 || family.is_empty() || self.branch_epoch_depth != 0
        {
            return;
        }
        let max_tag = family[family.len() - 1].0;
        let mut desc_by_tag = vec![ConceptSaturationDescriptorId::NONE; max_tag + 1];
        for &(tag, concept_id) in family {
            let mut descriptor = ConceptSaturationDescriptor::new();
            descriptor.init_concept_saturation_descriptor(concept_id, false);
            desc_by_tag[tag] = self.alloc_con_sat_desc(descriptor);
        }
        // Labels filled before the lane was switched on keep their family
        // concepts in the hashes: those tags take the ordinary path.
        let mut hash_seen = vec![false; max_tag + 1];
        let mut any_hash_seen = false;
        for label in self.reapply_con_sat_label_sets.iter() {
            let mut note = |tag: Cint64| {
                if tag >= 0 && (tag as usize) <= max_tag && desc_by_tag[tag as usize].is_some() {
                    hash_seen[tag as usize] = true;
                    any_hash_seen = true;
                }
            };
            for (&tag, _) in &label.concept_des_dep_hash {
                note(tag);
            }
            if label.has_additional_concept_des_dep_hash {
                for (&tag, _) in label.additional_concept_des_dep_hash.iter() {
                    note(tag);
                }
            }
        }
        self.sat_lane.hash_seen = hash_seen;
        self.sat_lane.any_hash_seen = any_hash_seen;
        self.sat_lane.desc_by_tag = desc_by_tag;
        self.sat_lane.mode = mode;
    }

    /// Lane mode 3: the tables of `SatLane` that say what a state or a
    /// transition adds. Call right after `sat_lane_init`.
    pub fn sat_lane_init_steps(
        &mut self,
        onto: &super::super::model::ontology::OntologyArenas,
        family: &[(usize, ConceptId)],
    ) {
        use super::super::model::concept_process::ConceptProcessDataId;
        if self.sat_lane.mode < 3 || family.is_empty() {
            return;
        }
        let size = self.sat_lane.desc_by_tag.len();
        let mut marker = ConceptSaturationDescriptor::new();
        marker.init_concept_saturation_descriptor(family[0].1, false);
        self.sat_lane.marker = Some(self.alloc_con_sat_desc(marker));
        let lane = &mut self.sat_lane;
        for tag in 0..size {
            if lane.hash_seen[tag] {
                lane.hash_seen_set = lane.sets.insert(lane.hash_seen_set, tag as u32);
            }
        }
        // operand -> its set id: the tag of a positive family concept, or an
        // id of `other_ops`
        let mut other_id: HashMap<(ConceptId, bool), u32> = HashMap::default();
        let mut operand_ids: Vec<Vec<u32>> = vec![Vec::new(); size];
        let mut is_state = vec![false; size];
        let mut group_index: HashMap<SatLaneGroup, u32> = HashMap::default();
        lane.group_of = vec![0; size];
        for &(tag, concept_id) in family {
            let concept = onto.concept(concept_id);
            for link in concept.get_operand_list() {
                if link.target.is_none() {
                    continue;
                }
                let operand = onto.concept(link.target);
                let operand_tag = operand.get_concept_tag();
                let code = operand.get_operator_code();
                let in_family = !link.negated
                    && (Self::sat_lane_and_code(code) || Self::sat_lane_all_code(code))
                    && lane.family_desc(operand_tag).is_some();
                let id = if in_family {
                    operand_tag as u32
                } else {
                    *other_id.entry((link.target, link.negated)).or_insert_with(|| {
                        lane.other_ops.push(*link);
                        SAT_LANE_OTHER + (lane.other_ops.len() - 1) as u32
                    })
                };
                operand_ids[tag].push(id);
            }
            if Self::sat_lane_and_code(concept.get_operator_code()) {
                is_state[tag] = true;
                continue;
            }
            // the classification of `apply_all_rule`
            let role = concept.get_role();
            let is_data_role = onto.role(role).is_data_role();
            let has_data = concept.has_concept_data();
            let into_creation = has_data
                && onto
                    .concept_process_data(ConceptProcessDataId::new(concept.get_concept_data()))
                    .propagation_into_creation_direction;
            let critical = is_data_role || into_creation;
            let group = SatLaneGroup {
                role,
                critical,
                unregistered: has_data && !critical && onto.role(role).get_role_data().is_none(),
            };
            let index = *group_index.entry(group).or_insert_with(|| {
                lane.groups.push(group);
                lane.groups.len() as u32
            });
            lane.group_of[tag] = index;
        }
        lane.closed = vec![0; size];
        lane.image_of = vec![0; size];
        for &(tag, _) in family {
            // everything reachable through states; a state whose closure is
            // known contributes it without being walked
            let mut seen: HashSet<u32> = HashSet::default();
            let mut stack = vec![tag as u32];
            let mut known = 0u32;
            while let Some(id) = stack.pop() {
                if !seen.insert(id) || id >= SAT_LANE_OTHER || !is_state[id as usize] {
                    continue;
                }
                if lane.closed[id as usize] != 0 {
                    known = lane.sets.union(known, lane.closed[id as usize]);
                    continue;
                }
                stack.extend(operand_ids[id as usize].iter().copied());
            }
            let mut ids: Vec<u32> = seen.into_iter().collect();
            let walked = lane.sets.from_ids(&mut ids);
            lane.closed[tag] = lane.sets.union(known, walked);
        }
        for &(tag, _) in family {
            if is_state[tag] {
                continue;
            }
            let mut image = 0u32;
            for &id in &operand_ids[tag] {
                let part = if id >= SAT_LANE_OTHER {
                    lane.sets.insert(0, id)
                } else {
                    lane.closed[id as usize]
                };
                image = lane.sets.union(image, part);
            }
            lane.image_of[tag] = image;
        }
        lane.extra_roots.extend(lane.closed.iter().copied().filter(|set| *set != 0));
        lane.extra_roots.extend(lane.image_of.iter().copied().filter(|set| *set != 0));
        lane.extra_roots.sort_unstable();
        lane.extra_roots.dedup();
        lane.live_after_collection = lane.sets.live_nodes();
    }

    /// Lane mode 3: union of the images of the transitions in `set`, split
    /// into family concepts and other operands.
    pub fn sat_lane_image(&mut self, set: u32) -> (u32, Vec<NegLink<ConceptId>>) {
        let lane = &mut self.sat_lane;
        let image = lane.sets.image_of_table(set, &lane.image_of);
        self.sat_lane_split(image)
    }

    /// Splits a set of `closed`/`image_of` into its family part and the
    /// operands behind its other ids.
    pub fn sat_lane_split(&self, set: u32) -> (u32, Vec<NegLink<ConceptId>>) {
        let (family, other) = self.sat_lane.sets.split_high(set);
        let mut ids = Vec::new();
        self.sat_lane.sets.members(other, &mut ids);
        let operands = ids
            .into_iter()
            .map(|id| self.sat_lane.other_ops[(id - SAT_LANE_OTHER) as usize])
            .collect();
        (family, operands)
    }

    /// The transitions of a set by group.
    pub fn sat_lane_groups(&mut self, set: u32) -> Vec<(SatLaneGroup, u32)> {
        let lane = &mut self.sat_lane;
        let groups = lane.sets.groups(set, &lane.group_of);
        groups
            .iter()
            .map(|&(index, part)| (lane.groups[index as usize - 1], part))
            .collect()
    }

    /// Lane mode 3: the members of the family set `set` that the label does
    /// not hold as positive concepts (in its automaton set or its hash).
    pub fn sat_lane_missing(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        set: u32,
    ) -> u32 {
        let now = self.reapply_con_sat_label_set(label_set).lane_set;
        let mut missing = self.sat_lane.sets.difference(set, now);
        if missing == 0 || !self.sat_lane.any_hash_seen {
            return missing;
        }
        let clean = self.sat_lane.sets.difference(missing, self.sat_lane.hash_seen_set);
        if clean == missing {
            return missing;
        }
        let suspects = self.sat_lane.sets.difference(missing, clean);
        let mut tags = Vec::new();
        self.sat_lane.sets.members(suspects, &mut tags);
        for tag in tags {
            if self.sat_label_has_concept_by_tag(label_set, tag as Cint64, false) {
                let single = self.sat_lane.sets.insert(0, tag);
                missing = self.sat_lane.sets.difference(missing, single);
            }
        }
        missing
    }

    /// Lane mode 3: adds the family set `set` to the label. Returns the newly
    /// added members, whether the node has to be queued for a lane step, and
    /// the tags that must take the ordinary insertion because the label's
    /// hash holds an entry of them.
    pub fn sat_label_lane_insert_set(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        set: u32,
    ) -> (u32, bool, Vec<u32>) {
        let (old, done) = {
            let label = self.reapply_con_sat_label_set(label_set);
            (label.lane_set, label.lane_done)
        };
        let mut added = self.sat_lane.sets.difference(set, old);
        let mut ordinary = Vec::new();
        if added == 0 {
            return (0, false, ordinary);
        }
        if self.sat_lane.any_hash_seen {
            let clean = self.sat_lane.sets.difference(added, self.sat_lane.hash_seen_set);
            if clean != added {
                let suspects = self.sat_lane.sets.difference(added, clean);
                let mut tags = Vec::new();
                self.sat_lane.sets.members(suspects, &mut tags);
                for tag in tags {
                    if self
                        .reapply_con_sat_label_set(label_set)
                        .contains_concept_or_reaplly_queue_in_hash(tag as Cint64)
                    {
                        let single = self.sat_lane.sets.insert(0, tag);
                        added = self.sat_lane.sets.difference(added, single);
                        ordinary.push(tag);
                    }
                }
                if added == 0 {
                    return (0, false, ordinary);
                }
            }
        }
        let new = self.sat_lane.sets.union(old, added);
        let count = self.sat_lane.sets.size(added);
        self.sat_lane.inserts += count;
        let label = self.reapply_con_sat_label_set_mut(label_set);
        label.lane_set = new;
        label.concept_count += count as Cint64;
        label.totel_count += count as Cint64;
        (added, old == done, ordinary)
    }

    /// Lane mode 3: the unprocessed part of the label's automaton set, now
    /// recorded as processed.
    pub fn sat_label_lane_take_pending(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
    ) -> u32 {
        let (now, done) = {
            let label = self.reapply_con_sat_label_set(label_set);
            (label.lane_set, label.lane_done)
        };
        if now == done {
            return 0;
        }
        self.reapply_con_sat_label_set_mut(label_set).lane_done = now;
        self.sat_lane.sets.difference(now, done)
    }

    /// Whether `con_tag` is in the automaton set of the label.
    #[inline]
    pub fn sat_label_lane_contains(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
    ) -> bool {
        if self.sat_lane.mode == 0 || self.sat_lane.family_desc(con_tag).is_none() {
            return false;
        }
        let set = self.reapply_con_sat_label_set(label_set).lane_set;
        set != 0 && self.sat_lane.sets.contains(set, con_tag as u32)
    }

    /// Adds the positive concept `con_tag` to the automaton set of the label.
    pub fn sat_label_lane_insert(
        &mut self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
        concept: ConceptId,
    ) -> SatLaneInsert {
        if self.sat_lane.mode == 0 {
            return SatLaneInsert::Ordinary;
        }
        let interned = self.sat_lane.family_desc(con_tag);
        if interned.is_none() || self.con_sat_desc(interned).get_concept() != concept {
            return SatLaneInsert::Ordinary;
        }
        if self.sat_lane.hash_seen[con_tag as usize]
            && self
                .reapply_con_sat_label_set(label_set)
                .contains_concept_or_reaplly_queue_in_hash(con_tag)
        {
            // an entry of this tag (other polarity, or a waiting implication)
            // sits in the hash: the ordinary insertion deals with it
            return SatLaneInsert::Ordinary;
        }
        let old = self.reapply_con_sat_label_set(label_set).lane_set;
        let new = self.sat_lane.sets.insert(old, con_tag as u32);
        if new == old {
            return SatLaneInsert::Present;
        }
        self.sat_lane.inserts += 1;
        let label = self.reapply_con_sat_label_set_mut(label_set);
        label.lane_set = new;
        label.concept_count += 1;
        label.totel_count += 1;
        SatLaneInsert::Inserted(interned)
    }

    /// Lane-aware `getConceptSaturationDescriptor(tag, ...)`.
    pub fn sat_label_get_concept_saturation_descriptor_by_tag(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
        con_sat_des: &mut ConceptSaturationDescriptorId,
        imp_reapply_con_sat_des: &mut ImplicationReapplyConceptSaturationDescriptorId,
    ) -> bool {
        let label = self.reapply_con_sat_label_set(label_set);
        if label.get_concept_saturation_descriptor_by_tag_in_hash(
            con_tag,
            con_sat_des,
            imp_reapply_con_sat_des,
        ) {
            return true;
        }
        if self.sat_label_lane_contains(label_set, con_tag) {
            *con_sat_des = self.sat_lane.family_desc(con_tag);
            *imp_reapply_con_sat_des = if self.sat_lane.any_hash_seen {
                label.implication_reapply_head_in_hash(con_tag)
            } else {
                ImplicationReapplyConceptSaturationDescriptorId::NONE
            };
            return true;
        }
        false
    }

    /// Lane-aware `getConceptDescriptorAndReapplyQueue(tag, ...)`.
    pub fn sat_label_get_concept_descriptor_and_reapply_queue_by_tag(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
        con_sat_des: &mut ConceptSaturationDescriptorId,
        imp_reapply_con_sat_des: &mut ImplicationReapplyConceptSaturationDescriptorId,
    ) -> bool {
        let found = self
            .reapply_con_sat_label_set(label_set)
            .get_concept_descriptor_and_reapply_queue_by_tag_in_hash(
                con_tag,
                con_sat_des,
                imp_reapply_con_sat_des,
            );
        if con_sat_des.is_none() && self.sat_label_lane_contains(label_set, con_tag) {
            *con_sat_des = self.sat_lane.family_desc(con_tag);
            return true;
        }
        found
    }

    /// Lane-aware `containsConceptOrReapllyQueue(tag)`.
    pub fn sat_label_contains_concept_or_reaplly_queue(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
    ) -> bool {
        self.reapply_con_sat_label_set(label_set)
            .contains_concept_or_reaplly_queue_in_hash(con_tag)
            || self.sat_label_lane_contains(label_set, con_tag)
    }

    /// Lane-aware `hasConcept(tag, negated)`.
    pub fn sat_label_has_concept_by_tag(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        con_tag: Cint64,
        negated: bool,
    ) -> bool {
        let mut con_sat_des = ConceptSaturationDescriptorId::NONE;
        let mut imp_reapply = ImplicationReapplyConceptSaturationDescriptorId::NONE;
        if !self.sat_label_get_concept_saturation_descriptor_by_tag(
            label_set,
            con_tag,
            &mut con_sat_des,
            &mut imp_reapply,
        ) {
            return false;
        }
        con_sat_des.is_some()
            && con_sat_des.index() < self.con_sat_descs.len()
            && self.con_sat_descs.get(con_sat_des).get_negation() == negated
    }

    /// Tags of the automaton set of a label, ascending. Empty when the lane
    /// is off.
    pub fn sat_label_lane_tags(&self, label_set: ReapplyConceptSaturationLabelSetId) -> Vec<u32> {
        let mut tags = Vec::new();
        if self.sat_lane.mode == 0 || label_set.is_none() {
            return tags;
        }
        let set = self.reapply_con_sat_label_set(label_set).lane_set;
        if set != 0 {
            self.sat_lane.sets.members(set, &mut tags);
        }
        tags
    }

    /// The automaton part of a label as descriptors (ascending tag). These
    /// descriptors are shared by all labels: only `get_concept` and
    /// `get_negation` (always `false`) mean anything, `next` is never set.
    pub fn sat_label_lane_descriptors(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
    ) -> Vec<ConceptSaturationDescriptorId> {
        self.sat_label_lane_tags(label_set)
            .into_iter()
            .map(|tag| self.sat_lane.desc_by_tag[tag as usize])
            .collect()
    }

    /// Every concept descriptor of a label: the automaton part (descending
    /// tag), then the descriptor chain from its head (newest first) up to, not
    /// including, `stop` (`NONE` = the whole chain). The order matters for the
    /// speed of the tableau that replays the label, not for its result: with
    /// the automaton part last, some subjects of aism ran into the read-off
    /// time limit.
    pub fn sat_label_descriptors_until(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        stop: ConceptSaturationDescriptorId,
    ) -> Vec<ConceptSaturationDescriptorId> {
        if label_set.is_none() {
            return Vec::new();
        }
        let mut descriptors = self.sat_label_lane_descriptors(label_set);
        descriptors.reverse();
        let mut descriptor = self
            .reapply_con_sat_label_set(label_set)
            .get_concept_saturation_description_linker();
        while descriptor.is_some() && descriptor != stop {
            descriptors.push(descriptor);
            descriptor = self.con_sat_desc(descriptor).get_next_concept_desciptor();
        }
        descriptors
    }

    /// The shared descriptors of the members of set `now` that are not in
    /// set `before` (ascending tag).
    pub fn sat_lane_new_descriptors(
        &mut self,
        now: u32,
        before: u32,
    ) -> Vec<ConceptSaturationDescriptorId> {
        let mut tags = Vec::new();
        if self.sat_lane.mode == 0 {
            return tags.into_iter().map(|_: u32| ConceptSaturationDescriptorId::NONE).collect();
        }
        let new = self.sat_lane.sets.difference(now, before);
        self.sat_lane.sets.members(new, &mut tags);
        tags.into_iter()
            .map(|tag| self.sat_lane.desc_by_tag[tag as usize])
            .collect()
    }

    /// The shared descriptors of the members of a set (ascending tag).
    pub fn sat_lane_set_descriptors(&self, set: u32) -> Vec<ConceptSaturationDescriptorId> {
        let mut tags = Vec::new();
        if set != 0 {
            self.sat_lane.sets.members(set, &mut tags);
        }
        tags.into_iter()
            .map(|tag| self.sat_lane.desc_by_tag[tag as usize])
            .collect()
    }

    /// Lane mode 2: records the transition `con_des` (a shared descriptor of
    /// the lane) in the re-apply set of `role`. `false` when the ordinary
    /// re-apply chain has to be used.
    pub fn sat_lane_add_reapply(
        &mut self,
        hash: RoleBackwardSaturationPropagationHashId,
        role: RoleId,
        con_des: ConceptSaturationDescriptorId,
        con_tag: Cint64,
    ) -> bool {
        if self.sat_lane.mode < 2 || self.sat_lane.family_desc(con_tag) != con_des {
            return false;
        }
        let old = self
            .role_backward_sat_prop_hash(hash)
            .role_back_prop_data_hash
            .get(&role)
            .map_or(0, |data| data.reapply_set);
        let new = self.sat_lane.sets.insert(old, con_tag as u32);
        if new == old {
            return true;
        }
        self.role_backward_sat_prop_hash_mut(hash)
            .role_back_prop_data_hash
            .entry(role)
            .or_insert_with(RoleBackwardSaturationPropagationHashData::new)
            .reapply_set = new;
        true
    }

    /// Every universal restriction waiting in a (node, role) entry: the
    /// re-apply chain (newest first), then the shared set (ascending tag).
    pub fn sat_reapply_descriptors<'a>(
        &'a self,
        data: &RoleBackwardSaturationPropagationHashData,
    ) -> impl Iterator<Item = ConceptSaturationDescriptorId> + 'a {
        let mut linker = data.reapply_linker;
        std::iter::from_fn(move || {
            if linker.is_none() {
                return None;
            }
            let descriptor = self.backward_sat_prop_reapply_desc(linker);
            linker = descriptor.get_next();
            Some(descriptor.get_reapply_concept_saturation_descriptor())
        })
        .chain(
            std::iter::once(data.reapply_set)
                .flat_map(move |set| self.sat_lane_set_descriptors(set)),
        )
    }

    /// Hash-style entries (`tag -> descriptor`) of the automaton part of a
    /// label, for readers that iterate the label hashes directly.
    pub fn sat_label_lane_hash_entries(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
    ) -> Vec<(Cint64, ConceptSaturationDescriptorReapplyData)> {
        self.sat_label_lane_tags(label_set)
            .into_iter()
            .map(|tag| {
                (
                    tag as Cint64,
                    ConceptSaturationDescriptorReapplyData::of(self.sat_lane.desc_by_tag[tag as usize], ImplicationReapplyConceptSaturationDescriptorId::NONE),
                )
            })
            .collect()
    }

    /// Lane-aware `getIterator(iterateConSatDes, iterateReapplies)`.
    pub fn sat_label_get_iterator(
        &self,
        label_set: ReapplyConceptSaturationLabelSetId,
        iterate_con_sat_des: bool,
        iterate_reapplies: bool,
    ) -> ReapplyConceptSaturationLabelSetIterator {
        let label = self.reapply_con_sat_label_set(label_set);
        let mut entries = label.iterator_entries_in_hash();
        let lane = self.sat_label_lane_hash_entries(label_set);
        if !lane.is_empty() {
            let mut position: HashMap<Cint64, usize> = HashMap::default();
            if self.sat_lane.any_hash_seen {
                for (index, entry) in entries.iter().enumerate() {
                    position.insert(entry.key, index);
                }
            }
            for (tag, data) in lane {
                if let Some(&index) = position.get(&tag) {
                    // a waiting implication of this tag sits in the hash
                    if entries[index].data.con_sat_des().is_none() {
                        entries[index].data.set_con_sat_des(data.con_sat_des());
                    }
                } else {
                    entries.push(ReapplyConceptSaturationLabelSetIteratorEntry { key: tag, data });
                }
            }
            entries.sort_by_key(|entry| entry.key);
        }
        ReapplyConceptSaturationLabelSetIterator::new(entries, iterate_con_sat_des, iterate_reapplies)
    }

    /// Releases the sets no label refers to. Only between rule applications
    /// and outside branch epochs (saved label versions are not visited).
    pub fn sat_lane_collect_garbage(&mut self) -> bool {
        if self.sat_lane.mode == 0 || self.branch_epoch_depth != 0 {
            return false;
        }
        let mut roots: Vec<u32> = self
            .reapply_con_sat_label_sets
            .iter()
            .map(|label| label.lane_set)
            .filter(|set| *set != 0)
            .collect();
        roots.extend(self.sat_lane.extra_roots.iter().copied());
        roots.extend(
            self.linked_role_sat_succ_hashes
                .iter()
                .map(|hash| hash.last_examined_lane_set)
                .filter(|set| *set != 0),
        );
        roots.extend(
            self.sat_disjunct_extraction_linkers
                .iter()
                .map(|linker| linker.last_examined_lane_set)
                .filter(|set| *set != 0),
        );
        if self.sat_lane.mode >= 2 {
            for hash in self.role_backward_sat_prop_hashes.iter() {
                roots.extend(
                    hash.role_back_prop_data_hash
                        .values()
                        .map(|data| data.reapply_set)
                        .filter(|set| *set != 0),
                );
            }
            roots.extend(
                self.sat_succ_ext_datas
                    .iter()
                    .map(|data| data.last_examined_reapply_set)
                    .filter(|set| *set != 0),
            );
        }
        if self.sat_lane.mode >= 3 {
            roots.push(self.sat_lane.hash_seen_set);
            roots.extend(self.reapply_con_sat_label_sets.iter().map(|label| label.lane_done));
            roots.extend(
                self.critical_sat_concept_type_queues
                    .iter()
                    .flat_map(|queues| [queues.forall_lane, queues.forall_lane_tested]),
            );
            roots.extend(self.sat_successor_concept_extension_maps.iter().map(|map| map.lane_set));
            for hash in self.sat_indi_node_ext_resolve_hashes.iter() {
                if let Some(children) = &hash.lane_resolve_hash {
                    roots.extend(children.keys().copied());
                }
            }
        }
        roots.sort_unstable();
        roots.dedup();
        self.sat_lane.sets.collect_garbage(&mut roots.into_iter());
        self.sat_lane.live_after_collection = self.sat_lane.sets.live_nodes();
        true
    }

    /// Order-independent fingerprint of the logical label contents (the
    /// concept and polarity of every entry, whether it sits in a hash, an
    /// inherited layer or the automaton set), once keyed by node index and
    /// once keyed by the node's root concept. Diagnostic (`KM_SAT_W6_FP`).
    pub fn w6_label_fingerprint(
        &self,
        onto: &super::super::model::ontology::OntologyArenas,
    ) -> String {
        #[inline]
        fn mix(mut value: u64) -> u64 {
            value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
            value ^ (value >> 31)
        }
        let (mut all_xor, mut all_sum, mut all_count) = (0u64, 0u64, 0u64);
        let (mut root_xor, mut root_sum, mut root_count, mut root_nodes) = (0u64, 0u64, 0u64, 0u64);
        let (mut real_count, mut lane_count) = (0u64, 0u64);
        let mut seen: HashSet<Cint64> = HashSet::default();
        // multiset of label contents, independent of node numbering
        let mut labels_sum = 0u64;
        // the same over nodes without a clash, and the set of clashed roots
        let (mut open_labels_sum, mut open_root_sum, mut clashed_root_sum) = (0u64, 0u64, 0u64);
        let (mut clashed_nodes, mut clashed_roots) = (0u64, 0u64);
        for (index, node) in self.sat_nodes.iter().enumerate() {
            let (mut label_sum, mut label_len) = (0u64, 0u64);
            let clashed = node.direct_status_flags.has_clashed_flag()
                || node.indirect_status_flags.has_clashed_flag();
            let label_id = node.reapply_con_sat_label_set;
            if label_id.is_none() || label_id.index() >= self.reapply_con_sat_label_sets.len() {
                continue;
            }
            let reference = node.get_saturation_concept_reference_linking();
            let root = if reference.is_some() && !node.has_copy_individual_node() {
                let root_concept = self
                    .extended_con_ref_linking_data(reference)
                    .get_saturation_concept();
                if root_concept.is_some() {
                    root_nodes += 1;
                    Some(onto.concept(root_concept).get_concept_tag() as u64)
                } else {
                    None
                }
            } else {
                None
            };
            let label = self.reapply_con_sat_label_sets.get(label_id);
            seen.clear();
            let mut items: Vec<(u64, bool)> = Vec::new();
            {
                let mut visit = |tag: Cint64, data: ConceptSaturationDescriptorReapplyData| {
                    if !seen.insert(tag) {
                        return;
                    }
                    if data.con_sat_des().is_none()
                        || data.con_sat_des().index() >= self.con_sat_descs.len()
                    {
                        return;
                    }
                    let descriptor = self.con_sat_descs.get(data.con_sat_des());
                    if descriptor.get_concept().is_none() {
                        return;
                    }
                    items.push((descriptor.get_concept().raw as u64, descriptor.get_negation()));
                };
                // main entries shadow inherited ones; layers are visited newest first
                for (&tag, &data) in &label.concept_des_dep_hash {
                    visit(tag, data);
                }
                if label.has_additional_concept_des_dep_hash {
                    for (&tag, &data) in label.additional_concept_des_dep_hash.iter() {
                        visit(tag, data);
                    }
                }
            }
            for (tag, data) in self.sat_label_lane_hash_entries(label_id) {
                if seen.contains(&tag) {
                    // also counted from the hash: would be a defect
                    lane_count += 1 << 40;
                }
                let descriptor = self.con_sat_descs.get(data.con_sat_des());
                items.push((descriptor.get_concept().raw as u64, false));
            }
            for (concept, negated) in items {
                let code = onto.concept(ConceptId::new(concept as Cint64)).get_operator_code();
                let family =
                    (Self::sat_lane_and_code(code) || Self::sat_lane_all_code(code)) && !negated;
                if family {
                    lane_count += 1;
                } else {
                    real_count += 1;
                }
                let entry = mix(concept).rotate_left(29) ^ mix(u64::from(negated)).rotate_left(47);
                label_sum = label_sum.wrapping_add(mix(entry));
                label_len += 1;
                let item = mix(index as u64) ^ entry;
                all_xor ^= item;
                all_sum = all_sum.wrapping_add(item);
                all_count += 1;
                if let Some(root) = root {
                    let item = mix(root ^ 0x5bd1e995) ^ entry;
                    root_xor ^= mix(item);
                    root_sum = root_sum.wrapping_add(mix(item));
                    root_count += 1;
                    if !clashed {
                        open_root_sum = open_root_sum.wrapping_add(mix(item));
                    }
                }
            }
            labels_sum = labels_sum.wrapping_add(mix(label_sum ^ mix(label_len)));
            if clashed {
                clashed_nodes += 1;
                if let Some(root) = root {
                    clashed_roots += 1;
                    clashed_root_sum = clashed_root_sum.wrapping_add(mix(root ^ 0x7f4a7c15));
                }
            } else {
                open_labels_sum = open_labels_sum.wrapping_add(mix(label_sum ^ mix(label_len)));
            }
        }
        format!(
            "nodes={} entries={} other-entries={} family-entries={} all={:016x}/{:016x} root-nodes={} root-entries={} root={:016x}/{:016x} labels={:016x} clashed-nodes={} clashed-roots={}/{:016x} open-root={:016x} open-labels={:016x}",
            self.sat_nodes.len(),
            all_count,
            real_count,
            lane_count,
            all_xor,
            all_sum,
            root_nodes,
            root_count,
            root_xor,
            root_sum,
            labels_sum,
            clashed_nodes,
            clashed_roots,
            clashed_root_sum,
            open_root_sum,
            open_labels_sum,
        )
    }

    /// Diagnostic counters of the lane.
    /// Diagnostic (`KM_SAT_W6_FP`): how many (node, role) entries of the
    /// backward propagation hashes hold universal re-apply descriptors, split
    /// by whether a backward link over the role exists. Chain steps count
    /// shared tails once per hash that reaches them.
    pub fn w6_backprop_census(&self) -> String {
        let (mut linked_roles, mut unlinked_roles) = (0u64, 0u64);
        let (mut linked_steps, mut unlinked_steps) = (0u64, 0u64);
        for hash in self.role_backward_sat_prop_hashes.iter() {
            for data in hash.role_back_prop_data_hash.values() {
                let mut steps = 0u64;
                let mut it = data.reapply_linker;
                while it.is_some() {
                    steps += 1;
                    it = self.backward_sat_prop_reapply_desc(it).get_next();
                }
                if data.link_linker.is_some() {
                    linked_roles += 1;
                    linked_steps += steps;
                } else {
                    unlinked_roles += 1;
                    unlinked_steps += steps;
                }
            }
        }
        format!(
            "backprop-roles-linked={} reapply-steps-linked={} backprop-roles-unlinked={} reapply-steps-unlinked={}",
            linked_roles, linked_steps, unlinked_roles, unlinked_steps
        )
    }

    pub fn w6_lane_report(&self) -> String {
        format!(
            "mode={} steps={} inserts={} set-nodes-live={} set-nodes-created={} collections={} set-bytes={} hash-seen={}",
            self.sat_lane.mode,
            self.sat_lane.steps,
            self.sat_lane.inserts,
            self.sat_lane.sets.live_nodes(),
            self.sat_lane.sets.created,
            self.sat_lane.sets.collections,
            self.sat_lane.sets.storage_bytes(),
            self.sat_lane.any_hash_seen,
        )
    }

    /// Collects all `CBackwardSaturationPropagationLink::getSourceIndividual`
    /// targets for the node's role-backward propagation hash.
    pub fn sat_node_role_backward_source_individuals(&self, node: SatNodeId) -> Vec<SatNodeId> {
        if node.is_none() {
            return Vec::new();
        }
        let hash = self.sat_node(node).role_back_prop_hash;
        if hash.is_none() {
            return Vec::new();
        }

        let role_hash = &self
            .role_backward_sat_prop_hash(hash)
            .role_back_prop_data_hash;
        let mut roles: Vec<RoleId> = role_hash.keys().copied().collect();
        // Konclude's CPROCESSHASH traversal order is not a semantic contract.
        // Rust's process-random HashMap order must not become a saturation
        // schedule input, however: these sources feed four rule queues and an
        // incomplete intermediate schedule can otherwise vary by process.
        roles.sort_unstable_by_key(|role| role.index());

        let mut out = Vec::new();
        for role in roles {
            let data = &role_hash[&role];
            let mut link = data.link_linker;
            while link.is_some() {
                let link_ref = self.backward_sat_prop_link(link);
                let source = link_ref.get_source_individual();
                if source.is_some() {
                    out.push(source);
                }
                link = link_ref.get_next();
            }
        }
        // Link chains are prepend-ordered, which depends on the order in which
        // predecessor discoveries happened. Canonicalising the final source
        // sequence preserves multiplicity and the complete rule-input set.
        out.sort_unstable_by_key(|source| source.index());
        out
    }
    arena_accessors!(
        sat_succ_datas,
        SaturationSuccessorData,
        SaturationSuccessorDataId,
        sat_succ_data,
        sat_succ_data_mut,
        alloc_sat_succ_data
    );
    /// Port-facing saturation successor-data arena size.
    #[inline]
    pub fn sat_succ_data_count(&self) -> usize {
        self.sat_succ_datas.len()
    }
    arena_accessors!(
        sat_succ_ext_datas,
        SaturationSuccessorExtensionData,
        SaturationSuccessorExtensionDataId,
        sat_succ_ext_data,
        sat_succ_ext_data_mut,
        alloc_sat_succ_ext_data
    );
    /// Port-facing saturation successor-extension-data arena size.
    #[inline]
    pub fn sat_succ_ext_data_count(&self) -> usize {
        self.sat_succ_ext_datas.len()
    }
    arena_accessors!(
        indi_sat_succ_link_data_linkers,
        IndividualSaturationSuccessorLinkDataLinker,
        IndividualSaturationSuccessorLinkDataLinkerId,
        indi_sat_succ_link_data_linker,
        indi_sat_succ_link_data_linker_mut,
        alloc_indi_sat_succ_link_data_linker
    );
    /// Port-facing individual saturation successor-link-data linker arena size.
    #[inline]
    pub fn indi_sat_succ_link_data_linker_count(&self) -> usize {
        self.indi_sat_succ_link_data_linkers.len()
    }
    arena_accessors!(
        linked_role_sat_succ_datas,
        LinkedRoleSaturationSuccessorData,
        LinkedRoleSaturationSuccessorDataId,
        linked_role_sat_succ_data,
        linked_role_sat_succ_data_mut,
        alloc_linked_role_sat_succ_data
    );
    /// Port-facing linked-role saturation successor-data arena size.
    #[inline]
    pub fn linked_role_sat_succ_data_count(&self) -> usize {
        self.linked_role_sat_succ_datas.len()
    }
    arena_accessors!(
        linked_role_sat_succ_hashes,
        LinkedRoleSaturationSuccessorHash,
        LinkedRoleSaturationSuccessorHashId,
        linked_role_sat_succ_hash,
        linked_role_sat_succ_hash_mut,
        alloc_linked_role_sat_succ_hash
    );
    /// Port-facing linked-role saturation successor-hash arena size.
    #[inline]
    pub fn linked_role_sat_succ_hash_count(&self) -> usize {
        self.linked_role_sat_succ_hashes.len()
    }
    arena_accessors!(
        indi_sat_node_ext_datas,
        IndividualSaturationProcessNodeExtensionData,
        IndividualSaturationProcessNodeExtensionDataId,
        indi_sat_node_ext_data,
        indi_sat_node_ext_data_mut,
        alloc_indi_sat_node_ext_data
    );
    /// Port-facing saturation node extension-data arena size.
    #[inline]
    pub fn indi_sat_node_ext_data_count(&self) -> usize {
        self.indi_sat_node_ext_datas.len()
    }
    arena_accessors!(
        sat_indi_node_succ_ext_datas,
        SaturationIndividualNodeSuccessorExtensionData,
        SaturationIndividualNodeSuccessorExtensionDataId,
        sat_indi_node_succ_ext_data,
        sat_indi_node_succ_ext_data_mut,
        alloc_sat_indi_node_succ_ext_data
    );
    /// Port-facing saturation individual-node successor-extension-data arena size.
    #[inline]
    pub fn sat_indi_node_succ_ext_data_count(&self) -> usize {
        self.sat_indi_node_succ_ext_datas.len()
    }
    arena_accessors!(
        sat_indi_node_all_concept_ext_datas,
        SaturationIndividualNodeAllConceptsExtensionData,
        SaturationIndividualNodeAllConceptsExtensionDataId,
        sat_indi_node_all_concept_ext_data,
        sat_indi_node_all_concept_ext_data_mut,
        alloc_sat_indi_node_all_concept_ext_data
    );
    /// Port-facing saturation ALL concepts extension-data arena size.
    #[inline]
    pub fn sat_indi_node_all_concept_ext_data_count(&self) -> usize {
        self.sat_indi_node_all_concept_ext_datas.len()
    }
    arena_accessors!(
        sat_linked_succ_indi_all_concept_ext_datas,
        SaturationLinkedSuccessorIndividualAllConceptsExtensionData,
        SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId,
        sat_linked_succ_indi_all_concept_ext_data,
        sat_linked_succ_indi_all_concept_ext_data_mut,
        alloc_sat_linked_succ_indi_all_concept_ext_data
    );
    #[inline]
    pub fn sat_linked_succ_indi_all_concept_ext_data_count(&self) -> usize {
        self.sat_linked_succ_indi_all_concept_ext_datas.len()
    }
    arena_accessors!(
        sat_successor_all_concept_ext_datas,
        SaturationSuccessorAllConceptExtensionData,
        SaturationSuccessorAllConceptExtensionDataId,
        sat_successor_all_concept_ext_data,
        sat_successor_all_concept_ext_data_mut,
        alloc_sat_successor_all_concept_ext_data
    );
    #[inline]
    pub fn sat_successor_all_concept_ext_data_count(&self) -> usize {
        self.sat_successor_all_concept_ext_datas.len()
    }
    arena_accessors!(
        sat_indi_node_ext_resolve_datas,
        SaturationIndividualNodeExtensionResolveData,
        SaturationIndividualNodeExtensionResolveDataId,
        sat_indi_node_ext_resolve_data,
        sat_indi_node_ext_resolve_data_mut,
        alloc_sat_indi_node_ext_resolve_data
    );
    #[inline]
    pub fn sat_indi_node_ext_resolve_data_count(&self) -> usize {
        self.sat_indi_node_ext_resolve_datas.len()
    }
    arena_accessors!(
        sat_indi_node_ext_resolve_hashes,
        SaturationIndividualNodeExtensionResolveHash,
        SaturationIndividualNodeExtensionResolveHashId,
        sat_indi_node_ext_resolve_hash,
        sat_indi_node_ext_resolve_hash_mut,
        alloc_sat_indi_node_ext_resolve_hash
    );
    #[inline]
    pub fn sat_indi_node_ext_resolve_hash_count(&self) -> usize {
        self.sat_indi_node_ext_resolve_hashes.len()
    }
    arena_accessors!(
        sat_concept_extension_maps,
        SaturationConceptExtensionMap,
        SaturationConceptExtensionMapId,
        sat_concept_extension_map,
        sat_concept_extension_map_mut,
        alloc_sat_concept_extension_map
    );
    #[inline]
    pub fn sat_concept_extension_map_count(&self) -> usize {
        self.sat_concept_extension_maps.len()
    }
    arena_accessors!(
        sat_successor_concept_extension_maps,
        SaturationSuccessorConceptExtensionMap,
        SaturationSuccessorConceptExtensionMapId,
        sat_successor_concept_extension_map,
        sat_successor_concept_extension_map_mut,
        alloc_sat_successor_concept_extension_map
    );
    #[inline]
    pub fn sat_successor_concept_extension_map_count(&self) -> usize {
        self.sat_successor_concept_extension_maps.len()
    }

    /// Hash-cons the current immutable snapshot of one successor-concept map.
    /// Any later insertion uses `Arc::make_mut`, so sharing cannot couple the
    /// logical state of two maps. Exact map equality guards the compact
    /// order-independent signature against collisions.
    pub fn intern_saturation_successor_concept_map(
        &mut self,
        map_id: SaturationSuccessorConceptExtensionMapId,
    ) {
        if std::env::var_os("KM_SAT_NO_MAP_INTERN").is_some()
            || map_id.is_none()
            || map_id.index() >= self.sat_successor_concept_extension_maps.len()
        {
            return;
        }

        #[inline]
        fn mix(mut value: u64) -> u64 {
            value = (value ^ (value >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            value = (value ^ (value >> 27)).wrapping_mul(0x94d049bb133111eb);
            value ^ (value >> 31)
        }

        let backing = self
            .sat_successor_concept_extension_map(map_id)
            .concept_extension_map
            .clone();
        let mut xor = 0u64;
        let mut sum = 0u64;
        for (&tag, data) in backing.iter() {
            let flags = u64::from(data.positive) | (u64::from(data.negative) << 1);
            let item = mix(tag as u64)
                ^ mix(data.concept.raw as u64).rotate_left(17)
                ^ mix(flags).rotate_left(37);
            xor ^= item;
            sum = sum.wrapping_add(item);
        }
        let key = (backing.len(), xor, sum);

        let canonical = self
            .sat_successor_concept_map_interner
            .get(&key)
            .and_then(|bucket| {
                bucket
                    .iter()
                    .find(|candidate| candidate.as_ref() == backing.as_ref())
                    .cloned()
            });
        if let Some(canonical) = canonical {
            self.sat_successor_concept_extension_map_mut(map_id)
                .concept_extension_map = canonical;
        } else {
            self.sat_successor_concept_map_interner
                .entry(key)
                .or_default()
                .push(backing);
        }
    }

    pub fn saturation_successor_concept_map_interner_counts(&self) -> (usize, usize) {
        (
            self.sat_successor_concept_map_interner.len(),
            self.sat_successor_concept_map_interner
                .values()
                .map(Vec::len)
                .sum(),
        )
    }

    /// Intern an immutable `(role, old_head)` step in the
    /// `copying_initializing_role_process_linker` /
    /// `functional_succ_queuing_role_process_linker` singly-linked list.
    pub fn intern_copying_initializing_role_process_linker(
        &mut self,
        role: RoleId,
        old_head: RoleSaturationProcessLinkerId,
    ) -> RoleSaturationProcessLinkerId {
        if let Some(&existing) = self
            .sat_copy_init_role_linker_interner
            .get(&(role, old_head))
        {
            return existing;
        }
        let mut linker = RoleSaturationProcessLinker::new();
        linker.init_role_process_linker(role).set_next(old_head);
        let id = self.alloc_role_sat_proc_linker(linker);
        self.sat_copy_init_role_linker_interner
            .insert((role, old_head), id);
        id
    }

    /// Test whether an interned role-linker chain `head` contains `role`.
    ///
    /// Interned chains are immutable `(role, next)` steps, so the role set of
    /// a head is the set of its `next` plus its own role. Each head's set is
    /// built once from its nearest cached ancestor: a bitset over role ids
    /// (one copy of the parent's words plus one bit) while the ids fit
    /// `ROLE_LINKER_BITSET_LIMIT` bits, else a hash set as before. Building
    /// every head's hash set from scratch along its whole chain was
    /// quadratic: 18 % of the HT worker's CPU on ore_ont_7361.
    pub fn copying_initializing_role_linker_contains(
        &mut self,
        head: RoleSaturationProcessLinkerId,
        role: RoleId,
    ) -> bool {
        if head.is_none() {
            return false;
        }
        if !self.sat_copy_init_role_linker_sets.contains_key(&head) {
            let mut path: smallvec::SmallVec<[RoleSaturationProcessLinkerId; 8]> =
                smallvec::SmallVec::new();
            let mut cursor = head;
            while cursor.is_some() && !self.sat_copy_init_role_linker_sets.contains_key(&cursor) {
                path.push(cursor);
                cursor = self.role_sat_proc_linker(cursor).get_next();
            }
            let mut current = if cursor.is_some() {
                self.sat_copy_init_role_linker_sets[&cursor].clone()
            } else {
                RoleLinkerMembership::Bits(Vec::new())
            };
            for &link in path.iter().rev() {
                current.insert(self.role_sat_proc_linker(link).get_role());
                self.sat_copy_init_role_linker_sets.insert(link, current.clone());
            }
        }
        self.sat_copy_init_role_linker_sets[&head].contains(role)
    }
    arena_accessors!(
        sat_indi_node_functional_concept_ext_datas,
        SaturationIndividualNodeFunctionalConceptsExtensionData,
        SaturationIndividualNodeFunctionalConceptsExtensionDataId,
        sat_indi_node_functional_concept_ext_data,
        sat_indi_node_functional_concept_ext_data_mut,
        alloc_sat_indi_node_functional_concept_ext_data
    );
    /// Port-facing saturation FUNCTIONAL concepts extension-data arena size.
    #[inline]
    pub fn sat_indi_node_functional_concept_ext_data_count(&self) -> usize {
        self.sat_indi_node_functional_concept_ext_datas.len()
    }
    arena_accessors!(
        sat_successor_functional_concept_ext_datas,
        SaturationSuccessorFunctionalConceptExtensionData,
        SaturationSuccessorFunctionalConceptExtensionDataId,
        sat_successor_functional_concept_ext_data,
        sat_successor_functional_concept_ext_data_mut,
        alloc_sat_successor_functional_concept_ext_data
    );
    /// Port-facing saturation successor FUNCTIONAL concept-extension data arena size.
    #[inline]
    pub fn sat_successor_functional_concept_ext_data_count(&self) -> usize {
        self.sat_successor_functional_concept_ext_datas.len()
    }
    arena_accessors!(
        sat_disjunct_common_concept_extraction_datas,
        SaturationDisjunctCommonConceptExtractionData,
        SaturationDisjunctCommonConceptExtractionDataId,
        sat_disjunct_common_concept_extraction_data,
        sat_disjunct_common_concept_extraction_data_mut,
        alloc_sat_disjunct_common_concept_extraction_data
    );
    /// Port-facing disjunct common-concept extraction-data arena size.
    #[inline]
    pub fn sat_disjunct_common_concept_extraction_data_count(&self) -> usize {
        self.sat_disjunct_common_concept_extraction_datas.len()
    }
    arena_accessors!(
        sat_disjunct_extraction_linkers,
        SaturationDisjunctExtractionLinker,
        SaturationDisjunctExtractionLinkerId,
        sat_disjunct_extraction_linker,
        sat_disjunct_extraction_linker_mut,
        alloc_sat_disjunct_extraction_linker
    );
    /// Port-facing disjunct extraction-linker arena size.
    #[inline]
    pub fn sat_disjunct_extraction_linker_count(&self) -> usize {
        self.sat_disjunct_extraction_linkers.len()
    }
    arena_accessors!(
        sat_atmost_successor_merging_datas,
        SaturationAtmostSuccessorMergingData,
        SaturationAtmostSuccessorMergingDataId,
        sat_atmost_successor_merging_data,
        sat_atmost_successor_merging_data_mut,
        alloc_sat_atmost_successor_merging_data
    );
    /// Port-facing ATMOST successor-merging-data arena size.
    #[inline]
    pub fn sat_atmost_successor_merging_data_count(&self) -> usize {
        self.sat_atmost_successor_merging_datas.len()
    }
    arena_accessors!(
        sat_atmost_successor_merging_hashes,
        SaturationAtmostSuccessorMergingHash,
        SaturationAtmostSuccessorMergingHashId,
        sat_atmost_successor_merging_hash,
        sat_atmost_successor_merging_hash_mut,
        alloc_sat_atmost_successor_merging_hash
    );
    /// Port-facing ATMOST successor-merging-hash arena size.
    #[inline]
    pub fn sat_atmost_successor_merging_hash_count(&self) -> usize {
        self.sat_atmost_successor_merging_hashes.len()
    }
    arena_accessors!(
        linked_data_value_assertion_datas,
        LinkedDataValueAssertionSaturationData,
        LinkedDataValueAssertionSaturationDataId,
        linked_data_value_assertion_data,
        linked_data_value_assertion_data_mut,
        alloc_linked_data_value_assertion_data
    );
    /// Port-facing linked data-value assertion-data arena size.
    #[inline]
    pub fn linked_data_value_assertion_data_count(&self) -> usize {
        self.linked_data_value_assertion_datas.len()
    }
    arena_accessors!(
        data_value_role_assertion_linkers,
        DataValueRoleAssertionLinker,
        DataValueRoleAssertionLinkerId,
        data_value_role_assertion_linker,
        data_value_role_assertion_linker_mut,
        alloc_data_value_role_assertion_linker
    );
    /// Port-facing data-value role-assertion linker arena size.
    #[inline]
    pub fn data_value_role_assertion_linker_count(&self) -> usize {
        self.data_value_role_assertion_linkers.len()
    }
    arena_accessors!(
        sat_indi_node_datatype_datas,
        SaturationIndividualNodeDatatypeData,
        SaturationIndividualNodeDatatypeDataId,
        sat_indi_node_datatype_data,
        sat_indi_node_datatype_data_mut,
        alloc_sat_indi_node_datatype_data
    );
    /// Port-facing saturation individual-node datatype-data arena size.
    #[inline]
    pub fn sat_indi_node_datatype_data_count(&self) -> usize {
        self.sat_indi_node_datatype_datas.len()
    }
    arena_accessors!(
        sat_succ_role_assertion_linkers,
        SaturationSuccessorRoleAssertionLinker,
        SaturationSuccessorRoleAssertionLinkerId,
        sat_succ_role_assertion_linker,
        sat_succ_role_assertion_linker_mut,
        alloc_sat_succ_role_assertion_linker
    );
    /// Port-facing saturation successor role-assertion linker arena size.
    #[inline]
    pub fn sat_succ_role_assertion_linker_count(&self) -> usize {
        self.sat_succ_role_assertion_linkers.len()
    }
    arena_accessors!(
        critical_pred_role_card_datas,
        CriticalPredecessorRoleCardinalityData,
        CriticalPredecessorRoleCardinalityDataId,
        critical_pred_role_card_data,
        critical_pred_role_card_data_mut,
        alloc_critical_pred_role_card_data
    );
    /// Port-facing critical predecessor role-cardinality data arena size.
    #[inline]
    pub fn critical_pred_role_card_data_count(&self) -> usize {
        self.critical_pred_role_card_datas.len()
    }
    arena_accessors!(
        critical_pred_role_card_hashes,
        CriticalPredecessorRoleCardinalityHash,
        CriticalPredecessorRoleCardinalityHashId,
        critical_pred_role_card_hash,
        critical_pred_role_card_hash_mut,
        alloc_critical_pred_role_card_hash
    );
    /// Port-facing critical predecessor role-cardinality hash arena size.
    #[inline]
    pub fn critical_pred_role_card_hash_count(&self) -> usize {
        self.critical_pred_role_card_hashes.len()
    }
    arena_accessors!(
        reapply_con_sat_label_sets,
        ReapplyConceptSaturationLabelSet,
        ReapplyConceptSaturationLabelSetId,
        reapply_con_sat_label_set,
        reapply_con_sat_label_set_mut,
        alloc_reapply_con_sat_label_set
    );
    /// Port-facing saturation concept label-set arena size.
    #[inline]
    pub fn reapply_con_sat_label_set_count(&self) -> usize {
        self.reapply_con_sat_label_sets.len()
    }
    arena_accessors!(
        indi_sat_process_node_linkers,
        IndividualSaturationProcessNodeLinker,
        IndividualSaturationProcessNodeLinkerId,
        indi_sat_process_node_linker,
        indi_sat_process_node_linker_mut,
        alloc_indi_sat_process_node_linker
    );
    /// Port-facing saturation process-node linker arena size.
    #[inline]
    pub fn indi_sat_process_node_linker_count(&self) -> usize {
        self.indi_sat_process_node_linkers.len()
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::getIndividualExtensionData`.
    pub fn sat_node_individual_extension_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> IndividualSaturationProcessNodeExtensionDataId {
        if node.is_none() {
            return IndividualSaturationProcessNodeExtensionDataId::NONE;
        }
        if self.sat_node(node).indi_extension_data.is_none() && create {
            let mut ext = IndividualSaturationProcessNodeExtensionData::new(INVALID);
            ext.init_individual_extension_data(node);
            let ext = self.alloc_indi_sat_node_ext_data(ext);
            self.sat_node_mut(node).indi_extension_data = ext;
        }
        self.sat_node(node).indi_extension_data
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getLinkedRoleSuccessorHash`.
    pub fn sat_node_ext_linked_role_successor_hash(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> LinkedRoleSaturationSuccessorHashId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return LinkedRoleSaturationSuccessorHashId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .linked_role_succ_hash
            .is_none()
            && create
        {
            let mut hash = LinkedRoleSaturationSuccessorHash::new();
            hash.init_role_successor_hash();
            let hash = self.alloc_linked_role_sat_succ_hash(hash);
            self.indi_sat_node_ext_data_mut(ext).linked_role_succ_hash = hash;
        }
        self.indi_sat_node_ext_data(ext).linked_role_succ_hash
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getLinkedDataValueAssertionData`.
    pub fn sat_node_ext_linked_data_value_assertion_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> LinkedDataValueAssertionSaturationDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return LinkedDataValueAssertionSaturationDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .linked_data_value_assertion_data
            .is_none()
            && create
        {
            let mut data = LinkedDataValueAssertionSaturationData::new(INVALID);
            data.init_data_value_assertion_data();
            let data = self.alloc_linked_data_value_assertion_data(data);
            self.indi_sat_node_ext_data_mut(ext)
                .linked_data_value_assertion_data = data;
        }
        self.indi_sat_node_ext_data(ext)
            .linked_data_value_assertion_data
    }

    /// Context-threaded port of
    /// `CLinkedDataValueAssertionSaturationData::addDataValueAssertion`.
    ///
    /// The Konclude implementation accepts `CDataLiteral* dataLiteral` but does
    /// not read it; `_data_literal` is retained only for signature fidelity.
    pub fn linked_data_value_assertion_data_add_data_value_assertion(
        &mut self,
        data: LinkedDataValueAssertionSaturationDataId,
        data_role: RoleId,
        _data_literal: Cint64,
    ) -> LinkedDataValueAssertionSaturationDataId {
        if data.is_none() {
            return data;
        }
        let mut linker = DataValueRoleAssertionLinker::new();
        linker.init_linker(data_role);
        let linker = self.alloc_data_value_role_assertion_linker(linker);
        let old_head = self.linked_data_value_assertion_data(data).data_role_linker;
        self.data_value_role_assertion_linker_mut(linker)
            .set_next(old_head);
        self.linked_data_value_assertion_data_mut(data)
            .data_role_linker = linker;
        data
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getSuccessorExtensionData`.
    pub fn sat_node_ext_successor_extension_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationIndividualNodeSuccessorExtensionDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return SaturationIndividualNodeSuccessorExtensionDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .successor_extension_data
            .is_none()
            && create
        {
            let mut data = SaturationIndividualNodeSuccessorExtensionData::new(INVALID);
            data.init_extension_data(node);
            let data = self.alloc_sat_indi_node_succ_ext_data(data);
            self.indi_sat_node_ext_data_mut(ext)
                .successor_extension_data = data;
        }
        self.indi_sat_node_ext_data(ext).successor_extension_data
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeSuccessorExtensionData::getBaseExtensionResolveData`.
    pub fn sat_successor_extension_base_extension_resolve_data(
        &mut self,
        succ_ext: SaturationIndividualNodeSuccessorExtensionDataId,
        create: bool,
    ) -> SaturationIndividualNodeExtensionResolveDataId {
        if succ_ext.is_none() {
            return SaturationIndividualNodeExtensionResolveDataId::NONE;
        }
        if self
            .sat_indi_node_succ_ext_data(succ_ext)
            .get_base_extension_resolve_data()
            .is_none()
            && create
        {
            let indi_node = self.sat_indi_node_succ_ext_data(succ_ext).indi_process_node;
            let indi_id = if indi_node.is_some() {
                self.sat_node(indi_node).get_individual_id()
            } else {
                0
            };
            let mut data = SaturationIndividualNodeExtensionResolveData::new();
            data.init_extension_resolve_data_for_node(indi_node, indi_id);
            let data = self.alloc_sat_indi_node_ext_resolve_data(data);
            self.sat_indi_node_succ_ext_data_mut(succ_ext)
                .set_extension_resolve_data(data);
        }
        self.sat_indi_node_succ_ext_data(succ_ext)
            .get_base_extension_resolve_data()
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeExtensionResolveData::getIndividualNodeExtensionResolveHash`.
    pub fn sat_extension_resolve_hash(
        &mut self,
        resolve_data: SaturationIndividualNodeExtensionResolveDataId,
        create: bool,
    ) -> SaturationIndividualNodeExtensionResolveHashId {
        if resolve_data.is_none() {
            return SaturationIndividualNodeExtensionResolveHashId::NONE;
        }
        if self
            .sat_indi_node_ext_resolve_data(resolve_data)
            .extension_resolve_hash
            .is_none()
            && create
        {
            let mut hash = SaturationIndividualNodeExtensionResolveHash::new();
            hash.init_individual_node_extension_resolve_hash();
            let hash = self.alloc_sat_indi_node_ext_resolve_hash(hash);
            self.sat_indi_node_ext_resolve_data_mut(resolve_data)
                .extension_resolve_hash = hash;
        }
        self.sat_indi_node_ext_resolve_data(resolve_data)
            .extension_resolve_hash
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeSuccessorExtensionData::getALLConceptsExtensionData`.
    pub fn sat_successor_extension_all_concepts_extension_data(
        &mut self,
        succ_ext: SaturationIndividualNodeSuccessorExtensionDataId,
        create: bool,
    ) -> SaturationIndividualNodeAllConceptsExtensionDataId {
        if succ_ext.is_none() {
            return SaturationIndividualNodeAllConceptsExtensionDataId::NONE;
        }
        if self
            .sat_indi_node_succ_ext_data(succ_ext)
            .get_all_concepts_extension_data()
            .is_none()
            && create
        {
            let indi_process_node = self.sat_indi_node_succ_ext_data(succ_ext).indi_process_node;
            let mut data = SaturationIndividualNodeAllConceptsExtensionData::new();
            data.init_all_concepts_extension_data(indi_process_node);
            let data = self.alloc_sat_indi_node_all_concept_ext_data(data);
            self.sat_indi_node_succ_ext_data_mut(succ_ext)
                .set_all_concepts_extension_data(data);
        }
        self.sat_indi_node_succ_ext_data(succ_ext)
            .get_all_concepts_extension_data()
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getSuccessorExtensionData(...)->getALLConceptsExtensionData`.
    pub fn sat_node_all_concepts_extension_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationIndividualNodeAllConceptsExtensionDataId {
        let succ_ext = self.sat_node_ext_successor_extension_data(node, create);
        self.sat_successor_extension_all_concepts_extension_data(succ_ext, create)
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeALLConceptsExtensionData::getALLConceptsExtensionData`.
    pub fn sat_all_linked_successor_individual_concepts_extension_data(
        &mut self,
        all_ext: SaturationIndividualNodeAllConceptsExtensionDataId,
        indi_node: SatNodeId,
        create: bool,
    ) -> SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId {
        if all_ext.is_none() {
            return SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId::NONE;
        }
        if let Some(data) = self
            .sat_indi_node_all_concept_ext_data(all_ext)
            .linked_successor_individual_all_concepts_extension_hash
            .linked_successor_individual_all_concepts_extension_hash
            .get(&indi_node)
            .copied()
        {
            return data;
        }
        if !create {
            return SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId::NONE;
        }
        let mut data = SaturationLinkedSuccessorIndividualAllConceptsExtensionData::new();
        data.init_linked_successor_individual_all_concepts_extension_data(indi_node);
        let data = self.alloc_sat_linked_succ_indi_all_concept_ext_data(data);
        self.sat_indi_node_all_concept_ext_data_mut(all_ext)
            .linked_successor_individual_all_concepts_extension_hash
            .linked_successor_individual_all_concepts_extension_hash
            .insert(indi_node, data);
        data
    }

    /// Context-threaded port of
    /// `CSaturationLinkedSuccessorIndividualALLConceptsExtensionData::getRoleSuccessorALLConceptExtensionData`.
    pub fn sat_role_successor_all_concept_extension_data(
        &mut self,
        linked_succ_indi_all_ext: SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId,
        role: RoleId,
        create: bool,
    ) -> SaturationSuccessorAllConceptExtensionDataId {
        if linked_succ_indi_all_ext.is_none() {
            return SaturationSuccessorAllConceptExtensionDataId::NONE;
        }

        if create {
            let only_role = self
                .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                .only_role;
            if only_role.is_some() && only_role != role {
                let only_data = self
                    .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                    .only_all_concept_ext_data;
                if only_data.is_some() {
                    self.sat_linked_succ_indi_all_concept_ext_data_mut(linked_succ_indi_all_ext)
                        .role_concept_extension_hash
                        .insert(only_role, only_data);
                }
                let data =
                    self.sat_linked_succ_indi_all_concept_ext_data_mut(linked_succ_indi_all_ext);
                data.only_role = RoleId::NONE;
                data.only_all_concept_ext_data = SaturationSuccessorAllConceptExtensionDataId::NONE;
            }

            if !self
                .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                .role_concept_extension_hash
                .is_empty()
            {
                if let Some(data) = self
                    .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                    .role_concept_extension_hash
                    .get(&role)
                    .copied()
                {
                    return data;
                }
                let indi_node = self
                    .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                    .indi_proc_sat_node;
                let map = self.alloc_sat_successor_concept_extension_map(
                    SaturationSuccessorConceptExtensionMap::new(),
                );
                let mut data = SaturationSuccessorAllConceptExtensionData::new();
                data.init_successor_concept_extension_data(role, indi_node, map);
                let data = self.alloc_sat_successor_all_concept_ext_data(data);
                self.sat_linked_succ_indi_all_concept_ext_data_mut(linked_succ_indi_all_ext)
                    .role_concept_extension_hash
                    .insert(role, data);
                return data;
            }

            let only_role = self
                .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                .only_role;
            if only_role.is_none() {
                let indi_node = self
                    .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                    .indi_proc_sat_node;
                let map = self.alloc_sat_successor_concept_extension_map(
                    SaturationSuccessorConceptExtensionMap::new(),
                );
                let mut data = SaturationSuccessorAllConceptExtensionData::new();
                data.init_successor_concept_extension_data(role, indi_node, map);
                let data = self.alloc_sat_successor_all_concept_ext_data(data);
                let linked_data =
                    self.sat_linked_succ_indi_all_concept_ext_data_mut(linked_succ_indi_all_ext);
                linked_data.only_role = role;
                linked_data.only_all_concept_ext_data = data;
                return data;
            }
            return self
                .sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext)
                .only_all_concept_ext_data;
        }

        let linked_data = self.sat_linked_succ_indi_all_concept_ext_data(linked_succ_indi_all_ext);
        if !linked_data.role_concept_extension_hash.is_empty() {
            linked_data
                .role_concept_extension_hash
                .get(&role)
                .copied()
                .unwrap_or(SaturationSuccessorAllConceptExtensionDataId::NONE)
        } else if linked_data.only_role == role {
            linked_data.only_all_concept_ext_data
        } else {
            SaturationSuccessorAllConceptExtensionDataId::NONE
        }
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeSuccessorExtensionData::getFUNCTIONALConceptsExtensionData`.
    pub fn sat_successor_extension_functional_concepts_extension_data(
        &mut self,
        succ_ext: SaturationIndividualNodeSuccessorExtensionDataId,
        create: bool,
    ) -> SaturationIndividualNodeFunctionalConceptsExtensionDataId {
        if succ_ext.is_none() {
            return SaturationIndividualNodeFunctionalConceptsExtensionDataId::NONE;
        }
        if self
            .sat_indi_node_succ_ext_data(succ_ext)
            .get_functional_concepts_extension_data()
            .is_none()
            && create
        {
            let indi_process_node = self.sat_indi_node_succ_ext_data(succ_ext).indi_process_node;
            let mut data = SaturationIndividualNodeFunctionalConceptsExtensionData::new();
            data.init_functional_concepts_extension_data(indi_process_node);
            let data = self.alloc_sat_indi_node_functional_concept_ext_data(data);
            self.sat_indi_node_succ_ext_data_mut(succ_ext)
                .set_functional_concepts_extension_data(data);
        }
        self.sat_indi_node_succ_ext_data(succ_ext)
            .get_functional_concepts_extension_data()
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getSuccessorExtensionData(...)->getFUNCTIONALConceptsExtensionData`.
    pub fn sat_node_functional_concepts_extension_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationIndividualNodeFunctionalConceptsExtensionDataId {
        let succ_ext = self.sat_node_ext_successor_extension_data(node, create);
        self.sat_successor_extension_functional_concepts_extension_data(succ_ext, create)
    }

    /// Context-threaded port of
    /// `CSaturationIndividualNodeFUNCTIONALConceptsExtensionData::getSuccessorFUNCTIONALConceptsExtensionData`.
    pub fn sat_functional_successor_concepts_extension_data(
        &mut self,
        functional_ext: SaturationIndividualNodeFunctionalConceptsExtensionDataId,
        role: RoleId,
        create: bool,
    ) -> SaturationSuccessorFunctionalConceptExtensionDataId {
        if functional_ext.is_none() {
            return SaturationSuccessorFunctionalConceptExtensionDataId::NONE;
        }
        if let Some(data) = self
            .sat_indi_node_functional_concept_ext_data(functional_ext)
            .linked_succ_role_functional_concept_ext_hash
            .linked_succ_role_functional_concept_ext_hash
            .get(&role)
            .copied()
        {
            return data;
        }
        if !create {
            return SaturationSuccessorFunctionalConceptExtensionDataId::NONE;
        }
        let mut data = SaturationSuccessorFunctionalConceptExtensionData::new();
        data.init_successor_concept_extension_data(role);
        let data = self.alloc_sat_successor_functional_concept_ext_data(data);
        self.sat_indi_node_functional_concept_ext_data_mut(functional_ext)
            .linked_succ_role_functional_concept_ext_hash
            .linked_succ_role_functional_concept_ext_hash
            .insert(role, data);
        data
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getDisjunctCommonConceptExtractionData`.
    pub fn sat_node_ext_disjunct_common_concept_extraction_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationDisjunctCommonConceptExtractionDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return SaturationDisjunctCommonConceptExtractionDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .dis_com_con_ext_data
            .is_none()
            && create
        {
            let mut data = SaturationDisjunctCommonConceptExtractionData::new(INVALID);
            data.init_extraction_data(node);
            let mut linker = IndividualSaturationProcessNodeLinker::new();
            linker.init_process_node_linker(node, false);
            let linker = self.alloc_indi_sat_process_node_linker(linker);
            data.set_extraction_continue_process_linker(linker);
            let data = self.alloc_sat_disjunct_common_concept_extraction_data(data);
            self.indi_sat_node_ext_data_mut(ext).dis_com_con_ext_data = data;
        }
        self.indi_sat_node_ext_data(ext).dis_com_con_ext_data
    }

    /// Context-threaded port of
    /// `CSaturationDisjunctCommonConceptExtractionData::addDisjunctIndividualNodeExtractionLinker`.
    pub fn sat_disjunct_common_concept_extraction_data_add_linker(
        &mut self,
        data: SaturationDisjunctCommonConceptExtractionDataId,
        linker: SaturationDisjunctExtractionLinkerId,
    ) -> SaturationDisjunctCommonConceptExtractionDataId {
        if data.is_none() {
            return data;
        }
        if linker.is_some() {
            let old_head = self
                .sat_disjunct_common_concept_extraction_data(data)
                .disjunct_extraction_linker;
            self.sat_disjunct_extraction_linker_mut(linker)
                .set_next(old_head);
            self.sat_disjunct_common_concept_extraction_data_mut(data)
                .set_disjunct_individual_node_extraction_linker(linker);
        }
        data
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getATMOSTSuccessorMergingData`.
    pub fn sat_node_ext_atmost_successor_merging_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationAtmostSuccessorMergingDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return SaturationAtmostSuccessorMergingDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .atmost_successor_merging_data
            .is_none()
            && create
        {
            let mut data = SaturationAtmostSuccessorMergingData::new(INVALID);
            data.init_successor_merging_data(node);
            let data = self.alloc_sat_atmost_successor_merging_data(data);
            self.indi_sat_node_ext_data_mut(ext)
                .atmost_successor_merging_data = data;
        }
        self.indi_sat_node_ext_data(ext)
            .atmost_successor_merging_data
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getATMOSTConceptMergingDataHash`.
    pub fn sat_atmost_successor_merging_data_concept_merging_hash(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        create: bool,
    ) -> SaturationAtmostSuccessorMergingHashId {
        if data.is_none() {
            return SaturationAtmostSuccessorMergingHashId::NONE;
        }
        if self
            .sat_atmost_successor_merging_data(data)
            .concept_merging_data_hash
            .is_none()
            && create
        {
            let mut hash = SaturationAtmostSuccessorMergingHash::new(INVALID);
            hash.init_atmost_concept_descriptor_merging_hash(None);
            let hash = self.alloc_sat_atmost_successor_merging_hash(hash);
            self.sat_atmost_successor_merging_data_mut(data)
                .concept_merging_data_hash = hash;
        }
        self.sat_atmost_successor_merging_data(data)
            .concept_merging_data_hash
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getATMOSTConceptMergingData`.
    pub fn sat_atmost_successor_merging_data_atmost_concept_merging_data(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        con_sat_des: ConceptSaturationDescriptorId,
    ) -> Option<&mut super::super::saturation::satellites::SaturationAtmostSuccessorMergingHashData>
    {
        let hash = self.sat_atmost_successor_merging_data_concept_merging_hash(data, true);
        if hash.is_none() {
            return None;
        }
        Some(
            self.sat_atmost_successor_merging_hash_mut(hash)
                .get_atmost_concept_merging_data(con_sat_des),
        )
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::addMergingProcessingConcept`.
    pub fn sat_atmost_successor_merging_data_add_merging_processing_concept(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        con_sat_des: ConceptSaturationDescriptorId,
    ) -> SaturationAtmostSuccessorMergingDataId {
        if data.is_none() {
            return data;
        }
        let mut linker = ConceptSaturationProcessLinker::new();
        linker.init_concept_saturation_process_linker(con_sat_des);
        let linker = self.alloc_con_sat_proc_linker(linker);
        let old_head = self
            .sat_atmost_successor_merging_data(data)
            .merging_concept_linker;
        self.con_sat_proc_linker_mut(linker).set_next(old_head);
        self.sat_atmost_successor_merging_data_mut(data)
            .merging_concept_linker = linker;
        data
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::takeNextMergingConceptLinker`.
    pub fn sat_atmost_successor_merging_data_take_next_merging_concept_linker(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
    ) -> ConceptSaturationProcessLinkerId {
        if data.is_none() {
            return ConceptSaturationProcessLinkerId::NONE;
        }
        let current = self
            .sat_atmost_successor_merging_data(data)
            .merging_concept_linker;
        if current.is_some() {
            let next = self.con_sat_proc_linker(current).get_next();
            self.sat_atmost_successor_merging_data_mut(data)
                .merging_concept_linker = next;
        }
        self.sat_atmost_successor_merging_data(data)
            .merging_concept_linker
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getMergedLinkedRoleSaturationSuccessorHash`.
    pub fn sat_atmost_successor_merging_data_merged_linked_role_successor_hash(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        create: bool,
    ) -> LinkedRoleSaturationSuccessorHashId {
        if data.is_none() {
            return LinkedRoleSaturationSuccessorHashId::NONE;
        }
        if self
            .sat_atmost_successor_merging_data(data)
            .new_successor_hash
            .is_none()
            && create
        {
            let mut hash = LinkedRoleSaturationSuccessorHash::new();
            hash.init_role_successor_hash();
            let hash = self.alloc_linked_role_sat_succ_hash(hash);
            self.sat_atmost_successor_merging_data_mut(data)
                .new_successor_hash = hash;
        }
        self.sat_atmost_successor_merging_data(data)
            .new_successor_hash
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getRemainingMergeableCardinalityHash`.
    pub fn sat_atmost_successor_merging_data_remaining_mergeable_cardinality_hash(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        create: bool,
    ) -> Option<&mut SaturationHashMap<SaturationSuccessorDataId, Cint64>> {
        if data.is_none() {
            return None;
        }
        if create {
            self.sat_atmost_successor_merging_data_mut(data)
                .has_remain_mergeable_card_hash = true;
        }
        self.sat_atmost_successor_merging_data_mut(data)
            .get_remaining_mergeable_cardinality_hash_mut()
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getMergingDistintHash`.
    pub fn sat_atmost_successor_merging_data_merging_distinct_hash(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        create: bool,
    ) -> Option<&mut SaturationHashMap<SaturationSuccessorDataId, SaturationSuccessorDataId>> {
        if data.is_none() {
            return None;
        }
        if create {
            self.sat_atmost_successor_merging_data_mut(data)
                .has_merge_distinct_hash = true;
        }
        self.sat_atmost_successor_merging_data_mut(data)
            .get_merging_distinct_hash_mut()
    }

    /// Context-threaded port of
    /// `CSaturationATMOSTSuccessorMergingData::getMergingDistintSet`.
    pub fn sat_atmost_successor_merging_data_merging_distinct_set(
        &mut self,
        data: SaturationAtmostSuccessorMergingDataId,
        create: bool,
    ) -> Option<&mut SaturationHashSet<(SaturationSuccessorDataId, SaturationSuccessorDataId)>>
    {
        if data.is_none() {
            return None;
        }
        if create {
            self.sat_atmost_successor_merging_data_mut(data)
                .has_merge_distinct_set = true;
        }
        self.sat_atmost_successor_merging_data_mut(data)
            .get_merging_distinct_set_mut()
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNodeExtensionData::addRoleAssertionLinker`.
    pub fn sat_node_ext_add_role_assertion_linker(
        &mut self,
        node: SatNodeId,
        role_assertion_linker: SaturationSuccessorRoleAssertionLinkerId,
    ) -> IndividualSaturationProcessNodeExtensionDataId {
        let ext = self.sat_node_individual_extension_data(node, true);
        if ext.is_none() {
            return ext;
        }
        if role_assertion_linker.is_some() {
            let old_head = self.indi_sat_node_ext_data(ext).role_assertion_linker;
            self.sat_succ_role_assertion_linker_mut(role_assertion_linker)
                .set_next(old_head);
            self.indi_sat_node_ext_data_mut(ext).role_assertion_linker = role_assertion_linker;
        }
        ext
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNodeExtensionData::addRoleAssertion`.
    pub fn sat_node_ext_add_role_assertion(
        &mut self,
        node: SatNodeId,
        destination_node: SatNodeId,
        role: RoleId,
        role_negation: bool,
    ) -> IndividualSaturationProcessNodeExtensionDataId {
        if node.is_none() {
            return IndividualSaturationProcessNodeExtensionDataId::NONE;
        }
        let mut linker = SaturationSuccessorRoleAssertionLinker::new();
        linker.init_saturation_successor_role_assertion_linker(
            destination_node,
            role,
            role_negation,
        );
        let linker = self.alloc_sat_succ_role_assertion_linker(linker);
        self.sat_node_ext_add_role_assertion_linker(node, linker)
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getRoleAssertionLinker`.
    pub fn sat_node_ext_role_assertion_linker(
        &self,
        node: SatNodeId,
    ) -> SaturationSuccessorRoleAssertionLinkerId {
        if node.is_none() {
            return SaturationSuccessorRoleAssertionLinkerId::NONE;
        }
        let ext = self.sat_node(node).indi_extension_data;
        if ext.is_none() {
            return SaturationSuccessorRoleAssertionLinkerId::NONE;
        }
        self.indi_sat_node_ext_data(ext).role_assertion_linker
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getCriticalConceptTypeQueues`.
    pub fn sat_node_ext_critical_concept_type_queues(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> CriticalSaturationConceptTypeQueuesId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return CriticalSaturationConceptTypeQueuesId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .critical_concept_type_queues
            .is_none()
            && create
        {
            let mut queues = CriticalSaturationConceptTypeQueues::new(INVALID);
            queues.init_critical_saturation_concept_queues(node);
            let queues = self.alloc_critical_sat_concept_type_queues(queues);
            self.indi_sat_node_ext_data_mut(ext)
                .critical_concept_type_queues = queues;
        }
        self.indi_sat_node_ext_data(ext)
            .critical_concept_type_queues
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getCriticalPredecessorRoleCardinalityHash`.
    pub fn sat_node_ext_critical_predecessor_role_cardinality_hash(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> CriticalPredecessorRoleCardinalityHashId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return CriticalPredecessorRoleCardinalityHashId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .critical_pred_role_card_hash
            .is_none()
            && create
        {
            let mut hash = CriticalPredecessorRoleCardinalityHash::new(INVALID);
            hash.init_critical_predecessor_role_cardinality_hash();
            let hash = self.alloc_critical_pred_role_card_hash(hash);
            self.indi_sat_node_ext_data_mut(ext)
                .critical_pred_role_card_hash = hash;
        }
        self.indi_sat_node_ext_data(ext)
            .critical_pred_role_card_hash
    }

    /// Context-threaded port of
    /// `CCriticalPredecessorRoleCardinalityHash::getCriticalPredecessorRoleCardinalityData`.
    pub fn critical_predecessor_role_cardinality_hash_data(
        &mut self,
        hash: CriticalPredecessorRoleCardinalityHashId,
        role: RoleId,
        force_creation: bool,
    ) -> CriticalPredecessorRoleCardinalityDataId {
        if hash.is_none() {
            return CriticalPredecessorRoleCardinalityDataId::NONE;
        }
        let data = self
            .critical_pred_role_card_hash(hash)
            .get_critical_predecessor_role_cardinality_data(role);
        if data.is_none() && force_creation {
            let data = self
                .alloc_critical_pred_role_card_data(CriticalPredecessorRoleCardinalityData::new());
            self.critical_pred_role_card_hash_mut(hash)
                .critical_predecessor_role_data_hash
                .insert(role, data);
            data
        } else {
            data
        }
    }

    /// Context-threaded port of
    /// `CCriticalPredecessorRoleCardinalityHash::addCriticalPredecessorRoleCardinality`.
    pub fn critical_predecessor_role_cardinality_hash_add_cardinality(
        &mut self,
        hash: CriticalPredecessorRoleCardinalityHashId,
        role: RoleId,
        unproblematic_concept: ConceptId,
        unproblematic_negation: bool,
    ) -> CriticalPredecessorRoleCardinalityHashId {
        let data = self.critical_predecessor_role_cardinality_hash_data(hash, role, true);
        if data.is_some() {
            self.critical_pred_role_card_data_mut(data)
                .unproblematic_concept_linker
                .insert(
                    0,
                    NegLink {
                        target: unproblematic_concept,
                        negated: unproblematic_negation,
                    },
                );
        }
        hash
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getAppliedDatatypeData`.
    pub fn sat_node_ext_applied_datatype_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationIndividualNodeDatatypeDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return SaturationIndividualNodeDatatypeDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .applied_datatype_data
            .is_none()
            && create
        {
            let mut data = SaturationIndividualNodeDatatypeData::new(INVALID);
            data.init_extension_data(node);
            let data = self.alloc_sat_indi_node_datatype_data(data);
            self.indi_sat_node_ext_data_mut(ext).applied_datatype_data = data;
        }
        self.indi_sat_node_ext_data(ext).applied_datatype_data
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::getLinkedRoleSuccessorData`.
    pub fn linked_role_successor_data(
        &mut self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        create: bool,
    ) -> LinkedRoleSaturationSuccessorDataId {
        if hash.is_none() {
            return LinkedRoleSaturationSuccessorDataId::NONE;
        }
        if let Some(data) = self
            .linked_role_sat_succ_hash(hash)
            .role_succ_data_hash
            .get(&role)
            .copied()
        {
            return data;
        }
        if !create {
            return LinkedRoleSaturationSuccessorDataId::NONE;
        }
        let data = self.alloc_linked_role_sat_succ_data(LinkedRoleSaturationSuccessorData::new());
        self.linked_role_sat_succ_hash_mut(hash)
            .role_succ_data_hash
            .insert(role, data);
        data
    }

    /// Context-threaded port of
    /// `CCalculationTableauApproximationSaturationTaskHandleAlgorithm::getSucessorExtensionData`.
    pub fn linked_role_successor_extension_data(
        &mut self,
        succ_data: LinkedRoleSaturationSuccessorDataId,
        create: bool,
    ) -> SaturationSuccessorExtensionDataId {
        if succ_data.is_none() {
            return SaturationSuccessorExtensionDataId::NONE;
        }
        let ext_data = self.linked_role_sat_succ_data(succ_data).extension_data;
        if ext_data.is_some() || !create {
            return ext_data;
        }
        let mut data = SaturationSuccessorExtensionData::new(INVALID);
        data.init_successor_extension_data();
        let data = self.alloc_sat_succ_ext_data(data);
        self.linked_role_sat_succ_data_mut(succ_data).extension_data = data;
        data
    }

    /// Read a role bucket's successor data for the given saturation successor
    /// node id.
    pub fn linked_role_successor_node_data(
        &self,
        data: LinkedRoleSaturationSuccessorDataId,
        succ_node: SatNodeId,
    ) -> SaturationSuccessorDataId {
        if data.is_none() || succ_node.is_none() || succ_node.index() >= self.sat_node_count() {
            return SaturationSuccessorDataId::NONE;
        }
        let succ_key = self.sat_successor_key_for_node(succ_node);
        self.linked_role_sat_succ_data(data)
            .succ_node_data_map
            .get(&succ_key)
            .copied()
            .unwrap_or(SaturationSuccessorDataId::NONE)
    }

    /// Minimal live surface for Konclude's active linked-successor checks.
    pub fn linked_role_successor_has_active_successor(
        &self,
        data: LinkedRoleSaturationSuccessorDataId,
        succ_node: SatNodeId,
    ) -> bool {
        let succ_data = self.linked_role_successor_node_data(data, succ_node);
        succ_data.is_some() && self.sat_succ_data(succ_data).is_active()
    }

    fn sat_successor_key_for_node(&self, linked_indi: SatNodeId) -> Cint64 {
        self.sat_node(linked_indi).get_individual_id()
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::getLinkedRoleSuccessorData(roleSuccData, linkedIndiID, forceNewCreation)`.
    pub fn linked_role_successor_data_for_individual_id(
        &mut self,
        role_succ_data: LinkedRoleSaturationSuccessorDataId,
        linked_indi_id: Cint64,
        force_new_creation: bool,
    ) -> SaturationSuccessorDataId {
        if role_succ_data.is_none() {
            return SaturationSuccessorDataId::NONE;
        }
        let prev_succ_data = self
            .linked_role_sat_succ_data(role_succ_data)
            .succ_node_data_map
            .get(&linked_indi_id)
            .copied()
            .unwrap_or(SaturationSuccessorDataId::NONE);
        if prev_succ_data.is_some() && !force_new_creation {
            return prev_succ_data;
        }

        let mut succ_data = SaturationSuccessorData::new();
        if prev_succ_data.is_some() {
            let prev = self.sat_succ_data(prev_succ_data);
            succ_data.succ_count = prev.succ_count;
            succ_data.active_count = prev.active_count;
            succ_data.extension = prev.extension;
            succ_data.value_nominal_connection = prev.value_nominal_connection;
            succ_data.value_nominal_id = prev.value_nominal_id;
            succ_data.set_successor_individual_node(prev.get_successor_individual_node());
            succ_data.creation_role_linker = prev.creation_role_linker;
            self.sat_succ_data_mut(prev_succ_data).active_count = 0;
        }
        succ_data.set_next(self
            .linked_role_sat_succ_data(role_succ_data)
            .get_last_successor_link_data());
        let succ_data = self.alloc_sat_succ_data(succ_data);
        self.linked_role_sat_succ_data_mut(role_succ_data)
            .succ_node_data_map
            .insert(linked_indi_id, succ_data);
        self.linked_role_sat_succ_data_mut(role_succ_data)
            .set_last_successor_link_data(succ_data);
        succ_data
    }

    /// The roles and per-creation-role required cardinalities of a shared
    /// creation-role list, head first (newest addition first).
    #[inline]
    pub fn creation_roles_with_counts_iter(
        &self,
        list: CreationRoleList,
    ) -> impl Iterator<Item = (NegLink<RoleId>, Cint64)> + '_ {
        let mut cursor = list;
        std::iter::from_fn(move || {
            if cursor.is_empty() {
                return None;
            }
            let cell = self
                .sat_succ_creation_role_cells
                .get(Id::new(cursor.0 as Cint64 - 1));
            cursor = cell.next;
            Some((cell.link(), cell.succ_count()))
        })
    }
    /// The roles of a shared creation-role list, head first (the order the
    /// former per-record vector kept: newest addition first).
    #[inline]
    pub fn creation_roles_iter(
        &self,
        list: CreationRoleList,
    ) -> impl Iterator<Item = NegLink<RoleId>> + '_ {
        self.creation_roles_with_counts_iter(list)
            .map(|(link, _)| link)
    }
    /// Owned copy of `(creation_role, required_count)` pairs for callers that
    /// mutate the context while walking the list.
    #[inline]
    pub fn creation_roles_with_counts(
        &self,
        list: CreationRoleList,
    ) -> smallvec::SmallVec<[(NegLink<RoleId>, Cint64); 4]> {
        self.creation_roles_with_counts_iter(list).collect()
    }
    /// An owned copy of a creation-role list, for callers that mutate the
    /// context while they walk it.
    #[inline]
    pub fn creation_roles(&self, list: CreationRoleList) -> CompactCreationRoleLinks {
        let mut out = CompactCreationRoleLinks::new();
        out.extend(self.creation_roles_iter(list));
        out
    }
    /// `creation_roles` of one successor record.
    #[inline]
    pub fn sat_succ_creation_roles(
        &self,
        succ_data: SaturationSuccessorDataId,
    ) -> CompactCreationRoleLinks {
        self.creation_roles(self.sat_succ_data(succ_data).creation_role_linker)
    }
    #[inline]
    fn creation_role_cons(
        &mut self,
        link: NegLink<RoleId>,
        succ_count: Cint64,
        next: CreationRoleList,
    ) -> CreationRoleList {
        let id = self
            .sat_succ_creation_role_cells
            .push(CreationRoleCell::new(link, succ_count, next));
        CreationRoleList(u32::try_from(id.raw + 1).expect("creation-role cell pool fits in u32"))
    }
    /// Build a list holding `links` in order (`links[0]` at the head), each with count 1.
    pub fn creation_role_list_from(&mut self, links: &[NegLink<RoleId>]) -> CreationRoleList {
        links
            .iter()
            .rev()
            .fold(CreationRoleList::EMPTY, |next, &link| {
                self.creation_role_cons(link, 1, next)
            })
    }
    /// Konclude's `initNegLinker(role,false)->append(mCreationRoleLinker)`:
    /// put `link` in front of the record's list with `succ_count`. The rest stays shared.
    pub fn sat_succ_prepend_creation_role_with_count(
        &mut self,
        succ_data: SaturationSuccessorDataId,
        link: NegLink<RoleId>,
        succ_count: Cint64,
    ) {
        let head = self.sat_succ_data(succ_data).creation_role_linker;
        let head = self.creation_role_cons(link, succ_count, head);
        self.sat_succ_data_mut(succ_data).creation_role_linker = head;
    }
    /// Konclude's `initNegLinker(role,false)->append(mCreationRoleLinker)` with count 1.
    pub fn sat_succ_prepend_creation_role(
        &mut self,
        succ_data: SaturationSuccessorDataId,
        link: NegLink<RoleId>,
    ) {
        self.sat_succ_prepend_creation_role_with_count(succ_data, link, 1);
    }
    /// Raise the per-creation-role cardinality of the first active entry for
    /// `role` to `max(old_count, link_count)`, copying only the prefix in front
    /// of it so shared older records keep their original counts.
    fn sat_succ_raise_active_creation_role_count(
        &mut self,
        succ_data: SaturationSuccessorDataId,
        role: RoleId,
        link_count: Cint64,
    ) {
        let head = self.sat_succ_data(succ_data).creation_role_linker;
        let mut prefix: smallvec::SmallVec<[(NegLink<RoleId>, Cint64); 4]> =
            smallvec::SmallVec::new();
        let mut cursor = head;
        while !cursor.is_empty() {
            let cell = *self
                .sat_succ_creation_role_cells
                .get(Id::new(cursor.0 as Cint64 - 1));
            let link = cell.link();
            let count = cell.succ_count();
            if link.target == role && !link.negated {
                if count >= link_count {
                    return;
                }
                let mut new_head = self.creation_role_cons(link, link_count, cell.next);
                for &(front_link, front_count) in prefix.iter().rev() {
                    new_head = self.creation_role_cons(front_link, front_count, new_head);
                }
                self.sat_succ_data_mut(succ_data).creation_role_linker = new_head;
                return;
            }
            prefix.push((link, count));
            cursor = cell.next;
        }
    }
    /// Append `link` at the end of the record's list (test setup), inheriting
    /// `succ_data.succ_count.max(1)` so manual test records stay consistent.
    pub fn sat_succ_push_creation_role(
        &mut self,
        succ_data: SaturationSuccessorDataId,
        link: NegLink<RoleId>,
    ) {
        let default_count = self.sat_succ_data(succ_data).succ_count.max(1);
        let mut links = self.creation_roles_with_counts(self.sat_succ_data(succ_data).creation_role_linker);
        links.push((link, default_count));
        let head = links
            .iter()
            .rev()
            .fold(CreationRoleList::EMPTY, |next, &(l, c)| {
                self.creation_role_cons(l, c, next)
            });
        self.sat_succ_data_mut(succ_data).creation_role_linker = head;
    }
    /// Negate the first non-negated entry for `role` in the record's list.
    /// Konclude flips that linker in place; the port copies the entries in
    /// front of it, so lists shared with older records keep their content.
    /// Returns `true` iff an active entry for `role` was found and negated.
    pub fn sat_succ_negate_first_creation_role(
        &mut self,
        succ_data: SaturationSuccessorDataId,
        role: RoleId,
    ) -> bool {
        let head = self.sat_succ_data(succ_data).creation_role_linker;
        let mut prefix: smallvec::SmallVec<[(NegLink<RoleId>, Cint64); 4]> =
            smallvec::SmallVec::new();
        let mut cursor = head;
        while !cursor.is_empty() {
            let cell = *self
                .sat_succ_creation_role_cells
                .get(Id::new(cursor.0 as Cint64 - 1));
            let link = cell.link();
            let count = cell.succ_count();
            if link.target == role && !link.negated {
                let mut new_head = self.creation_role_cons(
                    NegLink {
                        target: role,
                        negated: true,
                    },
                    count,
                    cell.next,
                );
                for &(front_link, front_count) in prefix.iter().rev() {
                    new_head = self.creation_role_cons(front_link, front_count, new_head);
                }
                self.sat_succ_data_mut(succ_data).creation_role_linker = new_head;
                return true;
            }
            prefix.push((link, count));
            cursor = cell.next;
        }
        false
    }

    /// Port of `CLinkedRoleSaturationSuccessorHash::hasActiveCreationRole`.
    pub fn saturation_successor_data_has_active_creation_role(
        &self,
        succ_data: SaturationSuccessorDataId,
        creation_role: RoleId,
    ) -> bool {
        succ_data.is_some()
            && self
                .creation_roles_iter(self.sat_succ_data(succ_data).creation_role_linker)
                .any(|link| !link.negated && link.target == creation_role)
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::hasActiveLinkedSuccessor`.
    pub fn linked_role_successor_hash_has_active_linked_successor(
        &self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        succ_node: SatNodeId,
        creation_role: Option<RoleId>,
        link_count: Cint64,
    ) -> bool {
        if hash.is_none() || succ_node.is_none() {
            return false;
        }
        let data = self
            .linked_role_sat_succ_hash(hash)
            .get_linked_role_successor_data(role);
        if data.is_none() {
            return false;
        }
        let succ_key = self.sat_successor_key_for_node(succ_node);
        let succ_data = self
            .linked_role_sat_succ_data(data)
            .succ_node_data_map
            .get(&succ_key)
            .copied()
            .unwrap_or(SaturationSuccessorDataId::NONE);
        if succ_data.is_none() {
            return false;
        }
        let succ = self.sat_succ_data(succ_data);
        if succ.active_count < 1 {
            return false;
        }
        match creation_role {
            None => succ.succ_count >= link_count,
            Some(creation_role) => self
                .creation_roles_with_counts_iter(succ.creation_role_linker)
                .any(|(link, count)| {
                    !link.negated && link.target == creation_role && count >= link_count
                }),
        }
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::addExtensionSuccessor`.
    pub fn linked_role_successor_hash_add_extension_successor(
        &mut self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        succ_node: SatNodeId,
        creation_role: RoleId,
        link_count: Cint64,
    ) -> SaturationSuccessorDataId {
        if hash.is_none() || role.is_none() || succ_node.is_none() {
            return SaturationSuccessorDataId::NONE;
        }
        let role_succ_data = self.linked_role_successor_data(hash, role, true);
        let succ_key = self.sat_successor_key_for_node(succ_node);
        let succ_data =
            self.linked_role_successor_data_for_individual_id(role_succ_data, succ_key, true);
        let creation_role_already_exists =
            self.saturation_successor_data_has_active_creation_role(succ_data, creation_role);
        let prev_succ_node = self.sat_succ_data(succ_data).get_successor_individual_node();
        if !creation_role_already_exists {
            self.sat_succ_data_mut(succ_data).active_count += 1;
        }
        {
            let succ_ref = self.sat_succ_data_mut(succ_data);
            succ_ref.extension = true;
            succ_ref.set_successor_individual_node(succ_node);
        }
        if !creation_role_already_exists {
            self.sat_succ_prepend_creation_role_with_count(
                succ_data,
                NegLink {
                    target: creation_role,
                    negated: false,
                },
                link_count,
            );
        } else {
            self.sat_succ_raise_active_creation_role_count(succ_data, creation_role, link_count);
        }
        let old_count = self.sat_succ_data(succ_data).succ_count;
        let link_count_diff = if old_count < link_count {
            link_count - old_count
        } else {
            0
        };
        self.sat_succ_data_mut(succ_data).succ_count += link_count_diff;
        let role_succ_ref = self.linked_role_sat_succ_data_mut(role_succ_data);
        role_succ_ref.succ_count += link_count_diff;
        if !creation_role_already_exists || prev_succ_node != succ_node {
            role_succ_ref.bump_active_successor_epoch();
        }
        succ_data
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::addLinkedSuccessor`.
    pub fn linked_role_successor_hash_add_linked_successor(
        &mut self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        succ_node: SatNodeId,
        creation_role: RoleId,
        link_count: Cint64,
    ) -> SaturationSuccessorDataId {
        if hash.is_none() || role.is_none() || succ_node.is_none() {
            return SaturationSuccessorDataId::NONE;
        }
        let role_succ_data = self.linked_role_successor_data(hash, role, true);
        let succ_key = self.sat_successor_key_for_node(succ_node);
        let succ_data =
            self.linked_role_successor_data_for_individual_id(role_succ_data, succ_key, true);
        let creation_role_already_exists =
            self.saturation_successor_data_has_active_creation_role(succ_data, creation_role);
        let (was_nominal, prev_succ_node) = {
            let succ_ref = self.sat_succ_data(succ_data);
            (succ_ref.value_nominal_connection, succ_ref.get_successor_individual_node())
        };
        if !creation_role_already_exists {
            self.sat_succ_data_mut(succ_data).active_count += 1;
        }
        {
            let succ_ref = self.sat_succ_data_mut(succ_data);
            succ_ref.extension = false;
            succ_ref.value_nominal_connection = false;
            succ_ref.set_successor_individual_node(succ_node);
        }
        if !creation_role_already_exists {
            self.sat_succ_prepend_creation_role_with_count(
                succ_data,
                NegLink {
                    target: creation_role,
                    negated: false,
                },
                link_count,
            );
        } else {
            self.sat_succ_raise_active_creation_role_count(succ_data, creation_role, link_count);
        }
        let old_count = self.sat_succ_data(succ_data).succ_count;
        let link_count_diff = if old_count < link_count {
            link_count - old_count
        } else {
            0
        };
        self.sat_succ_data_mut(succ_data).succ_count += link_count_diff;
        let role_succ_ref = self.linked_role_sat_succ_data_mut(role_succ_data);
        role_succ_ref.succ_count += link_count_diff;
        if !creation_role_already_exists || was_nominal || prev_succ_node != succ_node {
            role_succ_ref.bump_active_successor_epoch();
        }
        succ_data
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::addLinkedVALUESuccessor`.
    pub fn linked_role_successor_hash_add_linked_value_successor(
        &mut self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        nominal_id: Cint64,
        creation_role: RoleId,
    ) -> SaturationSuccessorDataId {
        if hash.is_none() || role.is_none() {
            return SaturationSuccessorDataId::NONE;
        }
        let role_succ_data = self.linked_role_successor_data(hash, role, true);
        let succ_data =
            self.linked_role_successor_data_for_individual_id(role_succ_data, nominal_id, true);
        let creation_role_already_exists =
            self.saturation_successor_data_has_active_creation_role(succ_data, creation_role);
        if !creation_role_already_exists {
            self.sat_succ_data_mut(succ_data).active_count += 1;
        }
        {
            let succ_ref = self.sat_succ_data_mut(succ_data);
            succ_ref.extension = false;
            succ_ref.value_nominal_connection = true;
            succ_ref.value_nominal_id = nominal_id;
            succ_ref.set_successor_individual_node(SatNodeId::NONE);
        }
        if !creation_role_already_exists {
            self.sat_succ_prepend_creation_role_with_count(
                succ_data,
                NegLink {
                    target: creation_role,
                    negated: false,
                },
                1,
            );
        } else {
            self.sat_succ_raise_active_creation_role_count(succ_data, creation_role, 1);
        }
        let old_count = self.sat_succ_data(succ_data).succ_count;
        let link_count_diff = if old_count < 1 { 1 - old_count } else { 0 };
        self.sat_succ_data_mut(succ_data).succ_count += link_count_diff;
        self.linked_role_sat_succ_data_mut(role_succ_data)
            .succ_count += link_count_diff;
        succ_data
    }

    /// Context-threaded port of
    /// `CLinkedRoleSaturationSuccessorHash::deactivateLinkedSuccessor`.
    pub fn linked_role_successor_hash_deactivate_linked_successor(
        &mut self,
        hash: LinkedRoleSaturationSuccessorHashId,
        role: RoleId,
        succ_node: SatNodeId,
        creation_role: RoleId,
    ) -> bool {
        if hash.is_none() || role.is_none() || succ_node.is_none() {
            return false;
        }
        let role_succ_data = self.linked_role_successor_data(hash, role, true);
        let succ_key = self.sat_successor_key_for_node(succ_node);
        let succ_data =
            self.linked_role_successor_data_for_individual_id(role_succ_data, succ_key, false);
        if succ_data.is_none() || self.sat_succ_data(succ_data).active_count <= 0 {
            return false;
        }
        if !self.sat_succ_negate_first_creation_role(succ_data, creation_role) {
            return false;
        }
        self.sat_succ_data_mut(succ_data).active_count -= 1;
        let old_count = self.sat_succ_data(succ_data).succ_count;
        let new_count = if self.sat_succ_data(succ_data).active_count <= 0 {
            0
        } else {
            self.creation_roles_with_counts_iter(self.sat_succ_data(succ_data).creation_role_linker)
                .filter(|(link, _)| !link.negated)
                .map(|(_, count)| count)
                .max()
                .unwrap_or(0)
        };
        self.sat_succ_data_mut(succ_data).succ_count = new_count;
        self.linked_role_sat_succ_data_mut(role_succ_data)
            .succ_count += new_count - old_count;
        true
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::getNominalHandlingData`.
    pub fn sat_node_nominal_handling_data(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SaturationIndividualNodeNominalHandlingDataId {
        let ext = self.sat_node_individual_extension_data(node, create);
        if ext.is_none() {
            return SaturationIndividualNodeNominalHandlingDataId::NONE;
        }
        if self
            .indi_sat_node_ext_data(ext)
            .nominal_handling_data
            .is_none()
            && create
        {
            let mut data = SaturationIndividualNodeNominalHandlingData::new(INVALID);
            data.init_nominal_handling_data(node);
            let data = self.alloc_sat_nominal_handling_data(data);
            self.indi_sat_node_ext_data_mut(ext).nominal_handling_data = data;
        }
        self.indi_sat_node_ext_data(ext).nominal_handling_data
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::getSuccessorConnectedNominalSet(true)`.
    pub fn sat_node_successor_connected_nominal_set(
        &mut self,
        node: SatNodeId,
        create: bool,
    ) -> SuccessorConnectedNominalSetId {
        let nominal_handling = self.sat_node_nominal_handling_data(node, create);
        if nominal_handling.is_none() {
            return SuccessorConnectedNominalSetId::NONE;
        }
        if self
            .sat_nominal_handling_data(nominal_handling)
            .succ_connected_nominal_set
            .is_none()
            && create
        {
            let mut set = SuccessorConnectedNominalSet::new();
            set.init_successor_connected_nominal_set(None);
            let set = self.alloc_nominal_conn_set(set);
            self.sat_nominal_handling_data_mut(nominal_handling)
                .succ_connected_nominal_set = set;
        }
        self.sat_nominal_handling_data(nominal_handling)
            .succ_connected_nominal_set
    }

    /// Context-threaded port of `CIndividualSaturationProcessNode::getSuccessorConnectedNominalSet(false)`.
    pub fn sat_node_successor_connected_nominal_set_existing(
        &mut self,
        node: SatNodeId,
    ) -> SuccessorConnectedNominalSetId {
        self.sat_node_successor_connected_nominal_set(node, false)
    }

    /// Snapshot of `getSuccessorConnectedNominalSet(false)->constBegin/constEnd`.
    pub fn sat_node_successor_connected_nominals(&mut self, node: SatNodeId) -> Vec<Cint64> {
        let set = self.sat_node_successor_connected_nominal_set_existing(node);
        if set.is_some() {
            self.nominal_conn_set(set).iter_snapshot()
        } else {
            Vec::new()
        }
    }

    /// Context-threaded port of `CSuccessorConnectedNominalSet::hasSuccessorConnectedNominal`
    /// for saturation nodes.
    pub fn sat_node_has_successor_connected_nominal(
        &mut self,
        node: SatNodeId,
        nominal_id: Cint64,
    ) -> bool {
        let set = self.sat_node_successor_connected_nominal_set_existing(node);
        set.is_some()
            && self
                .nominal_conn_set(set)
                .has_successor_connected_nominal(nominal_id)
    }

    /// Context-threaded port of
    /// `CIndividualSaturationProcessNode::getSuccessorConnectedNominalSet(true)->addSuccessorConnectedNominal`.
    pub fn sat_node_add_successor_connected_nominal(
        &mut self,
        node: SatNodeId,
        nominal_id: Cint64,
    ) -> bool {
        let set = self.sat_node_successor_connected_nominal_set(node, true);
        set.is_some()
            && self
                .nominal_conn_set_mut(set)
                .add_successor_connected_nominal(nominal_id)
    }

    // --- u15 merge / nominal-expansion satellite trios ---
    arena_accessors!(
        individual_merging_hashes,
        IndividualMergingHash,
        IndividualMergingHashId,
        individual_merging_hash,
        individual_merging_hash_mut,
        alloc_individual_merging_hash
    );
    // Hand-written Arc-COW accessors (see the KONCLUDE-PORT-NOTE[cow] on the
    // `label_sets` field).
    /// Resolve an id to a shared borrow (the `obj->` read path).
    #[inline]
    pub fn succ_role_hash(&self, id: SuccessorRoleHashId) -> &SuccessorRoleHash {
        self.succ_role_hashes.get(Id::new(id.raw)).as_ref()
    }
    /// Resolve an id to a mutable borrow — copy-on-write when shared.
    #[inline]
    pub fn succ_role_hash_mut(&mut self, id: SuccessorRoleHashId) -> &mut SuccessorRoleHash {
        std::sync::Arc::make_mut(self.succ_role_hashes.get_mut_journaled(Id::new(id.raw)))
    }
    /// Pool-allocate a new successor-role hash, returning its stable id.
    #[inline]
    pub fn alloc_succ_role_hash(&mut self, v: SuccessorRoleHash) -> SuccessorRoleHashId {
        Id::new(self.succ_role_hashes.push(std::sync::Arc::new(v)).raw)
    }

    // =======================================================================
    // u15 CONTEXT-THREADED node successor-role / disjoint-role wiring.
    //
    // The PN-3 getters (`get_successor_role_iterator`, `get_successor_iterator`,
    // `has_successor_individual_node_id`, `get_disjoint_successor_role_iterator_id`)
    // are `&self` methods on `IndividualProcessNode`; they cannot resolve the
    // node's `use_succ_role_hash` / `use_disjoint_succ_role_hash` id against the
    // arena, so they return the empty placeholder iterator. These context-threaded
    // siblings DO resolve the id and seed the REAL iterator from the backing hash —
    // the un-defer wave routes the relocation loops through these (the same
    // `ctx.node_*` supersedes-`&mut self`-stub pattern as the W3b lazy-getters).
    // =======================================================================

    /// Context-threaded port of `CIndividualProcessNode::getSuccessorRoleHash(true)`
    /// (lazy-allocate the node's successor-role hash from the pool).
    pub fn node_successor_role_hash(&mut self, node: NodeId) -> SuccessorRoleHashId {
        if self.node(node).succ_role_hash.is_none() {
            let prev = self.node(node).prev_succ_role_hash;
            let new_id = self.alloc_succ_role_hash(SuccessorRoleHash::new());
            if prev.is_some() {
                let taken =
                    std::mem::replace(self.succ_role_hash_mut(prev), SuccessorRoleHash::new());
                self.succ_role_hash_mut(new_id)
                    .init_successor_role_hash(Some(&taken));
                *self.succ_role_hash_mut(prev) = taken;
            } else {
                self.succ_role_hash_mut(new_id)
                    .init_successor_role_hash(None);
            }
            let n = self.node_mut(node);
            n.succ_role_hash = new_id;
            n.use_succ_role_hash = new_id;
        }
        self.node(node).use_succ_role_hash
    }

    /// Whether `node` created `link` (cpp `isCreatorIndividualID`); compared by
    /// individual node id, as a localized node has another arena index.
    pub fn link_created_by(&self, link: EdgeId, node: NodeId) -> bool {
        let creator = self.edge(link).get_creator_individual();
        creator.is_some()
            && self.node(creator).individual_node_id() == self.node(node).individual_node_id()
    }

    /// Context-threaded port of `CIndividualProcessNode::getSuccessorRoleIterator(indiID)`
    /// — seeds the real `SuccessorRoleIterator` from the node's successor-role hash.
    pub fn node_successor_role_iterator(
        &self,
        node: NodeId,
        indi_id: Cint64,
    ) -> SuccessorRoleIterator {
        let hash = self.node(node).use_succ_role_hash;
        if hash.is_none() {
            SuccessorRoleIterator::empty()
        } else {
            self.succ_role_hash(hash)
                .get_successor_role_iterator(indi_id)
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getSuccessorIterator()`.
    pub fn node_successor_iterator(&self, node: NodeId) -> SuccessorIterator {
        let hash = self.node(node).use_succ_role_hash;
        if hash.is_none() {
            SuccessorIterator::empty()
        } else {
            self.succ_role_hash(hash).get_successor_iterator()
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getConnectionSuccessorIterator`.
    pub fn node_connection_successor_iterator(
        &self,
        node: NodeId,
    ) -> ConnectionSuccessorSetIterator {
        let set = self.node(node).use_conn_succ_set;
        if set.is_none() {
            ConnectionSuccessorSetIterator::from_single(Cint64::MIN)
        } else {
            self.conn_succ_set(set).get_connection_successor_iterator()
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getReapplyRoleSuccessorHash(true)`.
    pub fn node_reapply_role_successor_hash(&mut self, node: NodeId) -> RoleSuccHashId {
        if self.node(node).reapply_role_succ_hash.is_none() {
            let prev = self.node(node).prev_reapply_role_succ_hash;
            let new_id = self.alloc_role_succ_hash(ReapplyRoleSuccessorHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.role_succ_hash_mut(prev),
                    ReapplyRoleSuccessorHash::new(INVALID),
                );
                self.role_succ_hash_mut(new_id)
                    .init_role_successor_hash(Some(&taken));
                *self.role_succ_hash_mut(prev) = taken;
            } else {
                self.role_succ_hash_mut(new_id)
                    .init_role_successor_hash(None);
            }
            let n = self.node_mut(node);
            n.reapply_role_succ_hash = new_id;
            n.use_reapply_role_succ_hash = new_id;
        }
        self.node(node).use_reapply_role_succ_hash
    }

    /// Context-threaded port of `CIndividualProcessNode::getReapplyRoleSuccessorHash(false)`.
    pub fn node_reapply_role_successor_hash_existing(&self, node: NodeId) -> RoleSuccHashId {
        self.node(node).use_reapply_role_succ_hash
    }

    /// Context-threaded port of
    /// `CReapplyRoleSuccessorHash::getRoleSuccessorLinkIterator(CRole*, cint64*)`.
    ///
    /// KONCLUDE-PORT-NOTE[ownership]: the hash iterator needs the context-owned
    /// edge arena to snapshot the intrusive `CIndividualLinkEdge` chain.
    pub fn role_succ_hash_role_successor_link_iterator_count(
        &self,
        hash: RoleSuccHashId,
        role: RoleId,
        link_count: Option<&mut Cint64>,
    ) -> RoleSuccessorLinkIterator {
        self.role_succ_hash(hash)
            .get_role_successor_link_iterator_count(&self.edges, role, link_count)
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleSuccessorLinkIterator`.
    pub fn node_role_successor_link_iterator(
        &self,
        node: NodeId,
        role: RoleId,
    ) -> RoleSuccessorLinkIterator {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return RoleSuccessorLinkIterator::empty();
        }
        self.role_succ_hash(hash)
            .get_role_successor_link_iterator(&self.edges, role)
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleSuccessorCount`.
    pub fn node_role_successor_count(&self, node: NodeId, role: RoleId) -> Cint64 {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return 0;
        }
        self.role_succ_hash(hash).get_role_successor_count(role)
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleSuccessorHistoryLinkIterator`.
    pub fn node_role_successor_history_link_iterator(
        &self,
        node: NodeId,
        role: RoleId,
        last_link: EdgeId,
    ) -> RoleSuccessorLinkIterator {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return RoleSuccessorLinkIterator::empty();
        }
        self.role_succ_hash(hash)
            .get_role_successor_history_link_iterator(&self.edges, role, last_link)
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::hasRoleSuccessorToIndividual(CRole*, cint64, bool)`.
    pub fn node_has_role_successor_to_individual_id(
        &mut self,
        source: NodeId,
        role: RoleId,
        destination_indi_id: Cint64,
        locateable: bool,
    ) -> bool {
        self.node_has_role_successor_to_individual_id_min_locate(
            source,
            role,
            destination_indi_id,
            locateable,
            5,
        )
    }

    /// Variant of [`Self::node_has_role_successor_to_individual_id`] that only
    /// materializes the `link_set` hash index when `d.link_count >=
    /// min_locate_count`, avoiding COW clones and `HashMap` allocations on
    /// low-degree nodes while still providing O(1) lookups on high-degree
    /// cardinality fan-out nodes.
    pub fn node_has_role_successor_to_individual_id_min_locate(
        &mut self,
        source: NodeId,
        role: RoleId,
        destination_indi_id: Cint64,
        locateable: bool,
        min_locate_count: Cint64,
    ) -> bool {
        let hash = self.node(source).use_reapply_role_succ_hash;
        if hash.is_none() {
            return false;
        }
        let source_indi_id = self.node(source).individual_node_id();
        let locateable = locateable && self.node(source).reapply_role_succ_hash.is_some();
        let needs_locate = locateable
            && self
                .role_succ_hash(hash)
                .role_successor_data_hash
                .get(&role)
                .is_some_and(|d| {
                    d.link_linker.is_some()
                        && d.link_set.is_none()
                        && d.link_count >= min_locate_count
                });
        if !needs_locate {
            return self
                .role_succ_hash(hash)
                .get_role_successor_to_individual_link_readonly(
                    &self.nodes,
                    &self.edges,
                    role,
                    source_indi_id,
                    destination_indi_id,
                )
                .is_some();
        }
        let ProcessContext {
            ref nodes,
            ref edges,
            ref mut role_succ_hashes,
            ..
        } = *self;
        // Arc-COW split-borrow: `make_mut` deep-copies only when shared.
        std::sync::Arc::make_mut(role_succ_hashes.get_mut_journaled(Id::new(hash.raw)))
            .has_role_successor_to_individual(
                nodes,
                edges,
                role,
                source_indi_id,
                destination_indi_id,
                locateable,
            )
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::getRoleSuccessorToIndividualLink(CRole*, cint64, bool)`.
    pub fn node_get_role_successor_to_individual_link_id(
        &mut self,
        source: NodeId,
        role: RoleId,
        destination_indi_id: Cint64,
        locateable: bool,
    ) -> EdgeId {
        let hash = self.node(source).use_reapply_role_succ_hash;
        if hash.is_none() {
            return EdgeId::NONE;
        }
        let source_indi_id = self.node(source).individual_node_id();
        let locateable = locateable && self.node(source).reapply_role_succ_hash.is_some();
        let ProcessContext {
            ref nodes,
            ref edges,
            ref mut role_succ_hashes,
            ..
        } = *self;
        // Arc-COW split-borrow: `make_mut` deep-copies only when shared.
        std::sync::Arc::make_mut(role_succ_hashes.get_mut_journaled(Id::new(hash.raw)))
            .get_role_successor_to_individual_link(
                nodes,
                edges,
                role,
                source_indi_id,
                destination_indi_id,
                locateable,
            )
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleIterator`.
    pub fn node_role_iterator(&self, node: NodeId) -> RoleSuccessorIterator {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return RoleSuccessorIterator::empty();
        }
        self.role_succ_hash(hash).get_role_iterator()
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleReapplyIterator`.
    pub fn node_role_reapply_iterator(
        &mut self,
        node: NodeId,
        role: RoleId,
        clear_dynamic_reapply_queue: bool,
    ) -> ReapplyQueueIterator {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            ReapplyQueueIterator::empty()
        } else {
            // Write access copies the hash and records it as changed, so take
            // it only if the dynamic queue has something to clear.
            let queue = self
                .role_succ_hash(hash)
                .role_successor_data_hash
                .get(&role)
                .map(|data| data.reapply_queue)
                .unwrap_or_default();
            if clear_dynamic_reapply_queue && queue.dynamic_reapply_des_linker.is_some() {
                return self
                    .role_succ_hash_mut(hash)
                    .get_role_reapply_iterator(role, true);
            }
            ReapplyQueueIterator::new(
                queue.static_reapply_des_linker,
                queue.dynamic_reapply_des_linker,
            )
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::installIndividualLink`.
    ///
    /// Installs `link` into both the node's reapply role-successor hash and the
    /// topology successor-role hash, returning the per-role link count and filling
    /// `reapply_queue_it` with the role queue entries that must be re-fired for the
    /// newly created edge.
    pub fn node_install_individual_link(
        &mut self,
        source: NodeId,
        link: EdgeId,
        reapply_queue_it: &mut ReapplyQueueIterator,
    ) -> Cint64 {
        let role = self.edge(link).get_link_role();
        let destination = self.edge(link).get_destination_individual();
        let dest_id = self.node(destination).individual_node_id();

        let reapply_hash = self.node_reapply_role_successor_hash(source);
        let ProcessContext {
            ref nodes,
            ref mut role_succ_hashes,
            ref mut edges,
            ..
        } = *self;
        // Arc-COW split-borrow: `make_mut` deep-copies only when shared.
        let link_count =
            std::sync::Arc::make_mut(role_succ_hashes.get_mut_journaled(Id::new(reapply_hash.raw)))
                .insert_role_successor_link(nodes, edges, role, link, Some(reapply_queue_it));

        let succ_hash = self.node_successor_role_hash(source);
        self.succ_role_hash_mut(succ_hash)
            .insert_successor_role_link(dest_id, link);
        self.node_mut(source).last_added_link = link;
        link_count
    }

    /// Context-threaded port of `CIndividualProcessNode::installDisjointLink`.
    ///
    /// Installs the negation-disjoint edge into the source node's
    /// `CDisjointSuccessorRoleHash`, keyed by the opposite/destination individual
    /// id and the edge role.
    pub fn node_install_disjoint_link(&mut self, source: NodeId, link: DisjointEdgeId) {
        let destination = self.disjoint_edge(link).get_destination_individual();
        let dest_id = self.node(destination).individual_node_id();
        let disjoint_hash = self.node_disjoint_successor_role_hash(source);
        let ProcessContext {
            ref mut disjoint_succ_role_hashes,
            ref disjoint_edges,
            ..
        } = *self;
        disjoint_succ_role_hashes
            .get_mut_journaled(disjoint_hash)
            .insert_disjoint_successor_role_link(disjoint_edges, dest_id, link);
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::hasNegationDisjointToIndividual(CRole*, cint64)`.
    pub fn node_has_negation_disjoint_to_individual_id(
        &self,
        source: NodeId,
        role: RoleId,
        destination_indi_id: Cint64,
    ) -> bool {
        let hash = self.node(source).use_disjoint_succ_role_hash;
        hash.is_some()
            && self
                .disjoint_succ_role_hash(hash)
                .has_disjoint_successor_role_link(destination_indi_id, role)
    }

    /// Context-threaded port of
    /// `CDisjointSuccessorRoleHash::getDisjointSuccessorRoleLink` for a node.
    pub fn node_disjoint_successor_role_link(
        &self,
        source: NodeId,
        role: RoleId,
        destination_indi_id: Cint64,
    ) -> DisjointEdgeId {
        let hash = self.node(source).use_disjoint_succ_role_hash;
        if hash.is_none() {
            DisjointEdgeId::NONE
        } else {
            self.disjoint_succ_role_hash(hash)
                .get_disjoint_successor_role_link(destination_indi_id, role)
        }
    }

    /// Every individual id adjacent to `node` in the completion graph: the
    /// connection successors (nodes holding links towards `node`), the
    /// destinations of `node`'s own role links, and the destinations of its
    /// stored negation edges. Sorted and deduplicated. The disjoint-role
    /// merge test needs this union: Konclude's connection set alone does not
    /// list the destinations of negation edges stored at `node`.
    pub(crate) fn node_role_neighbor_ids(&self, node: NodeId) -> Vec<Cint64> {
        let mut ids = Vec::new();
        if self.node(node).use_conn_succ_set.is_some() {
            let mut incoming = self.node_connection_successor_iterator(node);
            while incoming.has_next() {
                ids.push(incoming.next_successor_connection_id(true));
            }
        }
        let mut outgoing = self.node_successor_iterator(node);
        while outgoing.has_next() {
            ids.push(outgoing.next_individual_id(true));
        }
        let negative = self.node(node).use_disjoint_succ_role_hash;
        if negative.is_some() {
            ids.extend(self.disjoint_succ_role_hash(negative).successor_ids());
        }
        ids.sort_unstable();
        ids.dedup();
        ids
    }

    /// Context-threaded port of `CIndividualProcessNode::removeDisjointLinks`.
    pub fn node_remove_disjoint_links(&mut self, source: NodeId, succ_indi_id: Cint64) {
        if self.node(source).use_disjoint_succ_role_hash.is_some() {
            let hash = self.node_disjoint_successor_role_hash(source);
            self.disjoint_succ_role_hash_mut(hash)
                .remove_disjoint_successor_role_links(succ_indi_id);
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getRoleReapplyQueue(role,true)`
    /// followed by `CReapplyQueue::addReapplyConceptDescriptor`.
    /// True when `node`'s static reapply queue of `role` already holds a
    /// descriptor for `concept_descriptor` with `processing_restriction`.
    pub fn node_role_static_reapply_contains(
        &self,
        node: NodeId,
        role: RoleId,
        concept_descriptor: ConDescId,
        processing_restriction: Cint64,
    ) -> bool {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return false;
        }
        let Some(data) = self.role_succ_hash(hash).role_successor_data_hash.get(&role) else {
            return false;
        };
        let mut it = data.reapply_queue.static_reapply_des_linker;
        let mut walked = 0usize;
        while it.is_some() && walked <= self.reapply_con_descs.len() {
            let des = self.reapply_con_desc(it);
            if des.data == concept_descriptor && des.processing_restriction == processing_restriction {
                return true;
            }
            it = des.next;
            walked += 1;
        }
        false
    }

    pub fn node_add_role_reapply_concept_descriptor(
        &mut self,
        node: NodeId,
        role: RoleId,
        reapply_con_desc: ReapplyConceptDescriptorId,
    ) {
        if reapply_con_desc.is_none() {
            return;
        }
        let hash = self.node_reapply_role_successor_hash(node);
        let static_descriptor = self
            .reapply_con_desc(reapply_con_desc)
            .is_static_descriptor();
        let previous_head = {
            let queue = self
                .role_succ_hash_mut(hash)
                .get_role_reapply_queue(role, true)
                .expect("create=true must return a role reapply queue");
            if static_descriptor {
                queue.static_reapply_des_linker
            } else {
                queue.dynamic_reapply_des_linker
            }
        };
        self.reapply_con_desc_mut(reapply_con_desc).next = previous_head;
        let queue = self
            .role_succ_hash_mut(hash)
            .get_role_reapply_queue(role, true)
            .expect("create=true must return a role reapply queue");
        if static_descriptor {
            queue.static_reapply_des_linker = reapply_con_desc;
        } else {
            queue.dynamic_reapply_des_linker = reapply_con_desc;
        }
    }

    /// Context-threaded port of `CReapplyQueue::hasConceptDescriptor` for a node's
    /// role-keyed queue.
    pub fn node_role_reapply_queue_has_concept_descriptor(
        &self,
        node: NodeId,
        role: RoleId,
        concept_descriptor: ConDescId,
    ) -> bool {
        let hash = self.node(node).use_reapply_role_succ_hash;
        if hash.is_none() {
            return false;
        }
        if let Some(data) = self
            .role_succ_hash(hash)
            .role_successor_data_hash
            .get(&role)
        {
            data.reapply_queue
                .has_concept_descriptor(self, concept_descriptor)
        } else {
            false
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::hasSuccessorIndividualNode(indiID)`.
    pub fn node_has_successor_individual_node(&self, node: NodeId, indi_id: Cint64) -> bool {
        let hash = self.node(node).use_succ_role_hash;
        if hash.is_none() {
            false
        } else {
            self.succ_role_hash(hash)
                .has_successor_individual_node(indi_id)
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getDisjointSuccessorRoleIterator(succIndiId)`
    /// — seeds the real `distinct::DisjointSuccessorRoleIterator` from the node's
    /// disjoint-successor-role hash (already a real port in `process::distinct`).
    pub fn node_disjoint_successor_role_iterator(
        &self,
        node: NodeId,
        succ_indi_id: Cint64,
    ) -> DisjointSuccessorRoleIterator {
        let hash = self.node(node).use_disjoint_succ_role_hash;
        if hash.is_none() {
            DisjointSuccessorRoleIterator::new()
        } else {
            self.disjoint_succ_role_hash(hash)
                .get_disjoint_role_iterator(succ_indi_id)
        }
    }

    // =======================================================================
    // W3b CONTEXT-THREADED node lazy-getters (the `&mut self` C++
    // `getX()`-allocates-a-satellite keystone).
    //
    // In Konclude these are `CIndividualProcessNode::getX(bool create)` methods
    // that, on first access, bump-allocate a node-owned satellite from the task
    // pool (`if (!mX) { mX = new CX(mProcessContext); mX->initX(mPrevX); mUseX = mX; }`)
    // and return `mUseX`. In the arena port the allocation needs the
    // `ProcessContext` arena, which the `&mut self` node method cannot reach, so
    // the create path is lifted here as a context method threaded by `NodeId`.
    // These always allocate-if-absent (the C++ `create == true` path); the
    // `create == false` read is just `ctx.node(id).use_X`. The old `&mut self`
    // stub getters in `pn3`/`pn6` are superseded by these (see their `//
    // superseded by ctx.node_*` markers) — the un-defer wave calls these.
    //
    // KONCLUDE-PORT-NOTE[ownership]: the satellite and its `mPrev…` parent live in
    // the SAME arena, so `init…(prev)` cannot borrow both at once; the parent is
    // lifted out with `mem::replace` (a default placeholder), the new satellite is
    // initialised against it, then the parent is restored. Observable content is
    // identical; only the transient placeholder differs (single-threaded test).
    // =======================================================================

    /// Context-threaded port of `CIndividualProcessNode::getConnectionSuccessorSet(true)`.
    pub fn node_connection_successor_set(&mut self, node: NodeId) -> ConnectionSuccessorSetId {
        if self.node(node).conn_succ_set.is_none() {
            let prev = self.node(node).prev_conn_succ_set;
            let new_id = self.alloc_conn_succ_set(ConnectionSuccessorSet::new());
            if prev.is_some() {
                let taken =
                    std::mem::replace(self.conn_succ_set_mut(prev), ConnectionSuccessorSet::new());
                self.conn_succ_set_mut(new_id)
                    .init_connection_successor_set(Some(&taken));
                *self.conn_succ_set_mut(prev) = taken;
            } else {
                self.conn_succ_set_mut(new_id)
                    .init_connection_successor_set(None);
            }
            let n = self.node_mut(node);
            n.conn_succ_set = new_id;
            n.use_conn_succ_set = new_id;
        }
        self.node(node).use_conn_succ_set
    }

    /// Context-threaded port of `CIndividualProcessNode::getConnectionSuccessorSet(false)`.
    pub fn node_connection_successor_set_existing(&self, node: NodeId) -> ConnectionSuccessorSetId {
        self.node(node).use_conn_succ_set
    }

    /// Context-threaded port of `CIndividualProcessNode::getSuccessorNominalConnectionSet(true)`.
    pub fn node_successor_nominal_connection_set(
        &mut self,
        node: NodeId,
    ) -> SuccessorConnectedNominalSetId {
        if self.node(node).loc_nominal_connection_set.is_none() {
            let prev = self.node(node).use_nominal_connection_set;
            let new_id = self.alloc_nominal_conn_set(SuccessorConnectedNominalSet::new());
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.nominal_conn_set_mut(prev),
                    SuccessorConnectedNominalSet::new(),
                );
                self.nominal_conn_set_mut(new_id)
                    .init_successor_connected_nominal_set(Some(&taken));
                *self.nominal_conn_set_mut(prev) = taken;
            } else {
                self.nominal_conn_set_mut(new_id)
                    .init_successor_connected_nominal_set(None);
            }
            let n = self.node_mut(node);
            n.loc_nominal_connection_set = new_id;
            n.use_nominal_connection_set = new_id;
        }
        self.node(node).use_nominal_connection_set
    }

    /// Context-threaded port of `CIndividualProcessNode::getSuccessorNominalConnectionSet(false)`.
    pub fn node_successor_nominal_connection_set_existing(
        &self,
        node: NodeId,
    ) -> SuccessorConnectedNominalSetId {
        self.node(node).use_nominal_connection_set
    }

    /// Context-threaded port of `CIndividualProcessNode::hasSuccessorConnectionToNominal`.
    pub fn node_has_successor_connection_to_nominal(
        &self,
        node: NodeId,
        nominal_id: Cint64,
    ) -> bool {
        let nom_conn_set = self.node_successor_nominal_connection_set_existing(node);
        nom_conn_set.is_some()
            && self
                .nominal_conn_set(nom_conn_set)
                .has_successor_connected_nominal(nominal_id)
    }

    /// Context-threaded port of `CIndividualProcessNode::addSuccessorConnectionToNominal`.
    pub fn node_add_successor_connection_to_nominal(
        &mut self,
        node: NodeId,
        nominal_id: Cint64,
    ) -> bool {
        let nom_conn_set = self.node_successor_nominal_connection_set(node);
        self.nominal_conn_set_mut(nom_conn_set)
            .add_successor_connected_nominal(nominal_id)
    }

    /// Snapshot of `getSuccessorNominalConnectionSet(false)->constBegin/constEnd`.
    pub fn node_successor_connected_nominals(&self, node: NodeId) -> Vec<Cint64> {
        let nom_conn_set = self.node_successor_nominal_connection_set_existing(node);
        if nom_conn_set.is_some() {
            self.nominal_conn_set(nom_conn_set).iter_snapshot()
        } else {
            Vec::new()
        }
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::getSuccessorIndividualATMOSTReactivationData(true)`.
    pub fn node_successor_individual_atmost_reactivation_data(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> ATMOSTReactivationDataId {
        if self
            .node(node)
            .loc_succ_indi_atmost_reactivation_data
            .is_none()
            && create
        {
            let prev = self.node(node).use_succ_indi_atmost_reactivation_data;
            let new_id = self.alloc_successor_individual_atmost_reactivation_data(
                SuccessorIndividualATMOSTReactivationData::default(),
            );
            if prev.is_some() {
                let taken =
                    std::mem::take(self.successor_individual_atmost_reactivation_data_mut(prev));
                self.successor_individual_atmost_reactivation_data_mut(new_id)
                    .init_successor_individual_atmost_reactivation_data(Some(&taken));
                *self.successor_individual_atmost_reactivation_data_mut(prev) = taken;
            } else {
                self.successor_individual_atmost_reactivation_data_mut(new_id)
                    .init_successor_individual_atmost_reactivation_data(None);
            }
            let n = self.node_mut(node);
            n.loc_succ_indi_atmost_reactivation_data = new_id;
            n.use_succ_indi_atmost_reactivation_data = new_id;
        }
        self.node(node).use_succ_indi_atmost_reactivation_data
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::getSuccessorIndividualATMOSTReactivationData(false)`.
    pub fn node_successor_individual_atmost_reactivation_data_existing(
        &self,
        node: NodeId,
    ) -> ATMOSTReactivationDataId {
        self.node(node).use_succ_indi_atmost_reactivation_data
    }

    /// Context-threaded port of `CIndividualProcessNode::getDatatypesValueSpaceData(true)`.
    pub fn node_datatypes_value_space_data(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> DatatypesValueSpaceDataId {
        if self.node(node).loc_datatypes_value_space_data.is_none() && create {
            let prev = self.node(node).use_datatypes_value_space_data;
            let new_id = self.alloc_datatypes_value_space_data(DatatypesValueSpaceData::default());
            if prev.is_some() {
                let taken = std::mem::take(self.datatypes_value_space_data_mut(prev));
                self.datatypes_value_space_data_mut(new_id)
                    .init_datatypes_value_space_data(Some(&taken));
                *self.datatypes_value_space_data_mut(prev) = taken;
            } else {
                self.datatypes_value_space_data_mut(new_id)
                    .init_datatypes_value_space_data(None);
            }
            let n = self.node_mut(node);
            n.loc_datatypes_value_space_data = new_id;
            n.use_datatypes_value_space_data = new_id;
        }
        self.node(node).use_datatypes_value_space_data
    }

    /// Context-threaded port of `CIndividualProcessNode::getDatatypesValueSpaceData(false)`.
    pub fn node_datatypes_value_space_data_existing(
        &self,
        node: NodeId,
    ) -> DatatypesValueSpaceDataId {
        self.node(node).use_datatypes_value_space_data
    }

    /// Context-threaded port of `CIndividualProcessNode::getBlockingFollowSet`.
    pub fn node_blocking_follow_set(
        &mut self,
        node: NodeId,
        create_or_localize: bool,
    ) -> BlockingFollowSetId {
        let needs_alloc = self.node(node).sig_block_follow_set.is_none() && create_or_localize;
        if needs_alloc {
            let prev_set_id = self.node(node).prev_sig_block_follow_set;
            let current_tag = self.used_process_tagger().get_current_blocking_follow_tag();
            let mut new_set = BlockingFollowSet::new();
            if prev_set_id.is_some() {
                let prev_set = self.blocking_follow_set(prev_set_id).clone();
                new_set.init_blocking_follow_set(Some(&prev_set), current_tag);
            } else {
                new_set.init_blocking_follow_set(None, current_tag);
            }
            let new_set_id = self.alloc_blocking_follow_set(new_set);
            let n = self.node_mut(node);
            n.sig_block_follow_set = new_set_id;
            n.use_sig_block_follow_set = new_set_id;
        }
        self.node(node).use_sig_block_follow_set
    }

    /// Context-threaded port of `CIndividualProcessNode::getBlockingFollowSet(false)`.
    pub fn node_blocking_follow_set_existing(&self, node: NodeId) -> BlockingFollowSetId {
        self.node(node).use_sig_block_follow_set
    }

    /// Context-threaded port of `CIndividualProcessNode::hasBlockingFollower`.
    pub fn node_has_blocking_follower(&self, node: NodeId) -> bool {
        let follow_set = self.node_blocking_follow_set_existing(node);
        follow_set.is_some() && !self.blocking_follow_set(follow_set).is_empty()
    }

    /// Port of `getBlockingFollowSet(true)->insert(individualNodeID)`.
    pub fn node_add_blocking_follower(&mut self, node: NodeId, individual_node_id: Cint64) -> bool {
        let follow_set = self.node_blocking_follow_set(node, true);
        self.blocking_follow_set_mut(follow_set)
            .insert(individual_node_id)
    }

    /// Port of `getBlockingFollowSet(true)->remove(individualNodeID)`.
    pub fn node_remove_blocking_follower(
        &mut self,
        node: NodeId,
        individual_node_id: Cint64,
    ) -> bool {
        let follow_set = self.node_blocking_follow_set(node, true);
        self.blocking_follow_set_mut(follow_set)
            .remove(individual_node_id)
    }

    /// Snapshot of `getBlockingFollowSet(false)->constBegin/constEnd`.
    pub fn node_blocking_followers(&self, node: NodeId) -> Vec<Cint64> {
        let follow_set = self.node_blocking_follow_set_existing(node);
        if follow_set.is_some() {
            self.blocking_follow_set(follow_set).iter_snapshot()
        } else {
            Vec::new()
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getIncrementalExpansionData`.
    pub fn node_incremental_expansion_data(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> IncrementalExpansionDataId {
        let needs_alloc = self.node(node).loc_inc_exp_data.is_none() && create;
        if needs_alloc {
            let prev_data_id = self.node(node).use_inc_exp_data;
            let mut new_data = IndividualNodeIncrementalExpansionData::new(INVALID);
            if prev_data_id.is_some() {
                let prev_data = self.inc_exp_data(prev_data_id).clone();
                new_data.init_incremental_expansion_data(Some(&prev_data));
            } else {
                new_data.init_incremental_expansion_data(None);
            }
            let new_data_id = self.alloc_inc_exp_data(new_data);
            let n = self.node_mut(node);
            n.loc_inc_exp_data = new_data_id;
            n.use_inc_exp_data = new_data_id;
        }
        self.node(node).use_inc_exp_data
    }

    /// Context-threaded port of `CIndividualProcessNode::getIncrementalExpansionData(false)`.
    pub fn node_incremental_expansion_data_existing(
        &self,
        node: NodeId,
    ) -> IncrementalExpansionDataId {
        self.node(node).use_inc_exp_data
    }

    /// Context-threaded port of
    /// `CIndividualProcessNode::getNominalCachingLossReactivationData`.
    pub fn node_nominal_caching_loss_reactivation_data(
        &mut self,
        node: NodeId,
        create: bool,
    ) -> NominalCachingLossReactivationDataId {
        if node.is_none() {
            return NominalCachingLossReactivationDataId::NONE;
        }
        if self.node(node).loc_reactivation_data.is_none() && create {
            let prev = self.node(node).use_reactivation_data;
            let nominal_id = self.node(node).individual_node_id();
            let new_id = self.alloc_nominal_caching_loss_reactivation_data(
                NominalCachingLossReactivationData::new(INVALID),
            );
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.nominal_caching_loss_reactivation_data_mut(prev),
                    NominalCachingLossReactivationData::new(INVALID),
                );
                self.nominal_caching_loss_reactivation_data_mut(new_id)
                    .init_nominal_caching_loss_reactivation_data(nominal_id, Some(&taken));
                *self.nominal_caching_loss_reactivation_data_mut(prev) = taken;
            } else {
                self.nominal_caching_loss_reactivation_data_mut(new_id)
                    .init_nominal_caching_loss_reactivation_data(nominal_id, None);
            }
            let n = self.node_mut(node);
            n.loc_reactivation_data = new_id;
            n.use_reactivation_data = new_id;
        }
        self.node(node).use_reactivation_data
    }

    /// Context-threaded port of `CIndividualProcessNode::removeIndividualLink`.
    pub fn node_remove_individual_link(&mut self, node: NodeId, link: EdgeId) {
        let role = self.edge(link).get_link_role();
        let reapply_hash = self.node_reapply_role_successor_hash(node);
        let ProcessContext {
            ref nodes,
            ref mut role_succ_hashes,
            ref mut edges,
            ..
        } = *self;
        // Arc-COW split-borrow: `make_mut` deep-copies only when shared.
        std::sync::Arc::make_mut(role_succ_hashes.get_mut_journaled(Id::new(reapply_hash.raw)))
            .remove_role_successor_link_by_link(nodes, edges, role, link);
    }

    /// Context-threaded port of `CIndividualProcessNode::removeIndividualConnection`.
    pub fn node_remove_individual_connection(&mut self, node: NodeId, indi: NodeId) {
        let indi_id = self.node(indi).individual_node_id();
        if self.node(node).use_succ_role_hash.is_some() {
            let succ_hash = self.node_successor_role_hash(node);
            self.succ_role_hash_mut(succ_hash).remove_successor(indi_id);
        }
        if self.node(node).use_conn_succ_set.is_some() {
            let conn_set = self.node_connection_successor_set(node);
            self.conn_succ_set_mut(conn_set).remove_connection(indi_id);
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getReapplyConceptLabelSet(true)`.
    pub fn node_reapply_concept_label_set(&mut self, node: NodeId) -> LabelSetId {
        if self.node(node).reapply_con_label_set.is_none() {
            let prev = self.node(node).prev_reapply_con_label_set;
            let new_id = self.alloc_label_set(ReapplyConceptLabelSet::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.label_set_mut(prev),
                    ReapplyConceptLabelSet::new(INVALID),
                );
                self.label_set_mut(new_id)
                    .init_concept_label_set(Some((prev, &taken)));
                *self.label_set_mut(prev) = taken;
            } else {
                self.label_set_mut(new_id).init_concept_label_set(None);
            }
            let n = self.node_mut(node);
            n.reapply_con_label_set = new_id;
            n.use_reapply_con_label_set = new_id;
        }
        self.node(node).use_reapply_con_label_set
    }

    fn label_set_additional_alias_map(
        &self,
        alias: LabelSetMapAlias,
    ) -> Option<&HashMap<Cint64, ConceptDescriptorDependencyReapplyData>> {
        let label_set = self.label_set(alias.label_set);
        match alias.which {
            AdditionalMapSlot::Main => Some(&label_set.concept_des_dep_map),
            AdditionalMapSlot::Additional => match &label_set.additional_concept_des_dep_map {
                AdditionalDesDepMapRef::Null => None,
                AdditionalDesDepMapRef::Owned(m) => Some(m),
                AdditionalDesDepMapRef::Shared(next_alias) => {
                    self.label_set_additional_alias_map(*next_alias)
                }
            },
        }
    }

    /// Context-threaded read of `mAdditionalConceptDesDepMap->size()`, following
    /// shared aliases exactly like the C++ raw map pointer.
    pub fn label_set_additional_size(&self, label_set: LabelSetId) -> usize {
        match &self.label_set(label_set).additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Null => 0,
            AdditionalDesDepMapRef::Owned(m) => m.len(),
            AdditionalDesDepMapRef::Shared(alias) => self
                .label_set_additional_alias_map(*alias)
                .map_or(0, |m| m.len()),
        }
    }

    /// Context-threaded read of `mAdditionalConceptDesDepMap->value(conTag)`.
    pub fn label_set_additional_get_cloned(
        &self,
        label_set: LabelSetId,
        con_tag: Cint64,
    ) -> Option<ConceptDescriptorDependencyReapplyData> {
        let clone_data =
            |d: &ConceptDescriptorDependencyReapplyData| ConceptDescriptorDependencyReapplyData {
                concept_descriptor: d.concept_descriptor,
                pos_neg_reapply_queue: d.pos_neg_reapply_queue,
            };
        match &self.label_set(label_set).additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Null => None,
            AdditionalDesDepMapRef::Owned(m) => m.get(&con_tag).map(clone_data),
            AdditionalDesDepMapRef::Shared(alias) => self
                .label_set_additional_alias_map(*alias)
                .and_then(|m| m.get(&con_tag).map(clone_data)),
        }
    }

    /// Visit keys without copying or sorting descriptors. A key may occur in
    /// both maps; callers must resolve shadowing through the normal lookup.
    pub(crate) fn label_set_visit_concept_tags(
        &self,
        label_set: LabelSetId,
        mut visit: impl FnMut(Cint64),
    ) {
        let label = self.label_set(label_set);
        for &tag in label.concept_des_dep_map.keys() {
            visit(tag);
        }
        let additional = match &label.additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Null => None,
            AdditionalDesDepMapRef::Owned(map) => Some(map),
            AdditionalDesDepMapRef::Shared(alias) => self.label_set_additional_alias_map(*alias),
        };
        if let Some(map) = additional {
            for &tag in map.keys() {
                visit(tag);
            }
        }
    }

    /// Visit stored descriptors without a second hash lookup. Additional-map
    /// entries may be shadowed by any local entry, including a queue-only entry
    /// with no descriptor. The caller must apply that shadow rule before using
    /// an additional descriptor. Shared aliases are resolved on every visit.
    pub(crate) fn label_set_visit_stored_descriptors(
        &self, label_set: LabelSetId,
        mut visit: impl FnMut(Cint64, ConDescId, bool),
    ) {
        let label = self.label_set(label_set);
        for (&tag, data) in label.concept_des_dep_map.iter() {
            visit(tag, data.concept_descriptor, false);
        }
        let additional = match &label.additional_concept_des_dep_map {
            AdditionalDesDepMapRef::Null => None,
            AdditionalDesDepMapRef::Owned(map) => Some(map),
            AdditionalDesDepMapRef::Shared(alias) => self.label_set_additional_alias_map(*alias),
        };
        if let Some(map) = additional {
            for (&tag, data) in map { visit(tag, data.concept_descriptor, true); }
        }
    }

    fn label_set_snapshot_sorted_entries(
        m: &HashMap<Cint64, ConceptDescriptorDependencyReapplyData>,
    ) -> Vec<LabelSetMapEntry> {
        let mut entries: Vec<LabelSetMapEntry> = m
            .iter()
            .map(|(k, v)| LabelSetMapEntry {
                key: *k,
                concept_descriptor: v.concept_descriptor,
                pos_neg_reapply_queue: v.pos_neg_reapply_queue,
            })
            .collect();
        // HashMap keys are unique, so an unstable sort yields the same order
        // without the stable sort's scratch allocation.
        entries.sort_unstable_by_key(|e| e.key);
        entries
    }

    /// Context-threaded port of `CReapplyConceptLabelSet::getConceptLabelSetIterator`
    /// that can follow shared additional-map aliases through the label-set arena.
    pub fn label_set_concept_label_set_iterator(
        &self,
        label_set: LabelSetId,
        get_sorted: bool,
        get_dependencies: bool,
        get_all_structure: bool,
    ) -> super::reapply_sat::ReapplyConceptLabelSetIterator {
        let label_set_ref = self.label_set(label_set);
        if get_sorted || get_dependencies || get_all_structure {
            let main = label_set_ref.concept_des_dep_map.sorted_entries();
            let additional = match &label_set_ref.additional_concept_des_dep_map {
                AdditionalDesDepMapRef::Null => Vec::new(),
                AdditionalDesDepMapRef::Owned(m) => Self::label_set_snapshot_sorted_entries(m),
                AdditionalDesDepMapRef::Shared(alias) => self
                    .label_set_additional_alias_map(*alias)
                    .map_or_else(Vec::new, Self::label_set_snapshot_sorted_entries),
            };
            super::reapply_sat::ReapplyConceptLabelSetIterator::new(
                label_set_ref.concept_count,
                ConDescId::NONE,
                main,
                additional,
                !get_all_structure,
            )
        } else {
            super::reapply_sat::ReapplyConceptLabelSetIterator::new(
                label_set_ref.concept_count,
                label_set_ref.concept_des_linker,
                Vec::new(),
                Vec::new(),
                true,
            )
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getConceptReapplyIterator`.
    pub fn node_concept_reapply_iterator(
        &mut self,
        node: NodeId,
        concept: ConceptId,
        concept_negation: bool,
        clear_dynamic_reapply_queue: bool,
    ) -> CondensedReapplyQueueIterator {
        self.node_concept_reapply_iterator_by_tag(
            node,
            concept.raw,
            concept_negation,
            clear_dynamic_reapply_queue,
        )
    }

    /// Context-threaded by-tag port of `CIndividualProcessNode::getConceptReapplyIterator`.
    pub fn node_concept_reapply_iterator_by_tag(
        &mut self,
        node: NodeId,
        con_tag: Cint64,
        concept_negation: bool,
        clear_dynamic_reapply_queue: bool,
    ) -> CondensedReapplyQueueIterator {
        let label_set = self.node(node).use_reapply_con_label_set;
        if label_set.is_none() {
            return CondensedReapplyQueueIterator::new();
        }
        let head = {
            let queue_opt = self
                .label_set_mut(label_set)
                .get_concept_reapply_queue_by_tag(con_tag, false);
            let _ = concept_negation;
            if let Some(queue) = queue_opt {
                let head = queue.dynamic_pos_neg_reapply_des_linker();
                if clear_dynamic_reapply_queue {
                    queue.set_dynamic_pos_neg_reapply_des_linker(
                        CondensedReapplyConceptDescriptorId::NONE,
                    );
                }
                head
            } else {
                CondensedReapplyConceptDescriptorId::NONE
            }
        };
        CondensedReapplyQueueIterator::new_only_positive(self, head, !concept_negation)
    }

    /// Context-threaded port helper for the
    /// `getConceptDescriptorAndReapplyQueue(..., reapplyQueue)` +
    /// `getConceptReapplyIterator(bindingConDes)` sequence when the caller has a
    /// real concept tag. The lookup and queue-head extraction use the same label
    /// set entry; the iterator is built after the label-set borrow is released.
    pub fn node_concept_descriptor_and_reapply_iterator_by_tag(
        &mut self,
        node: NodeId,
        con_tag: Cint64,
        concept_negation: bool,
        clear_dynamic_reapply_queue: bool,
        con_des: &mut ConDescId,
        dep_track_point: &mut TrackPointId,
    ) -> (bool, CondensedReapplyQueueIterator) {
        let label_set = self.node(node).use_reapply_con_label_set;
        if label_set.is_none() {
            *con_des = ConDescId::NONE;
            *dep_track_point = TrackPointId::NONE;
            return (false, CondensedReapplyQueueIterator::new());
        }
        let (contained, head) = {
            let label_set_ref = self.label_set_mut(label_set);
            let mut queue_empty = true;
            let contained = label_set_ref.get_concept_descriptor_and_reapply_queue_state_by_tag(
                con_tag,
                con_des,
                dep_track_point,
                &mut queue_empty,
            );
            let head = if contained && !queue_empty {
                label_set_ref
                    .take_concept_reapply_queue_head_by_tag(con_tag, clear_dynamic_reapply_queue)
            } else {
                CondensedReapplyConceptDescriptorId::NONE
            };
            (contained, head)
        };
        (
            contained,
            CondensedReapplyQueueIterator::new_only_positive(self, head, !concept_negation),
        )
    }

    /// Context-threaded port of `getConceptReapplyQueue(..., true)->addReapplyConceptDescriptor`.
    pub fn node_add_concept_reapply_concept_descriptor(
        &mut self,
        node: NodeId,
        concept: ConceptId,
        concept_negation: bool,
        reapply_con_desc: CondensedReapplyConceptDescriptorId,
    ) {
        self.node_add_concept_reapply_concept_descriptor_by_tag(
            node,
            concept.raw,
            concept_negation,
            reapply_con_desc,
        );
    }

    /// Context-threaded by-tag port of
    /// `getConceptReapplyQueue(..., true)->addReapplyConceptDescriptor`.
    pub fn node_add_concept_reapply_concept_descriptor_by_tag(
        &mut self,
        node: NodeId,
        con_tag: Cint64,
        concept_negation: bool,
        reapply_con_desc: CondensedReapplyConceptDescriptorId,
    ) {
        if reapply_con_desc.is_none() {
            return;
        }
        let label_set = self.node_reapply_concept_label_set(node);
        let previous_head = {
            let queue = self
                .label_set_mut(label_set)
                .get_concept_reapply_queue_by_tag(con_tag, true)
                .expect("create=true must return a concept reapply queue");
            let _ = concept_negation;
            queue.dynamic_pos_neg_reapply_des_linker()
        };
        self.cond_reapply_con_desc_mut(reapply_con_desc).next = previous_head;
        let queue = self
            .label_set_mut(label_set)
            .get_concept_reapply_queue_by_tag(con_tag, true)
            .expect("create=true must return a concept reapply queue");
        queue.set_dynamic_pos_neg_reapply_des_linker(reapply_con_desc);
    }

    /// Context-threaded port of `CCondensedReapplyQueue::hasConceptDescriptor`.
    pub fn node_concept_reapply_queue_has_concept_descriptor(
        &self,
        node: NodeId,
        concept: ConceptId,
        concept_negation: bool,
        concept_descriptor: ConDescId,
    ) -> bool {
        self.node_concept_reapply_queue_has_concept_descriptor_by_tag(
            node,
            concept.raw,
            concept_negation,
            concept_descriptor,
        )
    }

    /// Context-threaded by-tag port of `CCondensedReapplyQueue::hasConceptDescriptor`.
    pub fn node_concept_reapply_queue_has_concept_descriptor_by_tag(
        &self,
        node: NodeId,
        con_tag: Cint64,
        concept_negation: bool,
        concept_descriptor: ConDescId,
    ) -> bool {
        let label_set = self.node(node).use_reapply_con_label_set;
        if label_set.is_none() {
            return false;
        }
        if let Some(data) = self.label_set(label_set).concept_des_dep_map.get(&con_tag) {
            data.pos_neg_reapply_queue
                .has_concept_descriptor(self, concept_descriptor)
        } else {
            let _ = concept_negation;
            false
        }
    }

    /// Context-threaded port of `CIndividualProcessNode::getDistinctHash(true)`.
    pub fn node_distinct_hash(&mut self, node: NodeId) -> DistinctHashId {
        if self.node(node).distinct_hash.is_none() {
            let prev = self.node(node).prev_distinct_hash;
            let new_id = self.alloc_distinct_hash(DistinctHash::new());
            if prev.is_some() {
                let taken = std::mem::replace(self.distinct_hash_mut(prev), DistinctHash::new());
                self.distinct_hash_mut(new_id)
                    .init_distinct_hash(Some(&taken));
                *self.distinct_hash_mut(prev) = taken;
            } else {
                self.distinct_hash_mut(new_id).init_distinct_hash(None);
            }
            let n = self.node_mut(node);
            n.distinct_hash = new_id;
            n.use_distinct_hash = new_id;
        }
        self.node(node).use_distinct_hash
    }

    /// Context-threaded port of `CIndividualProcessNode::getDistinctHash(false)`.
    pub fn node_distinct_hash_existing(&self, node: NodeId) -> DistinctHashId {
        self.node(node).use_distinct_hash
    }

    /// Materialize only the actual compressed pair needed for clash evidence.
    /// Both localized partner hashes receive the same edge and dependency.
    pub fn node_materialize_distinct_edge(&mut self, source: NodeId, destination: NodeId) -> DistinctEdgeId {
        let hash = self.node_distinct_hash_existing(source);
        if hash.is_none() { return DistinctEdgeId::NONE; }
        let destination_id = self.node(destination).individual_node_id();
        if let Some(edge) = self.distinct_hash(hash).materialized_distinct_edge(destination_id) {
            return edge;
        }
        let Some(dependency) = self.distinct_hash(hash)
            .distinct_dependency(destination_id, self.distinct_edges()) else {
            return DistinctEdgeId::NONE;
        };
        let mut edge = DistinctEdge::new();
        edge.init_distinct_edge(source, destination, dependency);
        let edge = self.alloc_distinct_edge(edge);
        let source_id = self.node(source).individual_node_id();
        let source_hash = self.node_distinct_hash(source);
        self.distinct_hash_mut(source_hash).insert_distinct_individual(destination_id, edge);
        let destination_hash = self.node_distinct_hash(destination);
        self.distinct_hash_mut(destination_hash).insert_distinct_individual(source_id, edge);
        edge
    }

    /// Install one shared all-different group in all member views. Duplicate
    /// process IDs defer to explicit pairs, which preserve self-inequality.
    pub fn nodes_install_distinct_group(&mut self, nodes: &[NodeId], dependency: TrackPointId) -> bool {
        use super::distinct_group::DistinctGroup;
        if nodes.len() < 2 { return false; }
        let members: Vec<_> = nodes.iter().map(|node| self.node(*node).individual_node_id()).collect();
        let group = DistinctGroup::new(members, dependency);
        if group.members().len() != nodes.len() { return false; }
        for &node in nodes {
            let hash = self.node_distinct_hash_existing(node);
            if hash.is_some() && !self.distinct_hash(hash)
                .can_install_distinct_group(self.node(node).individual_node_id(), &group) { return false; }
        }
        for &node in nodes {
            let owner = self.node(node).individual_node_id();
            let hash = self.node_distinct_hash(node);
            assert!(self.distinct_hash_mut(hash).install_distinct_group(owner, group.clone()));
        }
        true
    }

    /// Context-threaded port of `CIndividualProcessNode::getDisjointSuccessorRoleHash(true)`.
    pub fn node_disjoint_successor_role_hash(
        &mut self,
        node: NodeId,
    ) -> DisjointSuccessorRoleHashId {
        if self.node(node).disjoint_succ_role_hash.is_none() {
            let prev = self.node(node).prev_disjoint_succ_role_hash;
            let new_id = self.alloc_disjoint_succ_role_hash(DisjointSuccessorRoleHash::new());
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.disjoint_succ_role_hash_mut(prev),
                    DisjointSuccessorRoleHash::new(),
                );
                self.disjoint_succ_role_hash_mut(new_id)
                    .init_disjoint_successor_role_hash(Some(&taken));
                *self.disjoint_succ_role_hash_mut(prev) = taken;
            } else {
                self.disjoint_succ_role_hash_mut(new_id)
                    .init_disjoint_successor_role_hash(None);
            }
            let n = self.node_mut(node);
            n.disjoint_succ_role_hash = new_id;
            n.use_disjoint_succ_role_hash = new_id;
        }
        self.node(node).use_disjoint_succ_role_hash
    }

    /// Context-threaded port of `CIndividualProcessNode::getConceptVariableBindingPathSetHash(true)`.
    pub fn node_concept_variable_binding_path_set_hash(
        &mut self,
        node: NodeId,
    ) -> ConceptVariableBindingPathSetHashId {
        if self.node(node).concept_var_bind_path_set_hash.is_none() {
            let prev = self.node(node).prev_concept_var_bind_path_set_hash;
            let new_id = self
                .alloc_con_var_bind_path_set_hash(ConceptVariableBindingPathSetHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.con_var_bind_path_set_hash_mut(prev),
                    ConceptVariableBindingPathSetHash::new(INVALID),
                );
                self.con_var_bind_path_set_hash_mut(new_id)
                    .init_concept_variable_binding_path_set_hash(Some(&taken));
                *self.con_var_bind_path_set_hash_mut(prev) = taken;
            } else {
                self.con_var_bind_path_set_hash_mut(new_id)
                    .init_concept_variable_binding_path_set_hash(None);
            }
            let n = self.node_mut(node);
            n.concept_var_bind_path_set_hash = new_id;
            n.use_concept_var_bind_path_set_hash = new_id;
        }
        self.node(node).use_concept_var_bind_path_set_hash
    }

    /// Context-threaded port of `CIndividualProcessNode::getConceptPropagationBindingSetHash(true)`.
    pub fn node_concept_propagation_binding_set_hash(
        &mut self,
        node: NodeId,
    ) -> ConceptPropagationBindingSetHashId {
        if self.node(node).concept_prop_binding_set_hash.is_none() {
            let prev = self.node(node).prev_concept_prop_binding_set_hash;
            let new_id = self
                .alloc_con_prop_binding_set_hash(ConceptPropagationBindingSetHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.con_prop_binding_set_hash_mut(prev),
                    ConceptPropagationBindingSetHash::new(INVALID),
                );
                self.con_prop_binding_set_hash_mut(new_id)
                    .init_concept_propagation_binding_set_hash(Some(&taken));
                *self.con_prop_binding_set_hash_mut(prev) = taken;
            } else {
                self.con_prop_binding_set_hash_mut(new_id)
                    .init_concept_propagation_binding_set_hash(None);
            }
            let n = self.node_mut(node);
            n.concept_prop_binding_set_hash = new_id;
            n.use_concept_prop_binding_set_hash = new_id;
        }
        self.node(node).use_concept_prop_binding_set_hash
    }

    /// Context-threaded port of `CIndividualProcessNode::getConceptRepresentativePropagationSetHash(true)`.
    pub fn node_concept_representative_propagation_set_hash(
        &mut self,
        node: NodeId,
    ) -> ConceptRepresentativePropagationSetHashId {
        if self.node(node).concept_rep_prop_set_hash.is_none() {
            let prev = self.node(node).prev_concept_rep_prop_set_hash;
            let new_id = self
                .alloc_con_rep_prop_set_hash(ConceptRepresentativePropagationSetHash::new(INVALID));
            if prev.is_some() {
                let taken = std::mem::replace(
                    self.con_rep_prop_set_hash_mut(prev),
                    ConceptRepresentativePropagationSetHash::new(INVALID),
                );
                self.con_rep_prop_set_hash_mut(new_id)
                    .init_concept_representative_propagation_set_hash(Some(&taken));
                *self.con_rep_prop_set_hash_mut(prev) = taken;
            } else {
                self.con_rep_prop_set_hash_mut(new_id)
                    .init_concept_representative_propagation_set_hash(None);
            }
            let n = self.node_mut(node);
            n.concept_rep_prop_set_hash = new_id;
            n.use_concept_rep_prop_set_hash = new_id;
        }
        self.node(node).use_concept_rep_prop_set_hash
    }
}

impl Default for ProcessContext {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    /// The class tests read the backward links and the universals to repeat
    /// per role of a finished saturation; freeing them stopped the worker on
    /// the first such read (index into an empty table).
    #[test]
    fn released_worktables_keep_what_class_tests_read() {
        let mut ctx = ProcessContext::new();
        let link = ctx.alloc_backward_sat_prop_link(Default::default());
        let desc = ctx.alloc_backward_sat_prop_reapply_desc(Default::default());
        ctx.release_saturation_worktables();
        assert!(ctx.saturation_worktables_released());
        assert_eq!(ctx.backward_sat_prop_link_count(), 1);
        assert_eq!(ctx.backward_sat_prop_reapply_desc_count(), 1);
        let _ = ctx.backward_sat_prop_link(link);
        let _ = ctx.backward_sat_prop_reapply_desc(desc);
    }

    use super::super::databox::ProcessingDataBox;
    use super::super::grounding_hash::{
        ConceptNominalSchemaGroundingData, ConceptNominalSchemaGroundingHash,
    };
    use super::super::individual_process_linker::IndividualProcessNodeLinker;
    use super::super::representative::{
        RepresentativeVariableBindingPathHash, RepresentativeVariableBindingPathSetData,
        RepresentativeVariableBindingPathSetHash,
    };
    use super::super::varbind::{
        VariableBindingPath, VariableBindingPathMergingHash, VariableBindingPathMergingHashData,
    };
    use super::*;

    /// Bitset role membership of interned role-linker chains equals a walk of
    /// each chain, for heads queried in any order and for role ids on both
    /// sides of the bitset limit.
    #[test]
    fn interned_role_linker_membership_matches_chain_walk() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut heads = vec![RoleSaturationProcessLinkerId::NONE];
        for _ in 0..400 {
            let parent = heads[(next() % heads.len() as u64) as usize];
            let raw = if next() % 10 == 0 { 4000 + next() % 300 } else { next() % 40 };
            let head = ctx.intern_copying_initializing_role_process_linker(RoleId::new(raw as Cint64), parent);
            heads.push(head);
        }
        let walk = |ctx: &ProcessContext, mut head: RoleSaturationProcessLinkerId, role: RoleId| {
            while head.is_some() {
                if ctx.role_sat_proc_linker(head).get_role() == role {
                    return true;
                }
                head = ctx.role_sat_proc_linker(head).get_next();
            }
            false
        };
        for _ in 0..4000 {
            let head = heads[(next() % heads.len() as u64) as usize];
            let raw = if next() % 10 == 0 { 4000 + next() % 300 } else { next() % 40 };
            let role = RoleId::new(raw as Cint64);
            let expected = walk(&ctx, head, role);
            assert_eq!(ctx.copying_initializing_role_linker_contains(head, role), expected);
        }
    }

    /// docs/HYBRID-CB-HT.md §16: a spine journal epoch restores marks on
    /// pre-existing track points and drops track points allocated inside it,
    /// and nested journals unwind independently.
    #[test]
    fn spine_journal_epoch_restores_marks_and_drops_new_entries() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let base = ctx.alloc_track_point(DependencyTrackPoint::new(DependencyId::NONE));
        ctx.push_spine_journal_epoch();
        let leaf = ctx.alloc_track_point(DependencyTrackPoint::new(DependencyId::NONE));
        ctx.track_point_mut(base).clashed_irrelevant = true;
        ctx.push_spine_journal_epoch();
        ctx.track_point_mut(base).relevant_flag = true;
        ctx.track_point_mut(leaf).clashed_irrelevant = true;
        let job = ctx.alloc_track_point(DependencyTrackPoint::new(DependencyId::NONE));
        assert_eq!(job.index(), 2);
        ctx.pop_spine_journal_epoch();
        assert_eq!(ctx.spine_lens()[0], 2);
        assert!(ctx.track_point(base).clashed_irrelevant);
        assert!(!ctx.track_point(base).relevant_flag);
        assert!(!ctx.track_point(leaf).clashed_irrelevant);
        ctx.pop_spine_journal_epoch();
        assert_eq!(ctx.spine_lens()[0], 1);
        assert!(!ctx.track_point(base).clashed_irrelevant);
    }

    /// docs/HYBRID-CB-HT.md section 30.2: what counts as a change of a node of
    /// the retained base. A read of a reapply queue, an index of links that a
    /// lookup builds, and an entry in the list of blocked nodes do not; a new
    /// node, link, reapply entry, flag or label does.
    #[test]
    fn nodes_changed_since_base_ignore_reads_but_see_every_change() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let role = RoleId::new(3);
        let nodes: Vec<NodeId> = (0..8)
            .map(|id| {
                let mut n = IndividualProcessNode::new(Id::NONE);
                n.set_individual_node_id(id + 1);
                ctx.alloc_node(n)
            })
            .collect();
        let link = |ctx: &mut ProcessContext, from: NodeId, to: NodeId| {
            let mut edge = IndividualLinkEdge::new();
            edge.init_individual_link_edge(from, from, to, role, Id::NONE);
            let edge = ctx.alloc_edge(edge);
            ctx.node_install_individual_link(from, edge, &mut ReapplyQueueIterator::empty());
            edge
        };
        let links: Vec<EdgeId> = nodes[1..7].iter().map(|&to| link(&mut ctx, nodes[0], to)).collect();
        let label = ctx.node_reapply_concept_label_set(nodes[2]);
        let base_count = ctx.node_count();
        let base_depth = ctx.branch_epoch_depth();
        let owners = ctx.satellite_owners();
        let changed = |ctx: &ProcessContext| {
            let mut out: Vec<usize> = ctx
                .nodes_changed_since_retained_base(&owners, base_count, base_depth)
                .into_iter()
                .map(|node| node.index())
                .collect();
            out.sort_unstable();
            out.dedup();
            out
        };
        // Runs one job in two nested epochs and undoes it.
        let after = |ctx: &mut ProcessContext, job: &dyn Fn(&mut ProcessContext)| {
            ctx.push_branch_epoch();
            // A harmless write first: the comparison must use the oldest save.
            ctx.node_mut(nodes[5]).add_blocked_individuals_linker(vec![nodes[6]]);
            ctx.push_branch_epoch();
            job(ctx);
            let out = changed(ctx);
            ctx.pop_branch_epoch();
            ctx.pop_branch_epoch();
            assert!(changed(ctx).is_empty());
            out
        };

        assert!(after(&mut ctx, &|ctx| {
            ctx.node_role_reapply_iterator(nodes[0], role, false);
            ctx.node_role_reapply_iterator(nodes[0], role, true);
            assert!(!ctx.role_succ_hashes.has_saves_below_since_depth(usize::MAX, base_depth));
            // More than four links: the lookup builds an index.
            let hash = ctx.node(nodes[0]).use_reapply_role_succ_hash;
            assert!(ctx.node_has_role_successor_to_individual_id(nodes[0], role, 4, true));
            assert!(ctx.role_succ_hash(hash).role_successor_data_hash[&role].link_set.is_some());
            assert!(ctx.role_succ_hashes.has_saves_below_since_depth(usize::MAX, base_depth));
        })
        .is_empty());

        let removed = after(&mut ctx, &|ctx| ctx.node_remove_individual_link(nodes[0], links[2]));
        assert!(removed.contains(&0), "{removed:?}");
        let added = after(&mut ctx, &|ctx| {
            link(ctx, nodes[0], nodes[7]);
        });
        assert!(added.contains(&0), "{added:?}");
        let swapped = after(&mut ctx, &|ctx| {
            ctx.node_remove_individual_link(nodes[0], links[2]);
            link(ctx, nodes[0], nodes[7]);
        });
        assert!(swapped.contains(&0), "same count, another link: {swapped:?}");
        let queued = after(&mut ctx, &|ctx| {
            let hash = ctx.node(nodes[0]).use_reapply_role_succ_hash;
            ctx.role_succ_hash_mut(hash)
                .get_role_reapply_queue(role, true)
                .expect("created")
                .dynamic_reapply_des_linker = Id::new(0);
        });
        assert_eq!(queued, vec![0]);
        assert_eq!(
            after(&mut ctx, &|ctx| {
                ctx.node_mut(nodes[5]).add_processing_restriction_flags(
                    IndividualProcessNode::PRF_DIRECTBLOCKED,
                );
            }),
            vec![5]
        );
        assert_eq!(
            after(&mut ctx, &|ctx| {
                ctx.label_set_mut(label);
            }),
            vec![2]
        );
        assert_eq!(
            after(&mut ctx, &|ctx| {
                ctx.alloc_node(IndividualProcessNode::new(Id::NONE));
            }),
            vec![8]
        );
    }

    fn backward_source_context(reverse: bool) -> (ProcessContext, SatNodeId) {
        let mut ctx = ProcessContext::new();
        let target = ctx.alloc_sat_node(IndividualSaturationProcessNode::default());
        let source_a = ctx.alloc_sat_node(IndividualSaturationProcessNode::default());
        let source_b = ctx.alloc_sat_node(IndividualSaturationProcessNode::default());
        let source_c = ctx.alloc_sat_node(IndividualSaturationProcessNode::default());
        let links = [
            (RoleId::new(9), source_c),
            (RoleId::new(2), source_b),
            (RoleId::new(9), source_a),
        ];
        if reverse {
            for &(role, source) in links.iter().rev() {
                ctx.sat_node_add_backward_propagation_link(target, role, source);
            }
        } else {
            for &(role, source) in &links {
                ctx.sat_node_add_backward_propagation_link(target, role, source);
            }
        }
        (ctx, target)
    }

    #[test]
    fn backward_saturation_sources_are_canonical_across_insertion_orders() {
        let _test_env = crate::test_env::read();
        let (forward, forward_target) = backward_source_context(false);
        let (reverse, reverse_target) = backward_source_context(true);

        let forward_sources = forward.sat_node_role_backward_source_individuals(forward_target);
        let reverse_sources = reverse.sat_node_role_backward_source_individuals(reverse_target);

        assert_eq!(forward_sources, reverse_sources);
        assert_eq!(
            forward_sources
                .iter()
                .map(|id| id.index())
                .collect::<Vec<_>>(),
            vec![1, 2, 3]
        );
    }

    #[test]
    fn successor_concept_map_dedup_sample_is_order_independent() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        for reverse in [false, true] {
            let mut map = SaturationSuccessorConceptExtensionMap::new();
            let entries = [
                (ConceptId::new(11), false, 101),
                (ConceptId::new(12), true, 102),
            ];
            if reverse {
                for &(concept, negated, tag) in entries.iter().rev() {
                    map.add_extension_concept(concept, negated, tag);
                }
            } else {
                for &(concept, negated, tag) in &entries {
                    map.add_extension_concept(concept, negated, tag);
                }
            }
            ctx.alloc_sat_successor_concept_extension_map(map);
        }
        let mut distinct = SaturationSuccessorConceptExtensionMap::new();
        distinct.add_extension_concept(ConceptId::new(13), false, 103);
        ctx.alloc_sat_successor_concept_extension_map(distinct);

        assert_eq!(
            ctx.saturation_successor_concept_map_dedup_sample(100),
            (3, 2, 5, 3)
        );
    }

    #[test]
    fn successor_concept_map_interning_shares_equal_snapshots_and_detaches_on_write() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut first = SaturationSuccessorConceptExtensionMap::new();
        first.add_extension_concept(ConceptId::new(21), false, 201);
        first.add_extension_concept(ConceptId::new(22), true, 202);
        let first = ctx.alloc_sat_successor_concept_extension_map(first);
        let mut second = SaturationSuccessorConceptExtensionMap::new();
        second.add_extension_concept(ConceptId::new(22), true, 202);
        second.add_extension_concept(ConceptId::new(21), false, 201);
        let second = ctx.alloc_sat_successor_concept_extension_map(second);

        ctx.intern_saturation_successor_concept_map(first);
        ctx.intern_saturation_successor_concept_map(second);
        assert!(std::sync::Arc::ptr_eq(
            &ctx.sat_successor_concept_extension_map(first)
                .concept_extension_map,
            &ctx.sat_successor_concept_extension_map(second)
                .concept_extension_map,
        ));
        assert_eq!(
            ctx.saturation_successor_concept_map_interner_counts(),
            (1, 1)
        );

        assert!(ctx
            .sat_successor_concept_extension_map_mut(second)
            .add_extension_concept(ConceptId::new(23), false, 203));
        assert!(!std::sync::Arc::ptr_eq(
            &ctx.sat_successor_concept_extension_map(first)
                .concept_extension_map,
            &ctx.sat_successor_concept_extension_map(second)
                .concept_extension_map,
        ));
        assert_eq!(
            ctx.sat_successor_concept_extension_map(first)
                .concept_extension_map
                .len(),
            2
        );
        assert_eq!(
            ctx.sat_successor_concept_extension_map(second)
                .concept_extension_map
                .len(),
            3
        );
    }

    #[test]
    fn probe_reset_reuses_transient_capacity_with_fresh_logical_state() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        for _ in 0..32 {
            ctx.alloc_node(IndividualProcessNode::default());
        }
        ctx.push_branch_epoch();
        ctx.alloc_node(IndividualProcessNode::default());
        // Capture the capacity after the branch allocation: that insertion may
        // legitimately grow the vector, and reset must retain the resulting
        // allocation rather than the allocator's earlier growth step.
        let node_capacity = ctx.nodes.capacity();
        ctx.used_mem_man = 17;
        ctx.used_process_stat_gath = 19;
        ctx.used_process_tagger.localization_tag = 23;
        ctx.used_process_tagger.processing_tag = 29;

        ctx.reset_for_probe_preserving_capacity(false);

        assert_eq!(ctx.node_count(), 0);
        assert_eq!(ctx.branch_epoch_depth(), 0);
        assert!(!ctx.nodes.epoch_open());
        assert_eq!(ctx.nodes.capacity(), node_capacity);
        assert_eq!(ctx.used_mem_man, INVALID);
        assert_eq!(ctx.used_process_stat_gath, INVALID);
        assert_eq!(ctx.used_process_tagger.localization_tag, 0);
        assert_eq!(ctx.used_process_tagger.processing_tag, 0);

        let first = ctx.alloc_node(IndividualProcessNode::default());
        assert_eq!(first.index(), 0, "a new probe restarts the node id space");
    }

    #[test]
    fn probe_reset_preserves_only_requested_saturation_state() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut saturation_node = IndividualSaturationProcessNode::default();
        saturation_node.set_individual_id(41);
        let saturation_id = ctx.alloc_sat_node(saturation_node);
        let mut successor_map = SaturationSuccessorConceptExtensionMap::new();
        successor_map.add_extension_concept(ConceptId::new(17), false, 17);
        let successor_map = ctx.alloc_sat_successor_concept_extension_map(successor_map);
        ctx.intern_saturation_successor_concept_map(successor_map);
        ctx.alloc_node(IndividualProcessNode::default());

        let sat_capacity = ctx.sat_nodes.capacity();
        let transient_capacity = ctx.nodes.capacity();

        ctx.reset_for_probe_preserving_capacity(true);

        assert_eq!(ctx.node_count(), 0, "completion nodes are per-probe");
        assert_eq!(ctx.nodes.capacity(), transient_capacity);
        assert_eq!(ctx.sat_node_count(), 1);
        assert_eq!(ctx.sat_node(saturation_id).get_individual_id(), 41);
        assert_eq!(ctx.sat_nodes.capacity(), sat_capacity);
        assert_eq!(
            ctx.saturation_successor_concept_map_interner_counts(),
            (1, 1)
        );

        ctx.reset_for_probe_preserving_capacity(false);

        assert_eq!(ctx.sat_node_count(), 0);
        assert_eq!(ctx.sat_nodes.capacity(), sat_capacity);
        assert_eq!(
            ctx.saturation_successor_concept_map_interner_counts(),
            (0, 0)
        );
        let first = ctx.alloc_sat_node(IndividualSaturationProcessNode::default());
        assert_eq!(first.index(), 0, "discarded saturation ids do not survive");
    }

    #[test]
    fn processing_data_box_grounding_hash_localizes_and_copies_previous_entries() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let mut data = ConceptNominalSchemaGroundingData::new();
        data.set_grounding_concept(ConceptId::new(13))
            .set_grounded_concept(ConceptId::new(17))
            .add_binded_nominal_schema_concept(ConceptId::new(19));

        let mut prev_hash = ConceptNominalSchemaGroundingHash::new(INVALID);
        prev_hash.insert(data.clone());
        let prev_hash_id = ctx.alloc_grounding_hash(prev_hash);
        data_box.use_grounding_hash = prev_hash_id;

        let localized_hash_id =
            ctx.processing_data_box_concept_nominal_schema_grounding_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(data_box.loc_grounding_hash, localized_hash_id);
        assert_eq!(data_box.use_grounding_hash, localized_hash_id);
        assert_eq!(
            ctx.grounding_hash(localized_hash_id)
                .value(&data)
                .expect("copied grounding entry")
                .get_grounded_concept(),
            ConceptId::new(17)
        );
        assert_eq!(
            ctx.grounding_hash(prev_hash_id)
                .value(&data)
                .expect("previous grounding entry restored")
                .get_grounded_concept(),
            ConceptId::new(17)
        );
        assert_eq!(
            ctx.processing_data_box_concept_nominal_schema_grounding_hash(&mut data_box, false),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_marker_individual_node_hash_localizes_and_copies_previous_entries() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let marker_concept = ConceptId::new(23);
        let prev_data = ctx.alloc_marker_indi_node_data(MarkerIndividualNodeData::new(INVALID));
        let mut prev_hash = MarkerIndividualNodeHash::new(INVALID);
        prev_hash.marker_individual_node_hash.insert(
            marker_concept,
            MarkerIndividualNodeHashData {
                marker_indi_node_data: prev_data,
                prev_marker_indi_node_data: prev_data,
            },
        );
        let prev_hash_id = ctx.alloc_marker_indi_node_hash(prev_hash);
        data_box.use_marker_indi_node_hash = prev_hash_id;

        let localized_hash_id =
            ctx.processing_data_box_marker_individual_node_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(data_box.loc_marker_indi_node_hash, localized_hash_id);
        assert_eq!(data_box.use_marker_indi_node_hash, localized_hash_id);

        let copied_data = ctx
            .marker_indi_node_hash(localized_hash_id)
            .marker_individual_node_hash
            .get(&marker_concept)
            .copied()
            .expect("copied marker individual node bucket");
        assert!(copied_data.marker_indi_node_data.is_none());
        assert_eq!(copied_data.prev_marker_indi_node_data, prev_data);

        let prev_bucket = ctx
            .marker_indi_node_hash(prev_hash_id)
            .marker_individual_node_hash
            .get(&marker_concept)
            .copied()
            .expect("previous marker individual node bucket restored");
        assert_eq!(prev_bucket.marker_indi_node_data, prev_data);
        assert_eq!(prev_bucket.prev_marker_indi_node_data, prev_data);
        assert_eq!(
            ctx.processing_data_box_marker_individual_node_hash(&mut data_box, false),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_representative_variable_binding_path_set_hash_localizes_and_copies_previous_entries(
    ) {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let tag = ctx.used_process_tagger().get_current_localization_tag();
        let rep_set_data = ctx.alloc_rep_var_bind_path_set_data(
            RepresentativeVariableBindingPathSetData::new(INVALID, tag),
        );
        ctx.rep_var_bind_path_set_data_mut(rep_set_data)
            .set_representative_id(23)
            .add_key_signature_value(29);
        let key = ctx
            .rep_var_bind_path_set_data(rep_set_data)
            .get_representative_key();
        let prev_hash_id = ctx.alloc_rep_var_bind_path_set_hash(
            RepresentativeVariableBindingPathSetHash::new(INVALID),
        );
        RepresentativeVariableBindingPathSetHash::insert_representative_variable_binding_path_set_data(
            &mut ctx,
            prev_hash_id,
            rep_set_data,
        );
        data_box.use_rep_var_bind_path_set_hash = prev_hash_id;

        let localized_hash_id = ctx
            .processing_data_box_representative_variable_binding_path_set_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(data_box.loc_rep_var_bind_path_set_hash, localized_hash_id);
        assert_eq!(data_box.use_rep_var_bind_path_set_hash, localized_hash_id);

        let localized_bucket = ctx
            .rep_var_bind_path_set_hash(localized_hash_id)
            .map
            .get(&key)
            .copied()
            .expect("copied representative path-set bucket");
        assert_eq!(localized_bucket.use_data_linker, rep_set_data);
        assert!(localized_bucket.loc_data_linker.is_none());

        let prev_bucket = ctx
            .rep_var_bind_path_set_hash(prev_hash_id)
            .map
            .get(&key)
            .copied()
            .expect("previous representative path-set bucket restored");
        assert_eq!(prev_bucket.use_data_linker, rep_set_data);
        assert_eq!(prev_bucket.loc_data_linker, rep_set_data);
        assert_eq!(
            ctx.processing_data_box_representative_variable_binding_path_set_hash(
                &mut data_box,
                false,
            ),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_representative_variable_binding_path_hash_localizes_and_copies_previous_entries(
    ) {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let path = ctx.alloc_vbpath(VariableBindingPath::new());
        ctx.vbpath_mut(path).set_propagation_id(31);
        let prev_hash_id =
            ctx.alloc_rep_var_bind_path_hash(RepresentativeVariableBindingPathHash::new(INVALID));
        let rep_data =
            RepresentativeVariableBindingPathHash::get_representative_variable_binding_path_set_data(
                &mut ctx,
                prev_hash_id,
                path,
                true,
            );
        data_box.use_rep_var_bind_path_hash = prev_hash_id;

        let localized_hash_id =
            ctx.processing_data_box_representative_variable_binding_path_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(data_box.loc_rep_var_bind_path_hash, localized_hash_id);
        assert_eq!(data_box.use_rep_var_bind_path_hash, localized_hash_id);

        let localized_bucket = ctx
            .rep_var_bind_path_hash(localized_hash_id)
            .map
            .get(&31)
            .copied()
            .expect("copied representative path bucket");
        assert_eq!(localized_bucket.use_data_linker, rep_data);
        assert!(localized_bucket.loc_data_linker.is_none());

        let prev_bucket = ctx
            .rep_var_bind_path_hash(prev_hash_id)
            .map
            .get(&31)
            .copied()
            .expect("previous representative path bucket restored");
        assert_eq!(prev_bucket.use_data_linker, rep_data);
        assert_eq!(prev_bucket.loc_data_linker, rep_data);
        assert_eq!(
            ctx.processing_data_box_representative_variable_binding_path_hash(
                &mut data_box,
                false,
            ),
            localized_hash_id
        );
    }

    #[test]
    fn pn3_context_role_successor_wrappers_read_installed_links() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let role = RoleId::new(17);
        let source = ctx.alloc_node(IndividualProcessNode::default());
        let first_dest = ctx.alloc_node(IndividualProcessNode::default());
        let second_dest = ctx.alloc_node(IndividualProcessNode::default());
        ctx.node_mut(source).set_individual_node_id(10);
        ctx.node_mut(first_dest).set_individual_node_id(20);
        ctx.node_mut(second_dest).set_individual_node_id(30);

        let mut first_edge = IndividualLinkEdge::new();
        first_edge.init_individual_link_edge(source, source, first_dest, role, TrackPointId::NONE);
        let first_edge = ctx.alloc_edge(first_edge);
        let mut reapply_it = ReapplyQueueIterator::default();
        assert_eq!(
            ctx.node_install_individual_link(source, first_edge, &mut reapply_it),
            1
        );

        let mut second_edge = IndividualLinkEdge::new();
        second_edge.init_individual_link_edge(
            source,
            source,
            second_dest,
            role,
            TrackPointId::NONE,
        );
        let second_edge = ctx.alloc_edge(second_edge);
        assert_eq!(
            ctx.node_install_individual_link(source, second_edge, &mut reapply_it),
            2
        );

        assert_eq!(ctx.node_role_successor_count(source, role), 2);
        assert_eq!(
            ctx.node_get_role_successor_to_individual_link_id(source, role, 20, true),
            first_edge
        );
        assert_eq!(
            ctx.node_get_role_successor_to_individual_link_id(source, role, 30, true),
            second_edge
        );
        assert!(ctx.node_has_role_successor_to_individual_id(source, role, 20, true));
        assert!(!ctx.node_has_role_successor_to_individual_id(source, role, 40, true));

        let mut it = ctx.node_role_successor_link_iterator(source, role);
        assert_eq!(it.next(true), second_edge);
        assert_eq!(it.next(true), first_edge);
        assert_eq!(it.next(true), EdgeId::NONE);

        let mut history_it =
            ctx.node_role_successor_history_link_iterator(source, role, first_edge);
        assert_eq!(history_it.next(true), second_edge);
        assert_eq!(history_it.next(true), EdgeId::NONE);

        let mut role_it = ctx.node_role_iterator(source);
        assert_eq!(role_it.next(true), role);
        assert_eq!(role_it.next(true), RoleId::NONE);

        let mut successor_ids = Vec::new();
        let mut succ_it = ctx.node_successor_iterator(source);
        while succ_it.has_next() {
            successor_ids.push(succ_it.next_individual_id(true));
        }
        successor_ids.sort();
        assert_eq!(successor_ids, vec![20, 30]);
        assert!(ctx.node_has_successor_individual_node(source, 20));

        let conn_set = ctx.node_connection_successor_set(source);
        ctx.conn_succ_set_mut(conn_set)
            .insert_connection_successor(20)
            .insert_connection_successor(30);
        let mut connection_ids = Vec::new();
        let mut conn_it = ctx.node_connection_successor_iterator(source);
        while conn_it.has_next() {
            connection_ids.push(conn_it.next_successor_connection_id(true));
        }
        connection_ids.sort();
        assert_eq!(connection_ids, vec![20, 30]);

        ctx.node_remove_individual_link(source, first_edge);
        assert_eq!(ctx.node_role_successor_count(source, role), 1);
        assert_eq!(
            ctx.node_get_role_successor_to_individual_link_id(source, role, 20, true),
            EdgeId::NONE
        );
        assert!(
            ctx.node_has_successor_individual_node(source, 20),
            "Konclude removeIndividualLink only updates the reapply-role hash"
        );

        ctx.node_remove_individual_connection(source, first_dest);
        assert!(!ctx.node_has_successor_individual_node(source, 20));
        let mut connection_ids_after = Vec::new();
        let mut conn_it = ctx.node_connection_successor_iterator(source);
        while conn_it.has_next() {
            connection_ids_after.push(conn_it.next_successor_connection_id(true));
        }
        assert_eq!(connection_ids_after, vec![30]);
    }

    #[test]
    fn pn3_context_disjoint_successor_wrappers_install_read_iterate_and_remove() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let role = RoleId::new(23);
        let source = ctx.alloc_node(IndividualProcessNode::default());
        let dest = ctx.alloc_node(IndividualProcessNode::default());
        ctx.node_mut(source).set_individual_node_id(100);
        ctx.node_mut(dest).set_individual_node_id(200);

        assert!(!ctx.node_has_negation_disjoint_to_individual_id(source, role, 200));
        assert_eq!(
            ctx.node_disjoint_successor_role_link(source, role, 200),
            DisjointEdgeId::NONE
        );

        let mut disjoint_edge = DisjointEdge::new();
        disjoint_edge.init_negation_disjoint_edge(source, dest, role, TrackPointId::NONE);
        let disjoint_edge = ctx.alloc_disjoint_edge(disjoint_edge);
        ctx.node_install_disjoint_link(source, disjoint_edge);

        assert!(ctx.node_has_negation_disjoint_to_individual_id(source, role, 200));
        assert_eq!(
            ctx.node_disjoint_successor_role_link(source, role, 200),
            disjoint_edge
        );

        let mut it = ctx.node_disjoint_successor_role_iterator(source, 200);
        assert_eq!(it.get_successor_individual_id(), 200);
        assert_eq!(it.next(true), disjoint_edge);
        assert_eq!(it.next(true), DisjointEdgeId::NONE);

        ctx.node_remove_disjoint_links(source, 200);
        assert!(!ctx.node_has_negation_disjoint_to_individual_id(source, role, 200));
        assert_eq!(
            ctx.node_disjoint_successor_role_link(source, role, 200),
            DisjointEdgeId::NONE
        );
        assert!(!ctx
            .node_disjoint_successor_role_iterator(source, 200)
            .has_next());
    }

    #[test]
    fn processing_data_box_representative_variable_binding_path_joining_key_hash_localizes_and_copies_previous_entries(
    ) {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let bucket_key = 19;
        let joining_key_data = RepresentativeVariableBindingPathJoiningKeyDataId::new(23);
        let mut prev_hash = RepresentativeVariableBindingPathJoiningKeyHash::new(INVALID);
        prev_hash.next_rep_var_bind_path_joining_key_tag = 31;
        prev_hash.map.insert(
            bucket_key,
            vec![RepresentativeVariableBindingPathJoiningKeyHashData {
                var_bind_path_joining_data: joining_key_data,
            }],
        );
        let prev_hash_id = ctx.alloc_rep_var_bind_path_joining_key_hash(prev_hash);
        data_box.use_rep_var_bind_path_joining_key_hash = prev_hash_id;

        let localized_hash_id = ctx
            .processing_data_box_representative_variable_binding_path_joining_key_hash(
                &mut data_box,
                true,
            );

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(
            data_box.loc_rep_var_bind_path_joining_key_hash,
            localized_hash_id
        );
        assert_eq!(
            data_box.use_rep_var_bind_path_joining_key_hash,
            localized_hash_id
        );
        assert_eq!(
            ctx.rep_var_bind_path_joining_key_hash(localized_hash_id)
                .next_rep_var_bind_path_joining_key_tag,
            31
        );
        assert_eq!(
            ctx.rep_var_bind_path_joining_key_hash(localized_hash_id)
                .map[&bucket_key][0]
                .var_bind_path_joining_data,
            joining_key_data
        );
        assert_eq!(
            ctx.rep_var_bind_path_joining_key_hash(prev_hash_id)
                .next_rep_var_bind_path_joining_key_tag,
            31
        );
        assert_eq!(
            ctx.processing_data_box_representative_variable_binding_path_joining_key_hash(
                &mut data_box,
                false,
            ),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_representative_joining_hash_localizes_and_copies_previous_entries() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let key = (3, 5);
        let joining_data = RepresentativeJoiningDataId::new(29);
        let mut prev_hash = RepresentativeJoiningHash::new(INVALID);
        prev_hash.map.insert(
            key,
            RepresentativeJoiningHashData {
                var_bind_path_joining_data: joining_data,
            },
        );
        let prev_hash_id = ctx.alloc_rep_joining_hash(prev_hash);
        data_box.use_rep_joining_hash = prev_hash_id;

        let localized_hash_id =
            ctx.processing_data_box_representative_joining_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(data_box.loc_rep_joining_hash, localized_hash_id);
        assert_eq!(data_box.use_rep_joining_hash, localized_hash_id);
        assert_eq!(
            ctx.rep_joining_hash(localized_hash_id).map[&key].var_bind_path_joining_data,
            joining_data
        );
        assert_eq!(
            ctx.rep_joining_hash(prev_hash_id).map[&key].var_bind_path_joining_data,
            joining_data
        );
        assert_eq!(
            ctx.processing_data_box_representative_joining_hash(&mut data_box, false),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_variable_binding_path_merging_hash_localizes_and_copies_previous_entries(
    ) {
        let _test_env = crate::test_env::write();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let key = (7, 11);
        let merged_path = VarBindingPathId::new(31);
        let mut prev_hash = VariableBindingPathMergingHash::new(INVALID);
        prev_hash.map.insert(key, {
            let mut data = VariableBindingPathMergingHashData::new();
            data.set_variable_binding_path(merged_path);
            data
        });
        let prev_hash_id = ctx.alloc_vbpath_merging_hash(prev_hash);
        data_box.use_var_binding_path_merging_hash = prev_hash_id;

        let localized_hash_id =
            ctx.processing_data_box_variable_binding_path_merging_hash(&mut data_box, true);

        assert!(localized_hash_id.is_some());
        assert_ne!(localized_hash_id, prev_hash_id);
        assert_eq!(
            data_box.loc_var_binding_path_merging_hash,
            localized_hash_id
        );
        assert_eq!(
            data_box.use_var_binding_path_merging_hash,
            localized_hash_id
        );
        assert_eq!(
            ctx.vbpath_merging_hash(localized_hash_id)
                .map
                .get(&key)
                .expect("copied variable-binding path merging entry")
                .get_variable_binding_path(),
            merged_path
        );
        assert_eq!(
            ctx.vbpath_merging_hash(prev_hash_id)
                .map
                .get(&key)
                .expect("previous variable-binding path merging entry restored")
                .get_variable_binding_path(),
            merged_path
        );
        assert_eq!(
            ctx.processing_data_box_variable_binding_path_merging_hash(&mut data_box, false),
            localized_hash_id
        );
    }

    #[test]
    fn processing_data_box_signature_blocking_candidate_hash_creates_from_previous_hash() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let mut prev_hash = SignatureBlockingCandidateHash::new(INVALID);
        prev_hash.insert_signature_blocking_candidates(41, vec![3, 5]);
        let prev_hash_id = ctx.alloc_sig_block_cand_hash(prev_hash);
        data_box.prev_signature_blocking_candidate_hash = prev_hash_id;

        let created_hash_id =
            ctx.processing_data_box_signature_blocking_candidate_hash(&mut data_box, true);

        assert!(created_hash_id.is_some());
        assert_ne!(created_hash_id, prev_hash_id);
        assert_eq!(data_box.signature_blocking_candidate_hash, created_hash_id);
        assert_eq!(
            data_box.use_signature_blocking_candidate_hash,
            created_hash_id
        );
        assert_eq!(
            ctx.sig_block_cand_hash(created_hash_id)
                .get_blocking_candidates_count(41),
            2
        );
        assert_eq!(
            ctx.sig_block_cand_hash(prev_hash_id)
                .get_blocking_candidates_count(41),
            2
        );
        assert_eq!(
            ctx.processing_data_box_signature_blocking_candidate_hash(&mut data_box, false),
            created_hash_id
        );
    }

    #[test]
    fn processing_data_box_signature_nominal_delaying_candidate_hash_creates_from_previous_hash() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let mut prev_hash = SignatureBlockingCandidateHash::new(INVALID);
        prev_hash.insert_signature_blocking_candidates(43, vec![7, 11, 13]);
        let prev_hash_id = ctx.alloc_sig_block_cand_hash(prev_hash);
        data_box.prev_signature_nominal_delaying_candidate_hash = prev_hash_id;

        let created_hash_id =
            ctx.processing_data_box_signature_nominal_delaying_candidate_hash(&mut data_box, true);

        assert!(created_hash_id.is_some());
        assert_ne!(created_hash_id, prev_hash_id);
        assert_eq!(
            data_box.signature_nominal_delaying_candidate_hash,
            created_hash_id
        );
        assert_eq!(
            data_box.use_signature_nominal_delaying_candidate_hash,
            created_hash_id
        );
        assert_eq!(
            ctx.sig_block_cand_hash(created_hash_id)
                .get_blocking_candidates_count(43),
            3
        );
        assert_eq!(
            ctx.sig_block_cand_hash(prev_hash_id)
                .get_blocking_candidates_count(43),
            3
        );
        assert_eq!(
            ctx.processing_data_box_signature_nominal_delaying_candidate_hash(
                &mut data_box,
                false,
            ),
            created_hash_id
        );
    }

    #[test]
    fn processing_data_box_signature_blocking_review_set_creates_from_previous_and_clears() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        assert!(data_box
            .signature_blocking_review_set(&mut ctx, false)
            .is_none());

        let prev_set = ctx.alloc_signature_blocking_review_set(SignatureBlockingReviewSet::new());
        ctx.signature_blocking_review_set_mut(prev_set)
            .get_review_data(false)
            .insert(1, 11);
        ctx.signature_blocking_review_set_mut(prev_set)
            .get_review_data(true)
            .insert(2, 22);
        data_box.prev_signature_blocking_review_set = prev_set;

        let created_set = data_box.signature_blocking_review_set(&mut ctx, true);

        assert!(created_set.is_some());
        assert_ne!(created_set, prev_set);
        assert_eq!(data_box.signature_blocking_review_set, created_set);
        assert_eq!(data_box.use_signature_blocking_review_set, created_set);
        assert!(ctx
            .signature_blocking_review_set(created_set)
            .non_subset_reviews
            .contains(11));
        assert!(ctx
            .signature_blocking_review_set(created_set)
            .subset_reviews
            .contains(22));
        assert!(ctx
            .signature_blocking_review_set(prev_set)
            .non_subset_reviews
            .contains(11));
        assert_eq!(
            data_box.signature_blocking_review_set(&mut ctx, false),
            created_set
        );

        data_box.clear_signature_blocking_review_set();
        assert!(data_box.signature_blocking_review_set.is_none());
        assert!(data_box.use_signature_blocking_review_set.is_none());
        assert!(data_box.prev_signature_blocking_review_set.is_none());
    }

    #[test]
    fn processing_data_box_reactivation_queues_create_from_previous_and_clear() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let early_node = ctx.alloc_node(IndividualProcessNode::new(
            super::super::stubs::ProcessContextId::NONE,
        ));
        ctx.node_mut(early_node)
            .set_individual_node_id(31)
            .set_individual_ancestor_depth(2);
        let late_node = ctx.alloc_node(IndividualProcessNode::new(
            super::super::stubs::ProcessContextId::NONE,
        ));
        ctx.node_mut(late_node)
            .set_individual_node_id(37)
            .set_individual_ancestor_depth(3);
        assert!(data_box
            .early_individual_reactivation_processing_queue(&mut ctx, false)
            .is_none());
        assert!(data_box
            .late_individual_reactivation_processing_queue(&mut ctx, false)
            .is_none());

        let prev_early =
            ctx.alloc_indi_reactivation_proc_queue(IndividualReactivationProcessingQueue::new());
        assert!(ctx.indi_reactivation_queue_insert(prev_early, early_node, true));
        data_box.prev_early_indi_react_pro_queue = prev_early;
        let prev_late =
            ctx.alloc_indi_reactivation_proc_queue(IndividualReactivationProcessingQueue::new());
        assert!(ctx.indi_reactivation_queue_insert(prev_late, late_node, false));
        data_box.prev_late_indi_react_pro_queue = prev_late;

        let early_queue = data_box.early_individual_reactivation_processing_queue(&mut ctx, true);
        let late_queue = data_box.late_individual_reactivation_processing_queue(&mut ctx, true);

        assert!(early_queue.is_some());
        assert!(late_queue.is_some());
        assert_ne!(early_queue, prev_early);
        assert_ne!(late_queue, prev_late);
        assert_eq!(data_box.early_indi_react_pro_queue, early_queue);
        assert_eq!(data_box.use_early_indi_react_pro_queue, early_queue);
        assert_eq!(data_box.late_indi_react_pro_queue, late_queue);
        assert_eq!(data_box.use_late_indi_react_pro_queue, late_queue);
        assert!(ctx.indi_reactivation_queue_has_queued_individual(early_queue, early_node));
        assert!(ctx.indi_reactivation_queue_has_queued_individual(prev_early, early_node));
        assert!(ctx.indi_reactivation_queue_has_queued_individual(late_queue, late_node));
        assert!(ctx.indi_reactivation_queue_has_queued_individual(prev_late, late_node));
        assert_eq!(
            data_box.early_individual_reactivation_processing_queue(&mut ctx, false),
            early_queue
        );
        assert_eq!(
            data_box.late_individual_reactivation_processing_queue(&mut ctx, false),
            late_queue
        );

        data_box.clear_early_individual_reactivation_processing_queue();
        assert!(data_box.early_indi_react_pro_queue.is_none());
        assert!(data_box.use_early_indi_react_pro_queue.is_none());
        assert!(data_box.prev_early_indi_react_pro_queue.is_none());
        data_box.clear_late_individual_reactivation_processing_queue();
        assert!(data_box.late_indi_react_pro_queue.is_none());
        assert!(data_box.use_late_indi_react_pro_queue.is_none());
        assert!(data_box.prev_late_indi_react_pro_queue.is_none());
    }

    #[test]
    fn processing_data_box_db4_linkers_preserve_konclude_head_order_and_counts() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let n1 = NodeId::new(1);
        let n2 = NodeId::new(2);
        let n3 = NodeId::new(3);
        let n4 = NodeId::new(4);

        assert!(!data_box.has_cache_testing_individual_nodes());
        data_box.add_individual_node_cache_testing_linker(vec![n2, n3]);
        data_box.add_individual_node_cache_testing_linker(vec![n1]);
        assert!(data_box.has_cache_testing_individual_nodes());
        assert_eq!(data_box.take_next_cache_testing_individual_node(), n1);
        assert_eq!(
            data_box.take_individual_node_cache_testing_linker(),
            vec![n2, n3]
        );
        assert!(!data_box.has_cache_testing_individual_nodes());

        data_box.set_sorted_nominal_non_deterministic_processing_node_linker(vec![n2, n3]);
        assert_eq!(data_box.nominal_non_det_processing_count, 2);
        data_box.add_sorted_nominal_non_deterministic_processing_node_linker(vec![n1]);
        assert_eq!(data_box.nominal_non_det_processing_count, 3);
        assert_eq!(
            data_box.sorted_nominal_non_deterministic_processing_node_linker(),
            &[n1, n2, n3]
        );
        assert_eq!(
            data_box.take_sorted_nominal_non_deterministic_processing_node(),
            n1
        );
        assert_eq!(data_box.nominal_non_det_processing_count, 2);
        assert_eq!(
            data_box.take_sorted_nominal_non_deterministic_processing_node_linker(),
            vec![n2, n3]
        );
        assert_eq!(
            data_box.nominal_non_det_processing_count, 2,
            "Konclude take-linker clears the head without changing the count"
        );
        data_box.clear_sorted_nominal_non_deterministic_processing_node_linker();
        assert_eq!(data_box.nominal_non_det_processing_count, 0);
        assert!(!data_box.has_sorted_nominal_non_deterministic_processing_nodes());

        data_box.add_individual_node_blocked_resolve_linker(vec![n3]);
        data_box.add_individual_node_blocked_resolve_linker(vec![n1, n2]);
        assert!(data_box.has_blocked_resolve_individual_nodes());
        assert_eq!(
            data_box.take_next_individual_node_blocked_resolve_linker(),
            n1
        );
        assert_eq!(
            data_box.take_next_individual_node_blocked_resolve_linker(),
            n2
        );
        data_box.clear_blocked_resolve_individual_nodes();
        assert!(!data_box.has_blocked_resolve_individual_nodes());

        data_box.add_blockable_individual_node_updated_linker(vec![n3]);
        data_box.add_blockable_individual_node_updated_linker(vec![n1, n2]);
        assert!(data_box.has_blockable_individual_node_updated_linker());
        assert_eq!(data_box.blockable_individual_node_updated_linker(), n1);
        assert_eq!(data_box.blockable_individual_node_updated_linker(), n2);
        data_box.clear_blockable_individual_node_updated_linker();
        assert!(!data_box.has_blockable_individual_node_updated_linker());

        let mut link2 = IndividualProcessNodeLinker::new();
        link2.init_process_node_linker(n2, true);
        let link2 = ctx.alloc_individual_process_node_linker(link2);
        let mut link3 = IndividualProcessNodeLinker::new();
        link3.init_process_node_linker(n3, false);
        let link3 = ctx.alloc_individual_process_node_linker(link3);
        ctx.individual_process_node_linker_mut(link2)
            .set_next(link3);
        let mut link1 = IndividualProcessNodeLinker::new();
        link1.init_process_node_linker(n1, false);
        let link1 = ctx.alloc_individual_process_node_linker(link1);

        data_box.set_individual_process_node_linker(link2);
        data_box.add_individual_process_node_linker(&mut ctx, link1);
        assert_eq!(data_box.individual_process_node_linker(), link1);
        assert_eq!(
            ctx.individual_process_node_linker(link1)
                .get_processing_individual(),
            n1
        );
        assert_eq!(ctx.individual_process_node_linker(link1).get_next(), link2);
        assert!(ctx
            .individual_process_node_linker(link2)
            .is_processing_queued());
        assert!(!ctx
            .individual_process_node_linker(link3)
            .is_processing_queued());
        assert_eq!(
            data_box.take_individual_process_node_linker(&mut ctx),
            link1
        );
        assert!(ctx
            .individual_process_node_linker(link1)
            .get_next()
            .is_none());
        assert_eq!(
            data_box.take_individual_process_node_linker(&mut ctx),
            link2
        );
        assert_eq!(
            data_box.take_individual_process_node_linker(&mut ctx),
            link3
        );
        assert!(data_box
            .take_individual_process_node_linker(&mut ctx)
            .is_none());
        data_box.add_individual_node_cache_testing_linker(vec![n4]);
        assert_eq!(data_box.take_next_cache_testing_individual_node(), n4);
    }

    #[test]
    fn processing_data_box_blocking_individual_node_candidate_hash_creates_from_previous_hash() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let key = (ConceptId::new(17), true);
        let prev_data = ctx
            .alloc_blocking_indi_node_cand_data(BlockingIndividualNodeCandidateData::new(INVALID));
        let mut prev_hash = BlockingIndividualNodeCandidateHash::new(INVALID);
        prev_hash.block_candidate_hash.insert(
            key,
            BlockingCandidateHashData {
                candidate_indi_data: prev_data,
                prev_candidate_indi_data: prev_data,
            },
        );
        let prev_hash_id = ctx.alloc_blocking_indi_node_cand_hash(prev_hash);
        data_box.prev_blocking_indi_node_candidate_hash = prev_hash_id;

        let created_hash_id =
            ctx.processing_data_box_blocking_individual_node_candidate_hash(&mut data_box, true);

        assert!(created_hash_id.is_some());
        assert_ne!(created_hash_id, prev_hash_id);
        assert_eq!(data_box.blocking_indi_node_candidate_hash, created_hash_id);
        assert_eq!(
            data_box.use_blocking_indi_node_candidate_hash,
            created_hash_id
        );

        let copied_data = ctx
            .blocking_indi_node_cand_hash(created_hash_id)
            .block_candidate_hash
            .get(&key)
            .copied()
            .expect("copied blocking candidate bucket");
        assert!(copied_data.candidate_indi_data.is_none());
        assert_eq!(copied_data.prev_candidate_indi_data, prev_data);

        let prev_bucket = ctx
            .blocking_indi_node_cand_hash(prev_hash_id)
            .block_candidate_hash
            .get(&key)
            .copied()
            .expect("previous blocking candidate bucket restored");
        assert_eq!(prev_bucket.candidate_indi_data, prev_data);
        assert_eq!(prev_bucket.prev_candidate_indi_data, prev_data);
        assert_eq!(
            ctx.processing_data_box_blocking_individual_node_candidate_hash(&mut data_box, false),
            created_hash_id
        );
    }

    #[test]
    fn blocking_candidate_data_materializes_tags_and_candidate_iterator() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let hash_id =
            ctx.processing_data_box_blocking_individual_node_candidate_hash(&mut data_box, true);

        let concept = ConceptId::new(23);
        let mut descriptor = ConceptDescriptor::new();
        descriptor.concept = concept;
        descriptor.negated = true;
        let descriptor_id = ctx.alloc_con_desc(descriptor);

        let data_id = BlockingIndividualNodeCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
            &mut ctx,
            hash_id,
            descriptor_id,
            true,
        );
        assert!(data_id.is_some());

        let n1 = ctx.alloc_node(IndividualProcessNode::default());
        ctx.node_mut(n1).set_individual_node_id(3);
        let n2 = ctx.alloc_node(IndividualProcessNode::default());
        ctx.node_mut(n2).set_individual_node_id(7);
        ctx.blocking_indi_node_cand_data_insert_blocking_candidate_individual_node(data_id, n1);
        ctx.blocking_indi_node_cand_data_insert_blocking_candidate_individual_node(data_id, n2);

        {
            let data = ctx.blocking_indi_node_cand_data_mut(data_id);
            assert!(data.update_concept_label_set_modification_tag(11));
            assert!(data.update_node_switch_tag(13));
            data.set_max_valid_individual_id(7);
        }
        assert_eq!(
            ctx.blocking_indi_node_cand_data(data_id)
                .get_concept_label_set_modification_tag(),
            11
        );
        assert_eq!(
            ctx.blocking_indi_node_cand_data(data_id)
                .get_node_switch_tag(),
            13
        );
        assert_eq!(
            ctx.blocking_indi_node_cand_data(data_id)
                .get_max_valid_individual_id(),
            7
        );

        let mut iterator = ctx
            .blocking_indi_node_cand_data(data_id)
            .get_blocking_candidates_individual_node_iterator(8);
        assert_eq!(iterator.next_individual_candidate(true), Some(n2));
        assert_eq!(iterator.next_individual_candidate(true), Some(n1));
        assert!(!iterator.has_next());
    }

    #[test]
    fn linked_blocking_candidate_hash_copies_and_prepends_candidate_linkers() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let hash_id = ctx.processing_data_box_blocking_individual_node_linked_candidate_hash(
            &mut data_box,
            true,
        );

        let concept = ConceptId::new(31);
        let mut descriptor = ConceptDescriptor::new();
        descriptor.concept = concept;
        descriptor.negated = false;
        let descriptor_id = ctx.alloc_con_desc(descriptor);

        let data_id = BlockingIndividualNodeLinkedCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
            &mut ctx,
            hash_id,
            descriptor_id,
            true,
        );
        let n1 = ctx.alloc_node(IndividualProcessNode::default());
        let n2 = ctx.alloc_node(IndividualProcessNode::default());
        ctx.blocking_indi_node_linked_cand_data_add_blocking_candidate_individual_node(data_id, n1);
        ctx.blocking_indi_node_linked_cand_data_add_blocking_candidate_individual_node(data_id, n2);

        assert_eq!(
            ctx.blocking_indi_node_linked_cand_data(data_id)
                .get_candidate_count(),
            2
        );
        let head = ctx
            .blocking_indi_node_linked_cand_data(data_id)
            .get_blocking_candidates_individual_node_linker();
        assert_eq!(
            ctx.blocking_indi_node_linker(head)
                .get_candidate_individual_node(),
            n2
        );
        let next = ctx.blocking_indi_node_linker(head).get_next();
        assert_eq!(
            ctx.blocking_indi_node_linker(next)
                .get_candidate_individual_node(),
            n1
        );

        let mut copied_box = ProcessingDataBox::new();
        copied_box.prev_blocking_indi_node_linked_candidate_hash = hash_id;
        let copied_hash = ctx.processing_data_box_blocking_individual_node_linked_candidate_hash(
            &mut copied_box,
            true,
        );
        assert_ne!(copied_hash, hash_id);
        let copied_data =
            BlockingIndividualNodeLinkedCandidateHash::get_blocking_individual_candidate_data_for_concept_descriptor(
                &mut ctx,
                copied_hash,
                descriptor_id,
                true,
            );
        assert_ne!(copied_data, data_id);
        assert_eq!(
            ctx.blocking_indi_node_linked_cand_data(copied_data)
                .get_candidate_count(),
            2
        );
        assert_eq!(
            ctx.blocking_indi_node_linked_cand_data(copied_data)
                .get_blocking_candidates_individual_node_linker(),
            head
        );

        let n3 = ctx.alloc_node(IndividualProcessNode::default());
        ctx.blocking_indi_node_linked_cand_data_add_blocking_candidate_individual_node(
            copied_data,
            n3,
        );
        assert_eq!(
            ctx.blocking_indi_node_linked_cand_data(copied_data)
                .get_candidate_count(),
            3
        );
        assert_eq!(
            ctx.blocking_indi_node_linked_cand_data(data_id)
                .get_candidate_count(),
            2
        );
        let copied_head = ctx
            .blocking_indi_node_linked_cand_data(copied_data)
            .get_blocking_candidates_individual_node_linker();
        assert_eq!(
            ctx.blocking_indi_node_linker(copied_head)
                .get_candidate_individual_node(),
            n3
        );
    }

    #[test]
    fn blocking_data_tag_protocol_updates_node_switch_and_label_modification_tags() {
        let _test_env = crate::test_env::read();
        let mut block_data = IndividualNodeBlockingTestData::new();
        assert_eq!(block_data.get_node_switch_tag(), 0);
        assert!(block_data.update_node_switch_tag(5));
        assert_eq!(block_data.get_node_switch_tag(), 5);
        assert!(!block_data.update_node_switch_tag(5));
        assert!(block_data.is_node_switch_tag_up_to_date(4));
        assert!(block_data.is_node_switch_tag_up_to_date(5));
        assert!(!block_data.is_node_switch_tag_updated(5));
        assert!(block_data.is_node_switch_tag_updated(6));
        assert!(block_data.update_concept_label_set_modification_tag(7));
        assert_eq!(block_data.get_concept_label_set_modification_tag(), 7);
        assert!(!block_data.update_concept_label_set_modification_tag(7));

        let mut candidate_data = BlockingIndividualNodeCandidateData::new(INVALID);
        candidate_data.set_node_switch_tag(11);
        assert_eq!(candidate_data.get_node_switch_tag(), 11);
        candidate_data.init_node_switch_tag(13);
        assert_eq!(candidate_data.get_node_switch_tag(), 13);
        assert!(candidate_data.is_node_switch_tag_up_to_date(12));
        assert!(!candidate_data.is_node_switch_tag_up_to_date(14));
        assert!(candidate_data.update_concept_label_set_modification_tag(17));
        assert_eq!(candidate_data.get_concept_label_set_modification_tag(), 17);
        assert!(!candidate_data.update_concept_label_set_modification_tag(17));
    }

    #[test]
    fn blocking_test_data_copies_blocking_fields_but_keeps_fresh_tags() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let blocker = ctx.alloc_node(IndividualProcessNode::default());
        ctx.node_mut(blocker).set_individual_node_id(19);

        let mut previous = IndividualNodeBlockingTestData::new();
        previous
            .set_blocking_individual_node(blocker)
            .set_last_added_core_concept_descriptor(CoreConceptDescriptorId::NONE)
            .set_last_core_blocking_candidate_concept_descriptor(ConDescId::NONE)
            .set_last_core_blocking_candidate_concept_node_difference(3);
        previous.update_node_switch_tag(11);
        previous.update_concept_label_set_modification_tag(13);

        let mut localized = IndividualNodeBlockingTestData::new();
        localized.init_block_data(Some(&previous));

        assert_eq!(localized.get_blocking_individual_node(), blocker);
        assert_eq!(
            localized.get_last_core_blocking_candidate_concept_node_difference(),
            3
        );
        assert_eq!(
            localized.get_node_switch_tag(),
            0,
            "Konclude initBlockData does not copy inherited CNodeSwitchTag state"
        );
        assert_eq!(
            localized.get_concept_label_set_modification_tag(),
            0,
            "Konclude initBlockData does not copy inherited label-modification tag state"
        );

        localized.set_blocking_individual_node(NodeId::NONE);
        assert!(localized.get_blocking_individual_node().is_none());
    }

    #[test]
    fn linked_candidate_blocking_bookkeeping_uses_core_linker_and_block_data_cursors() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let con_desc = ConDescId::new(31);
        let label_set = ctx.alloc_label_set(ReapplyConceptLabelSet::new(INVALID));
        let core_desc = ctx.label_set_add_core_concept_descriptor(label_set, con_desc);
        assert_eq!(
            ctx.label_set(label_set)
                .get_core_concept_descriptor_linker(),
            core_desc
        );
        assert_eq!(
            ctx.core_con_desc(core_desc).get_concept_desciptor(),
            con_desc
        );

        let mut block_data = IndividualNodeBlockingTestData::new();
        block_data
            .set_blocking_individual_node(NodeId::new(7))
            .clear_blocking_individual_node()
            .set_last_added_core_concept_descriptor(core_desc)
            .set_last_core_blocking_candidate_concept_descriptor(ConDescId::NONE)
            .set_last_core_blocking_candidate_concept_node_difference(0);

        assert!(block_data.get_blocking_individual_node().is_none());
        assert_eq!(
            block_data.get_last_added_core_concept_descriptor(),
            core_desc
        );
        assert_eq!(
            block_data.get_last_core_blocking_candidate_concept_descriptor(),
            ConDescId::NONE
        );
        assert_eq!(
            block_data.get_last_core_blocking_candidate_concept_node_difference(),
            0
        );
    }

    #[test]
    fn node_switch_history_tracks_newer_min_bounds_and_updates_latest_switch() {
        let _test_env = crate::test_env::read();
        let mut history = NodeSwitchHistory::new(INVALID);
        history
            .add_individual_process_node_switch(5, 50, 1)
            .add_individual_process_node_switch(3, 70, 2)
            .add_individual_process_node_switch(4, 20, 4);

        assert_eq!(
            history.get_min_individual_ancestor_depth_and_node_id(1),
            (true, 3, 20)
        );
        assert_eq!(
            history.get_min_individual_ancestor_depth_and_node_id(2),
            (true, 4, 20)
        );
        assert_eq!(
            history.get_min_individual_ancestor_depth_and_node_id(4),
            (true, Cint64::MAX, Cint64::MAX)
        );
        assert_eq!(history.get_min_individual_ancestor_depth(0), 3);
        assert_eq!(history.get_min_individual_node_id(0), 20);

        history.update_last_individual_process_node_switch(2, 10);
        assert_eq!(
            history.get_min_individual_ancestor_depth_and_node_id(2),
            (true, 2, 10)
        );
    }

    #[test]
    fn processing_data_box_node_switch_history_creates_from_previous_history() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut data_box = ProcessingDataBox::new();
        let mut prev_history = NodeSwitchHistory::new(INVALID);
        prev_history
            .add_individual_process_node_switch(9, 90, 1)
            .add_individual_process_node_switch(4, 40, 3);
        let prev_history_id = ctx.alloc_node_switch_history(prev_history);
        data_box.prev_node_switch_history = prev_history_id;

        let created_history_id = data_box.node_switch_history_with_context(&mut ctx, true);

        assert!(created_history_id.is_some());
        assert_ne!(created_history_id, prev_history_id);
        assert_eq!(data_box.node_switch_history, created_history_id);
        assert_eq!(data_box.use_node_switch_history, created_history_id);
        assert_eq!(
            ctx.node_switch_history(created_history_id)
                .get_min_individual_ancestor_depth_and_node_id(1),
            (true, 4, 40)
        );

        ctx.node_switch_history_mut(created_history_id)
            .add_individual_process_node_switch(2, 20, 5);
        assert_eq!(
            ctx.node_switch_history(prev_history_id)
                .get_min_individual_ancestor_depth_and_node_id(1),
            (true, 4, 40),
            "Rust clone preserves previous history while the new arena object mutates independently"
        );
        assert_eq!(
            data_box.node_switch_history_with_context(&mut ctx, false),
            created_history_id
        );
    }

    #[test]
    fn branching_tree_lifecycle_matches_konclude_task_copy_and_force_child() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let tree_id = ctx.alloc_branching_tree(BranchingTree::new(INVALID));

        let root = ctx.branching_tree_branch_tree_node(tree_id, 11, false);
        assert!(root.is_some());
        assert_eq!(ctx.branching_tree(tree_id).root_node, root);
        assert_eq!(ctx.branching_tree(tree_id).curr_node, root);
        assert_eq!(ctx.branch_node(root).parent_node(), BranchNodeId::NONE);
        assert_eq!(ctx.branch_node(root).get_root_node(), root);
        assert_eq!(ctx.branch_node(root).get_branching_level(), 0);
        assert_eq!(ctx.branch_node(root).get_satisfiable_calculation_task(), 11);

        assert_eq!(
            ctx.branching_tree_branch_tree_node(tree_id, 11, false),
            root
        );

        let copied_root = ctx.branching_tree_branch_tree_node(tree_id, 17, false);
        assert_ne!(copied_root, root);
        assert_eq!(
            ctx.branch_node(copied_root).parent_node(),
            BranchNodeId::NONE
        );
        assert_eq!(ctx.branch_node(copied_root).get_root_node(), copied_root);
        assert_eq!(
            ctx.branch_node(copied_root)
                .get_satisfiable_calculation_task(),
            17
        );
        assert_eq!(ctx.branching_tree(tree_id).root_node, copied_root);

        let forced_child = ctx.branching_tree_branch_tree_node(tree_id, 17, true);
        assert_ne!(forced_child, copied_root);
        assert_eq!(ctx.branch_node(forced_child).parent_node(), copied_root);
        assert_eq!(ctx.branch_node(forced_child).get_root_node(), copied_root);
        assert_eq!(
            ctx.branch_node(forced_child)
                .get_satisfiable_calculation_task(),
            17
        );
        assert_eq!(ctx.branching_tree(tree_id).curr_node, forced_child);
        assert_eq!(ctx.branching_tree(tree_id).prev_curr_node, forced_child);
    }

    #[test]
    fn processing_data_box_branching_tree_creates_from_previous_tree() {
        let _test_env = crate::test_env::read();
        let mut ctx = ProcessContext::new();
        let mut parent_box = ProcessingDataBox::new();
        let parent_tree = parent_box.branching_tree_with_context(&mut ctx, true);
        let parent_root = ctx.branching_tree_branch_tree_node(parent_tree, 23, false);
        let base_dep = ctx.branching_tree_base_dependency_node(parent_tree, true);
        assert!(ctx.dep_node(base_dep).is_independent_base_dependency_type());

        let mut child_box = ProcessingDataBox::new();
        child_box.prev_branching_tree = parent_tree;
        let child_tree = child_box.branching_tree_with_context(&mut ctx, true);

        assert!(child_tree.is_some());
        assert_ne!(child_tree, parent_tree);
        assert_eq!(child_box.branching_tree, child_tree);
        assert_eq!(child_box.use_branching_tree, child_tree);
        assert_eq!(ctx.branching_tree(child_tree).curr_node, BranchNodeId::NONE);
        assert_eq!(ctx.branching_tree(child_tree).prev_curr_node, parent_root);
        assert_eq!(ctx.branching_tree(child_tree).root_node, parent_root);
        assert_eq!(
            ctx.branching_tree_base_dependency_node(child_tree, false),
            base_dep
        );
        assert_eq!(
            ctx.branching_tree_base_dependency_node(child_tree, true),
            base_dep
        );

        let child_branch = ctx.branching_tree_branch_tree_node(child_tree, 29, false);
        assert_ne!(child_branch, parent_root);
        assert_eq!(ctx.branch_node(child_branch).parent_node(), parent_root);
        assert_eq!(ctx.branch_node(child_branch).get_root_node(), parent_root);
        assert_eq!(
            ctx.branch_node(child_branch)
                .get_satisfiable_calculation_task(),
            29
        );
        assert_eq!(
            child_box.branching_tree_with_context(&mut ctx, false),
            child_tree
        );
    }
}

/// Largest role-id bit index kept as a bitset in `RoleLinkerMembership`.
const ROLE_LINKER_BITSET_LIMIT: usize = 4096;

/// Role set of one interned role-linker head (see
/// `ProcessContext::copying_initializing_role_linker_contains`).
#[derive(Clone)]
pub(crate) enum RoleLinkerMembership {
    /// Bit `k` set for role key `k` (`role_key`).
    Bits(Vec<u64>),
    Set(HashSet<RoleId>),
}

fn role_key(role: RoleId) -> usize {
    // NONE has its own key so membership stays exactly that of a set of ids.
    if role.is_none() { 0 } else { role.index() + 1 }
}

impl RoleLinkerMembership {
    fn insert(&mut self, role: RoleId) {
        let key = role_key(role);
        if let RoleLinkerMembership::Bits(words) = self {
            if key < ROLE_LINKER_BITSET_LIMIT {
                if words.len() <= key / 64 {
                    words.resize(key / 64 + 1, 0);
                }
                words[key / 64] |= 1u64 << (key % 64);
                return;
            }
            let mut set = HashSet::default();
            for (index, word) in words.iter().enumerate() {
                for bit in 0..64 {
                    if word >> bit & 1 == 1 {
                        let k = index * 64 + bit;
                        set.insert(if k == 0 { RoleId::NONE } else { RoleId::new((k - 1) as Cint64) });
                    }
                }
            }
            *self = RoleLinkerMembership::Set(set);
        }
        if let RoleLinkerMembership::Set(set) = self {
            set.insert(role);
        }
    }

    fn contains(&self, role: RoleId) -> bool {
        match self {
            RoleLinkerMembership::Bits(words) => {
                let key = role_key(role);
                words.get(key / 64).is_some_and(|word| word >> (key % 64) & 1 == 1)
            }
            RoleLinkerMembership::Set(set) => set.contains(&role),
        }
    }
}
