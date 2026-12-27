//! `saturation::satellites` (port unit W4.5) — the per-test **saturation-layer
//! satellites** the approximate-saturation engine (`s02..s12`) allocates and
//! threads, ported from Konclude `Source/Reasoner/Kernel/Process/`.
//!
//! These are the saturation twins of the completion-layer `Process/` satellites:
//! the concept/role process linkers the per-node saturation queue is built from,
//! the negated-concept saturation descriptor chain, the backward-propagation
//! links, the linked-role-successor hash + its per-role data + per-successor
//! data, the per-node extension data, and the saturation reapply label set. They
//! were stubbed as zero-size markers in `process::stubs` (the SD-4 block) so the
//! struct waves could compile; this unit replaces those markers with the real
//! structs (the `process::stubs` ids re-alias here, the W2.7/W3b reconcile
//! pattern) and adds the matching per-test `Arena<T>` pools to `ProcessContext`.
//!
//! Konclude sources (one Rust struct per C++ class, same-named methods):
//! - `CConceptSaturationDescriptor` (`CNegLinkerBase<CConcept*,Self>`)
//! - `CConceptSaturationProcessLinker` (`CLinkerBase<CConceptSaturationDescriptor*,Self>`)
//! - `CRoleSaturationProcessLinker` (`CLinkerBase<CRole*,Self>`)
//! - `CBackwardSaturationPropagationLink` (`CLinkerBase<CRole*,Self>` + source)
//! - `CSaturationSuccessorData`
//! - `CLinkedRoleSaturationSuccessorData`
//! - `CLinkedRoleSaturationSuccessorHash`
//! - `CIndividualSaturationProcessNodeExtensionData`
//! - `CReapplyConceptSaturationLabelSet` (+ `CConceptSaturationDescriptorReapplyData`)
//!
//! KONCLUDE-PORT-NOTE[ownership]: every `CXxx*` member becomes a typed `Id<T>`
//! into the matching per-test arena on `ProcessContext` (`Id::NONE` == the C++
//! `nullptr`); the intrusive `CLinker`/`CNegLinker` self-chains become an explicit
//! `next: Id<Self>` link field (head-at-front, the canonical PORT.md §6 linker
//! convention); a `CXNegLinker<CRole*>*` chain becomes an inline-small
//! role-link vector;
//! a `CPROCESSHASH`/`CPROCESSMAP` becomes an owned `HashMap`. Behaviour is
//! identical; only the representation differs.
//!
//! KONCLUDE-PORT-NOTE[api]: the deeper saturation sub-structs these containers
//! reach into (`CSaturationSuccessorExtensionData`,
//! the ATMOST merging data and `CConceptSetFlags`) are NOT ported in this wave;
//! they stay opaque `Cint64` (`INVALID` == `nullptr`). The complex
//! container method bodies that walk them (`addLinkedSuccessor`, the lazy
//! create-getters, modified-update-linker mutation, …) keep their faithful C++
//! transcription as `W4.5-DEFER` markers and land when those sub-structs port.

#![allow(dead_code)]

use std::collections::{HashMap as StdHashMap, HashSet as StdHashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Arc, OnceLock};

use smallvec::SmallVec;

fn saturation_label_checkpoint_layers() -> usize {
    static LAYERS: OnceLock<usize> = OnceLock::new();
    *LAYERS.get_or_init(|| {
        std::env::var("KM_SAT_LABEL_CHECKPOINT_LAYERS")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .filter(|value| *value >= 2)
            .unwrap_or(8)
    })
}

use super::super::model::ontology::OntologyArenas;
use super::super::model::substrate::{Arena, Cint64, Id, Id32, NegLink, INVALID};
use super::super::model::{ConceptId, RoleId};
use super::super::process::nominal_conn::SaturationIndividualNodeNominalHandlingDataId;
use super::super::process::sat_linker::{
    IndividualSaturationProcessNodeLinker, IndividualSaturationProcessNodeLinkerId,
};
use super::super::process::sat_queue::CriticalSaturationConceptTypeQueuesId;
use super::super::process::SatNodeId;

// ---------------------------------------------------------------------------
// Konclude-style hashing for the integer-keyed saturation label hot path
// ---------------------------------------------------------------------------
//
// Konclude's `CReapplyConceptSaturationLabelSet` stores concept tags in a
// `CPROCESSHASH<cint64, ...>`. Qt hashes those integer keys directly; it does
// not run a keyed, cryptographic string hash for every lookup. Rust's default
// `HashMap` does, and ore_ont_3215 performs roughly 187 million label insertion
// attempts. Use the same cheap-integer-hash design here. The Fx-style final
// multiply supplies the high hash bits that hashbrown's SIMD control bytes
// require; the input remains exactly the `cint64` concept tag used by Konclude.

#[derive(Default)]
pub struct SaturationConceptTagHasher {
    hash: u64,
}

const SATURATION_CONCEPT_HASH_SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl SaturationConceptTagHasher {
    #[inline]
    fn add(&mut self, value: u64) {
        self.hash = (self.hash.rotate_left(5) ^ value).wrapping_mul(SATURATION_CONCEPT_HASH_SEED);
    }
}

impl Hasher for SaturationConceptTagHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.add(u64::from(byte));
        }
    }

    #[inline]
    fn write_i64(&mut self, value: i64) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

pub type SaturationConceptTagMap<V> =
    StdHashMap<Cint64, V, BuildHasherDefault<SaturationConceptTagHasher>>;

/// General saturation maps retain Rust's collision-resistant `RandomState`.
/// The cheap deterministic integer hasher is appropriate for the dedicated
/// concept-tag and arena-role maps above, but applying it to heterogeneous
/// composite keys creates severe collision clusters in real taxonomies. That
/// changed formerly short saturation routes into portfolio-deadline runs.
/// Correctness is schedule-independent; diagnostics that compare schedules
/// use the explicit semantic fingerprints instead.
pub type SaturationHashMap<K, V> = StdHashMap<K, V>;
pub type SaturationHashSet<K> = StdHashSet<K>;

type HashMap<K, V> = SaturationHashMap<K, V>;
type HashSet<K> = SaturationHashSet<K>;

/// Konclude stores role pointers in `CPROCESSHASH<CRole*, ...>`. Qt hashes a
/// pointer as an integer; use the same cheap-integer path for the Rust arena id
/// instead of SipHash. `Id<T>::hash` feeds its single `i64` payload to this
/// hasher, so key equality and all map semantics remain unchanged.
pub type SaturationRoleIdMap<V> =
    StdHashMap<RoleId, V, BuildHasherDefault<SaturationConceptTagHasher>>;

// ===========================================================================
// Id aliases (the `CXxx*` → `Id<Xxx>` arena handles). The `process::stubs`
// SD-4 ids that were zero-size markers re-alias to these (see process/stubs.rs).
// ===========================================================================
/// `CConceptSaturationDescriptor*`.
pub type ConceptSaturationDescriptorId = Id<ConceptSaturationDescriptor>;
/// `CConceptSaturationProcessLinker*`.
pub type ConceptSaturationProcessLinkerId = Id<ConceptSaturationProcessLinker>;
/// `CRoleSaturationProcessLinker*`.
pub type RoleSaturationProcessLinkerId = Id<RoleSaturationProcessLinker>;
/// `CBackwardSaturationPropagationLink*`.
pub type BackwardSaturationPropagationLinkId = Id<BackwardSaturationPropagationLink>;
/// `CBackwardSaturationPropagationReapplyDescriptor*`.
pub type BackwardSaturationPropagationReapplyDescriptorId =
    Id<BackwardSaturationPropagationReapplyDescriptor>;
/// `CRoleBackwardSaturationPropagationHash*`.
pub type RoleBackwardSaturationPropagationHashId = Id<RoleBackwardSaturationPropagationHash>;
/// `CSaturationSuccessorData*`.
pub type SaturationSuccessorDataId = Id<SaturationSuccessorData>;
/// `CSaturationSuccessorExtensionData*`.
pub type SaturationSuccessorExtensionDataId = Id<SaturationSuccessorExtensionData>;
/// `CIndividualSaturationSuccessorLinkDataLinker*`.
pub type IndividualSaturationSuccessorLinkDataLinkerId =
    Id<IndividualSaturationSuccessorLinkDataLinker>;
/// `CLinkedRoleSaturationSuccessorData*`.
pub type LinkedRoleSaturationSuccessorDataId = Id<LinkedRoleSaturationSuccessorData>;
/// `CLinkedRoleSaturationSuccessorHash*`.
pub type LinkedRoleSaturationSuccessorHashId = Id<LinkedRoleSaturationSuccessorHash>;
/// `CIndividualSaturationProcessNodeExtensionData*`.
pub type IndividualSaturationProcessNodeExtensionDataId =
    Id<IndividualSaturationProcessNodeExtensionData>;
/// `CSaturationIndividualNodeSuccessorExtensionData*`.
pub type SaturationIndividualNodeSuccessorExtensionDataId =
    Id<SaturationIndividualNodeSuccessorExtensionData>;
/// `CSaturationIndividualNodeALLConceptsExtensionData*`.
pub type SaturationIndividualNodeAllConceptsExtensionDataId =
    Id<SaturationIndividualNodeAllConceptsExtensionData>;
/// `CSaturationLinkedSuccessorIndividualALLConceptsExtensionData*`.
pub type SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId =
    Id<SaturationLinkedSuccessorIndividualAllConceptsExtensionData>;
/// `CSaturationSuccessorALLConceptExtensionData*`.
pub type SaturationSuccessorAllConceptExtensionDataId =
    Id<SaturationSuccessorAllConceptExtensionData>;
/// `CSaturationIndividualNodeExtensionResolveData*`.
pub type SaturationIndividualNodeExtensionResolveDataId =
    Id<SaturationIndividualNodeExtensionResolveData>;
/// `CSaturationIndividualNodeExtensionResolveHash*`.
pub type SaturationIndividualNodeExtensionResolveHashId =
    Id<SaturationIndividualNodeExtensionResolveHash>;
/// Temporary `CPROCESSINGHASH<cint64,CConceptNegationPair>*`.
pub type SaturationConceptExtensionMapId = Id<SaturationConceptExtensionMap>;
/// `CSaturationSuccessorConceptExtensionMap*`.
pub type SaturationSuccessorConceptExtensionMapId = Id<SaturationSuccessorConceptExtensionMap>;
/// `CSaturationIndividualNodeFUNCTIONALConceptsExtensionData*`.
pub type SaturationIndividualNodeFunctionalConceptsExtensionDataId =
    Id<SaturationIndividualNodeFunctionalConceptsExtensionData>;
/// `CSaturationSuccessorFUNCTIONALConceptExtensionData*`.
pub type SaturationSuccessorFunctionalConceptExtensionDataId =
    Id<SaturationSuccessorFunctionalConceptExtensionData>;
/// `CLinkedDataValueAssertionSaturationData*`.
pub type LinkedDataValueAssertionSaturationDataId = Id<LinkedDataValueAssertionSaturationData>;
/// `CXLinker<CRole*>*` used by `CLinkedDataValueAssertionSaturationData`.
pub type DataValueRoleAssertionLinkerId = Id<DataValueRoleAssertionLinker>;
/// `CSaturationSuccessorRoleAssertionLinker*`.
pub type SaturationSuccessorRoleAssertionLinkerId = Id<SaturationSuccessorRoleAssertionLinker>;
/// `CCriticalPredecessorRoleCardinalityData*`.
pub type CriticalPredecessorRoleCardinalityDataId = Id<CriticalPredecessorRoleCardinalityData>;
/// `CCriticalPredecessorRoleCardinalityHash*`.
pub type CriticalPredecessorRoleCardinalityHashId = Id<CriticalPredecessorRoleCardinalityHash>;
/// `CSaturationDisjunctCommonConceptCountHashData*` (map value in the C++ hash).
pub type SaturationDisjunctCommonConceptCountHashDataId =
    Id<SaturationDisjunctCommonConceptCountHashData>;
/// `CSaturationDisjunctExtractionLinker*`.
pub type SaturationDisjunctExtractionLinkerId = Id<SaturationDisjunctExtractionLinker>;
/// `CSaturationDisjunctCommonConceptExtractionData*`.
pub type SaturationDisjunctCommonConceptExtractionDataId =
    Id<SaturationDisjunctCommonConceptExtractionData>;
/// `CSaturationATMOSTSuccessorMergingHashData*` (map value in the C++ hash).
pub type SaturationAtmostSuccessorMergingHashDataId = Id<SaturationAtmostSuccessorMergingHashData>;
/// `CSaturationATMOSTSuccessorMergingHash*`.
pub type SaturationAtmostSuccessorMergingHashId = Id<SaturationAtmostSuccessorMergingHash>;
/// `CSaturationATMOSTSuccessorMergingData*`.
pub type SaturationAtmostSuccessorMergingDataId = Id<SaturationAtmostSuccessorMergingData>;
/// `CSaturationIndividualNodeDatatypeData*`.
pub type SaturationIndividualNodeDatatypeDataId = Id<SaturationIndividualNodeDatatypeData>;
/// `CReapplyConceptSaturationLabelSet*`.
pub type ReapplyConceptSaturationLabelSetId = Id<ReapplyConceptSaturationLabelSet>;
/// `CImplicationReapplyConceptSaturationDescriptor*`.
pub type ImplicationReapplyConceptSaturationDescriptorId =
    Id<ImplicationReapplyConceptSaturationDescriptor>;
/// `CSaturationModifiedProcessUpdateLinker*`.
pub type SaturationModifiedProcessUpdateLinkerId = Id<SaturationModifiedProcessUpdateLinker>;

// ===========================================================================
// CConceptSaturationDescriptor  (CNegLinkerBase<CConcept*,Self>)
// ===========================================================================

/// Port of `CConceptSaturationDescriptor`.
///
/// A negated-concept occurrence in a saturation node's label / clash chain. The
/// `CNegLinkerBase<CConcept*,Self>` base carries the concept (`getData()`), a
/// negation bit, and the intrusive self next-link.
#[derive(Clone)]
pub struct ConceptSaturationDescriptor {
    /// `CNegLinkerBase` data and negation bit in one word: twice the concept
    /// id plus the negation; the largest even value stands for no concept.
    concept_and_negation: u32,
    /// `CNegLinkerBase` intrusive next link (`getNextConceptDesciptor`).
    next: Id32<ConceptSaturationDescriptor>,
}

impl Default for ConceptSaturationDescriptor {
    fn default() -> Self {
        ConceptSaturationDescriptor {
            concept_and_negation: Self::NO_CONCEPT,
            next: Id32::NONE,
        }
    }
}

impl ConceptSaturationDescriptor {
    const NO_CONCEPT: u32 = u32::MAX - 1;

    /// Port of `CConceptSaturationDescriptor::CConceptSaturationDescriptor`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initConceptSaturationDescriptor` (`initNegLinker(concept,negated)`).
    pub fn init_concept_saturation_descriptor(
        &mut self,
        concept: ConceptId,
        negated: bool,
    ) -> &mut Self {
        let word = if concept.is_none() {
            Self::NO_CONCEPT
        } else {
            assert!(
                concept.raw < (Self::NO_CONCEPT >> 1) as Cint64,
                "concept id beyond 31 bits"
            );
            (concept.raw as u32) << 1
        };
        self.concept_and_negation = word | u32::from(negated);
        self
    }
    /// Port of `getConcept` (`return getData()`).
    #[inline]
    pub fn get_concept(&self) -> ConceptId {
        let word = self.concept_and_negation & !1;
        if word == Self::NO_CONCEPT {
            ConceptId::NONE
        } else {
            ConceptId::new((word >> 1) as Cint64)
        }
    }
    /// `CNegLinkerBase` negation bit (`getNegation`).
    pub fn get_negation(&self) -> bool {
        self.concept_and_negation & 1 != 0
    }
    /// Port of `getConceptTag` (`return getData()->getConceptTag()`).
    pub fn get_concept_tag(&self, onto: &OntologyArenas) -> Cint64 {
        onto.concept(self.get_concept()).get_concept_tag()
    }
    /// Port of `getTerminologyTag` (`return getData()->getTerminologyTag()`).
    pub fn get_terminology_tag(&self, onto: &OntologyArenas) -> Cint64 {
        onto.concept(self.get_concept()).get_terminology_tag()
    }
    /// Port of `getNextConceptDesciptor` (`return getNext()`).
    pub fn get_next_concept_desciptor(&self) -> ConceptSaturationDescriptorId {
        self.next.get()
    }
    /// `CNegLinkerBase::setNext`.
    pub fn set_next(&mut self, next: ConceptSaturationDescriptorId) -> &mut Self {
        self.next = Id32::new(next);
        self
    }
}

// ===========================================================================
// CConceptSaturationProcessLinker  (CLinkerBase<CConceptSaturationDescriptor*,Self>)
// ===========================================================================

/// Port of `CConceptSaturationProcessLinker`.
///
/// A queued concept-application linker carrying the concept saturation
/// descriptor to (re)apply. The `CLinkerBase` base carries the descriptor
/// (`getData()`) and the intrusive self next-link.
#[derive(Clone)]
pub struct ConceptSaturationProcessLinker {
    /// `CLinkerBase` data (the carried concept saturation descriptor).
    pub data: ConceptSaturationDescriptorId,
    /// `CLinkerBase` intrusive next link.
    pub next: ConceptSaturationProcessLinkerId,
}

impl Default for ConceptSaturationProcessLinker {
    fn default() -> Self {
        ConceptSaturationProcessLinker {
            data: ConceptSaturationDescriptorId::NONE,
            next: ConceptSaturationProcessLinkerId::NONE,
        }
    }
}

impl ConceptSaturationProcessLinker {
    /// Port of `CConceptSaturationProcessLinker::CConceptSaturationProcessLinker`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initConceptSaturationProcessLinker` (`initLinker(conPilDes)`).
    ///
    /// KONCLUDE-PORT-NOTE[api]: `CLinkerBase::initLinker(data)` RESETS the next
    /// pointer — a pool-reused linker that kept its stale `next` created a CYCLE
    /// in the node's process-linker chain and the chain-append walk span forever
    /// (gdb-proven on the first saturation-first test run).
    pub fn init_concept_saturation_process_linker(
        &mut self,
        con_pil_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.data = con_pil_des;
        self.next = ConceptSaturationProcessLinkerId::NONE;
        self
    }
    /// Port of `getConceptSaturationDescriptor` (`return getData()`).
    pub fn get_concept_saturation_descriptor(&self) -> ConceptSaturationDescriptorId {
        self.data
    }
    /// `CLinkerBase::getNext`.
    pub fn get_next(&self) -> ConceptSaturationProcessLinkerId {
        self.next
    }
    /// `CLinkerBase::setNext`.
    pub fn set_next(&mut self, next: ConceptSaturationProcessLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

// ===========================================================================
// CRoleSaturationProcessLinker  (CLinkerBase<CRole*,Self>)
// ===========================================================================

/// Port of `CRoleSaturationProcessLinker`.
///
/// A queued role-application linker carrying the role to (re)process.
#[derive(Clone)]
pub struct RoleSaturationProcessLinker {
    /// `CLinkerBase` data (the carried role).
    pub data: RoleId,
    /// `CLinkerBase` intrusive next link.
    pub next: RoleSaturationProcessLinkerId,
}

impl Default for RoleSaturationProcessLinker {
    fn default() -> Self {
        RoleSaturationProcessLinker {
            data: RoleId::NONE,
            next: RoleSaturationProcessLinkerId::NONE,
        }
    }
}

impl RoleSaturationProcessLinker {
    /// Port of `CRoleSaturationProcessLinker::CRoleSaturationProcessLinker`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initRoleProcessLinker` (`initLinker(role)`).
    pub fn init_role_process_linker(&mut self, role: RoleId) -> &mut Self {
        self.data = role;
        self
    }
    /// Port of `getRole` (`return getData()`).
    pub fn get_role(&self) -> RoleId {
        self.data
    }
    /// `CLinkerBase::getNext`.
    pub fn get_next(&self) -> RoleSaturationProcessLinkerId {
        self.next
    }
    /// `CLinkerBase::setNext`.
    pub fn set_next(&mut self, next: RoleSaturationProcessLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

// ===========================================================================
// CBackwardSaturationPropagationLink  (CLinkerBase<CRole*,Self> + source)
// ===========================================================================

/// Port of `CBackwardSaturationPropagationLink`.
///
/// An inverse-side propagation edge: the role (`getData()`) plus the source
/// saturation node the propagation came from.
#[derive(Clone)]
pub struct BackwardSaturationPropagationLink {
    /// `CLinkerBase` data (the link role).
    role: Id32<super::super::model::role::Role>,
    /// `mSourceIndividual`.
    source_individual: Id32<super::super::process::sat_node::IndividualSaturationProcessNode>,
    /// `CLinkerBase` intrusive next link.
    next: Id32<BackwardSaturationPropagationLink>,
}

impl Default for BackwardSaturationPropagationLink {
    fn default() -> Self {
        BackwardSaturationPropagationLink {
            role: Id32::NONE,
            source_individual: Id32::NONE,
            next: Id32::NONE,
        }
    }
}

impl BackwardSaturationPropagationLink {
    /// Port of `CBackwardSaturationPropagationLink::CBackwardSaturationPropagationLink`
    /// (`mSourceIndividual = nullptr`).
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initBackwardPropagationLink` (`setData(role); mSourceIndividual = sourceIndividual`).
    pub fn init_backward_propagation_link(
        &mut self,
        source_individual: SatNodeId,
        role: RoleId,
    ) -> &mut Self {
        self.role = Id32::new(role);
        self.source_individual = Id32::new(source_individual);
        self
    }
    /// Port of `getLinkRole` (`return getData()`).
    pub fn get_link_role(&self) -> RoleId {
        self.role.get()
    }
    /// Port of `setLinkRole` (`setData(role)`).
    pub fn set_link_role(&mut self, role: RoleId) -> &mut Self {
        self.role = Id32::new(role);
        self
    }
    /// Port of `getSourceIndividual` (`return mSourceIndividual`).
    pub fn get_source_individual(&self) -> SatNodeId {
        self.source_individual.get()
    }
    /// `CLinkerBase::getNext`.
    pub fn get_next(&self) -> BackwardSaturationPropagationLinkId {
        self.next.get()
    }
    /// `CLinkerBase::setNext`.
    pub fn set_next(&mut self, next: BackwardSaturationPropagationLinkId) -> &mut Self {
        self.next = Id32::new(next);
        self
    }
}

// ===========================================================================
// CBackwardSaturationPropagationReapplyDescriptor
// ===========================================================================

/// Port of `CBackwardSaturationPropagationReapplyDescriptor`.
///
/// The reapply descriptor chain is carried by
/// `CRoleBackwardSaturationPropagationHashData`. The W132 updater slice only
/// needs the hash's backward-propagation link chain, but the descriptor is part of
/// the same Konclude data record and is ported here as the faithful satellite.
#[derive(Clone)]
pub struct BackwardSaturationPropagationReapplyDescriptor {
    /// `CLinkerBase` data.
    pub concept_saturation_descriptor: ConceptSaturationDescriptorId,
    /// `CLinkerBase` intrusive next link.
    pub next: BackwardSaturationPropagationReapplyDescriptorId,
}

impl Default for BackwardSaturationPropagationReapplyDescriptor {
    fn default() -> Self {
        Self {
            concept_saturation_descriptor: ConceptSaturationDescriptorId::NONE,
            next: BackwardSaturationPropagationReapplyDescriptorId::NONE,
        }
    }
}

impl BackwardSaturationPropagationReapplyDescriptor {
    /// Port of `CBackwardSaturationPropagationReapplyDescriptor::CBackwardSaturationPropagationReapplyDescriptor`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initBackwardPropagationReapplyDescriptor(CConceptSaturationDescriptor*)`.
    pub fn init_backward_propagation_reapply_descriptor(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.concept_saturation_descriptor = con_des;
        self.next = Self::default().next;
        self
    }

    /// Port of `initBackwardPropagationReapplyDescriptor(CBackwardSaturationPropagationReapplyDescriptor*)`.
    pub fn init_backward_propagation_reapply_descriptor_copy(
        &mut self,
        reapply_des: &BackwardSaturationPropagationReapplyDescriptor,
    ) -> &mut Self {
        self.concept_saturation_descriptor = reapply_des.concept_saturation_descriptor;
        self.next = reapply_des.next;
        self
    }

    /// Port of `getReapplyConceptSaturationDescriptor`.
    pub fn get_reapply_concept_saturation_descriptor(&self) -> ConceptSaturationDescriptorId {
        self.concept_saturation_descriptor
    }

    /// `CLinkerBase::getNext`.
    pub fn get_next(&self) -> BackwardSaturationPropagationReapplyDescriptorId {
        self.next
    }

    /// `CLinkerBase::setNext`.
    pub fn set_next(
        &mut self,
        next: BackwardSaturationPropagationReapplyDescriptorId,
    ) -> &mut Self {
        self.next = next;
        self
    }
}

// ===========================================================================
// CRoleBackwardSaturationPropagationHash(Data)
// ===========================================================================

/// Port of `CRoleBackwardSaturationPropagationHashData`.
#[derive(Clone)]
pub struct RoleBackwardSaturationPropagationHashData {
    /// `CBackwardSaturationPropagationLink* mLinkLinker`.
    pub link_linker: BackwardSaturationPropagationLinkId,
    /// `CBackwardSaturationPropagationReapplyDescriptor* mReapplyLinker`.
    pub reapply_linker: BackwardSaturationPropagationReapplyDescriptorId,
    /// w6 (lane mode 2): the role-chain automaton transitions over this role
    /// that wait here for predecessors and successors, as a shared set (0 =
    /// none). They have no descriptor in the `reapply_linker` chain. The
    /// set belongs to `ProcessContext::sat_lane.sets`.
    pub reapply_set: u32,
    /// `bool mSelfConnected`.
    pub self_connected: bool,
    /// `mutable bool mRoleALLConceptsProcessingQueued`.
    pub role_all_concepts_processing_queued: bool,
    /// `mutable bool mRolePredecessorMergingQueuingRequired`.
    pub role_predecessor_merging_queuing_required: bool,
    /// `mutable bool mRolePredecessorMergingProcessingQueued`.
    pub role_predecessor_merging_processing_queued: bool,
}

impl Default for RoleBackwardSaturationPropagationHashData {
    fn default() -> Self {
        Self {
            link_linker: BackwardSaturationPropagationLinkId::NONE,
            reapply_linker: BackwardSaturationPropagationReapplyDescriptorId::NONE,
            reapply_set: 0,
            self_connected: false,
            role_all_concepts_processing_queued: false,
            role_predecessor_merging_queuing_required: false,
            role_predecessor_merging_processing_queued: false,
        }
    }
}

impl RoleBackwardSaturationPropagationHashData {
    /// Port of `CRoleBackwardSaturationPropagationHashData::CRoleBackwardSaturationPropagationHashData`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Whether a universal restriction over the role waits here (in the
    /// chain or in the shared set).
    #[inline]
    pub fn has_reapply(&self) -> bool {
        self.reapply_linker.is_some() || self.reapply_set != 0
    }

    /// Port of the C++ copy constructor.
    pub fn copy_without_links(data: &Self) -> Self {
        Self {
            link_linker: BackwardSaturationPropagationLinkId::NONE,
            reapply_linker: data.reapply_linker,
            reapply_set: data.reapply_set,
            self_connected: data.self_connected,
            role_all_concepts_processing_queued: false,
            role_predecessor_merging_queuing_required: false,
            role_predecessor_merging_processing_queued: false,
        }
    }
}

/// Port of `CRoleBackwardSaturationPropagationHash`.
#[derive(Clone)]
pub struct RoleBackwardSaturationPropagationHash {
    /// `CProcessContext* mContext`.
    pub context: Cint64,
    /// `CPROCESSHASH<CRole*, CRoleBackwardSaturationPropagationHashData>`.
    pub role_back_prop_data_hash: SaturationRoleIdMap<RoleBackwardSaturationPropagationHashData>,
    /// `bool mSelfConnected`.
    pub self_connected: bool,
}

impl Default for RoleBackwardSaturationPropagationHash {
    fn default() -> Self {
        Self {
            context: INVALID,
            role_back_prop_data_hash: SaturationRoleIdMap::default(),
            self_connected: false,
        }
    }
}

impl RoleBackwardSaturationPropagationHash {
    /// Port of `CRoleBackwardSaturationPropagationHash::CRoleBackwardSaturationPropagationHash`.
    pub fn new(context: Cint64) -> Self {
        Self {
            context,
            ..Default::default()
        }
    }

    /// Port of `initRoleBackwardSaturationPropagationHash`.
    pub fn init_role_backward_saturation_propagation_hash(&mut self) -> &mut Self {
        self.role_back_prop_data_hash.clear();
        self.self_connected = false;
        self
    }

    /// Port of `getBackwardPropagationBackwardPropagationConceptDescriptor`.
    pub fn get_backward_propagation_backward_propagation_concept_descriptor(
        &self,
        role: RoleId,
    ) -> BackwardSaturationPropagationReapplyDescriptorId {
        self.role_back_prop_data_hash
            .get(&role)
            .map(|data| data.reapply_linker)
            .unwrap_or(BackwardSaturationPropagationReapplyDescriptorId::NONE)
    }

    /// Port of `getRoleBackwardPropagationDataHash`.
    pub fn get_role_backward_propagation_data_hash(
        &self,
    ) -> &SaturationRoleIdMap<RoleBackwardSaturationPropagationHashData> {
        &self.role_back_prop_data_hash
    }

    /// Mutable counterpart of `getRoleBackwardPropagationDataHash`.
    pub fn get_role_backward_propagation_data_hash_mut(
        &mut self,
    ) -> &mut SaturationRoleIdMap<RoleBackwardSaturationPropagationHashData> {
        &mut self.role_back_prop_data_hash
    }
}

// ===========================================================================
// CSaturationSuccessorData
// ===========================================================================

/// Compact representation of Konclude's creation-role linker.
///
/// Successor updates retain historical records and copy their creation-role
/// linker. A plain `Vec` deep-copied that linker into every historical record;
/// ORE1194 consequently reserved hundreds of millions of tiny allocations.
/// Nearly every linker has zero or one role, so storing one role inline removes
/// those allocations while preserving ordinary value semantics. The rare
/// multi-role linker spills to the heap through `SmallVec`.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct CompactCreationRoleLinks(SmallVec<[NegLink<RoleId>; 1]>);

impl CompactCreationRoleLinks {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn diagnostic_heap_storage(&self) -> Option<(usize, usize, usize)> {
        self.0
            .spilled()
            .then_some((self.0.as_ptr() as usize, self.0.len(), self.0.capacity()))
    }
}

impl From<Vec<NegLink<RoleId>>> for CompactCreationRoleLinks {
    fn from(value: Vec<NegLink<RoleId>>) -> Self {
        Self(value.into_iter().collect())
    }
}

impl std::ops::Deref for CompactCreationRoleLinks {
    type Target = SmallVec<[NegLink<RoleId>; 1]>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for CompactCreationRoleLinks {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl IntoIterator for CompactCreationRoleLinks {
    type Item = NegLink<RoleId>;
    type IntoIter = smallvec::IntoIter<[NegLink<RoleId>; 1]>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// Head of a creation-role list held in the process context's cell pool
/// (`ProcessContext::creation_roles`). Konclude keeps `mCreationRoleLinker` as
/// a pointer to a linker chain, and a successor record created by
/// `forceNewCreation` takes over its predecessor's chain pointer, so the
/// records of one successor share one chain. The port shares cells the same
/// way, but keeps cells immutable: adding a role puts one new cell in front,
/// and negating a role copies only the cells in front of it. Each record
/// therefore sees exactly the list it saw when it owned a private copy.
/// `0` is the empty list; otherwise the value is the cell index plus one.
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
pub struct CreationRoleList(pub(crate) u32);

impl CreationRoleList {
    pub const EMPTY: Self = CreationRoleList(0);
    #[inline]
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// One immutable cell of a shared creation-role list.
///
/// Packs `negated` into bit 31 of `role_and_neg` and stores the per-creation-role
/// required pairwise-distinct successor cardinality in `succ_count` (keeping the
/// 12-byte cell size unchanged), so sibling sub-roles and super-roles sharing a
/// `(role, succ_key)` bucket never bleed cardinality onto one another.
#[derive(Copy, Clone, Debug)]
pub struct CreationRoleCell {
    /// Bit 31 is `negated`; bits 0..31 hold `role.raw + 1` (so `RoleId::NONE` is `0`).
    pub(crate) role_and_neg: u32,
    /// Required pairwise-distinct successor count for this creation role alone.
    pub(crate) succ_count: u32,
    pub(crate) next: CreationRoleList,
}

impl CreationRoleCell {
    const NEGATED_BIT: u32 = 1 << 31;
    const ROLE_MASK: u32 = !Self::NEGATED_BIT;

    #[inline]
    pub fn new(link: NegLink<RoleId>, succ_count: Cint64, next: CreationRoleList) -> Self {
        let role = u32::try_from(link.target.raw + 1).expect("role id fits in u31");
        debug_assert!(role & Self::NEGATED_BIT == 0, "role id fits in 31 bits");
        let role_and_neg = role | if link.negated { Self::NEGATED_BIT } else { 0 };
        let succ_count = u32::try_from(succ_count.max(0)).unwrap_or(u32::MAX);
        CreationRoleCell {
            role_and_neg,
            succ_count,
            next,
        }
    }
    #[inline]
    pub fn link(&self) -> NegLink<RoleId> {
        NegLink {
            target: RoleId::new((self.role_and_neg & Self::ROLE_MASK) as Cint64 - 1),
            negated: (self.role_and_neg & Self::NEGATED_BIT) != 0,
        }
    }
    #[inline]
    pub fn succ_count(&self) -> Cint64 {
        self.succ_count as Cint64
    }
}

/// Port of `CSaturationSuccessorData`.
///
/// A per-successor record in a `CLinkedRoleSaturationSuccessorData`'s
/// successor-node map: counts, the successor saturation node, the creation-role
/// chain (`CXNegLinker<CRole*>*` → `Vec<NegLink<RoleId>>`), and the intrusive
/// next-link in the per-role bucket.
#[derive(Clone)]
pub struct SaturationSuccessorData {
    /// `mSuccCount`.
    pub succ_count: Cint64,
    /// `mActiveCount` (declared `cint64`; the ctor seeds it `false` → `0`).
    pub active_count: Cint64,
    /// `mExtension`.
    pub extension: bool,
    /// `mVALUENominalConnection`.
    pub value_nominal_connection: bool,
    /// `mVALUENominalID`.
    pub value_nominal_id: Cint64,
    /// `mSuccIndiNode`.
    succ_indi_node: Id32<super::super::process::sat_node::IndividualSaturationProcessNode>,
    /// `mNextLink`.
    next_link: Id32<SaturationSuccessorData>,
    /// `mCreationRoleLinker` (`CXNegLinker<CRole*>*`): the head of a shared,
    /// immutable list in the context's cell pool (see `CreationRoleList`).
    pub creation_role_linker: CreationRoleList,
}

impl Default for SaturationSuccessorData {
    fn default() -> Self {
        SaturationSuccessorData {
            succ_count: 0,
            active_count: 0,
            extension: false,
            value_nominal_connection: false,
            value_nominal_id: 0,
            succ_indi_node: Id32::NONE,
            next_link: Id32::NONE,
            creation_role_linker: CreationRoleList::EMPTY,
        }
    }
}

impl SaturationSuccessorData {
    /// Port of `CSaturationSuccessorData::CSaturationSuccessorData`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `getSuccessorIndividualNode`.
    pub fn get_successor_individual_node(&self) -> SatNodeId {
        self.succ_indi_node.get()
    }
    /// Port of `setSuccessorIndividualNode`.
    pub fn set_successor_individual_node(&mut self, succ_indi_node: SatNodeId) -> &mut Self {
        self.succ_indi_node = Id32::new(succ_indi_node);
        self
    }
    /// Port of `getSuccessorCount`.
    pub fn get_successor_count(&self) -> Cint64 {
        self.succ_count
    }
    /// Port of `setSuccessorCount`.
    pub fn set_successor_count(&mut self, succ_count: Cint64) -> &mut Self {
        self.succ_count = succ_count;
        self
    }
    /// Port of `getActiveCount`.
    pub fn get_active_count(&self) -> Cint64 {
        self.active_count
    }
    /// Port of `setActiveCount`.
    pub fn set_active_count(&mut self, active_count: Cint64) -> &mut Self {
        self.active_count = active_count;
        self
    }
    /// Port of `isActive`.
    pub fn is_active(&self) -> bool {
        self.active_count > 0
    }
    /// Port of `getNext`.
    pub fn get_next(&self) -> SaturationSuccessorDataId {
        self.next_link.get()
    }
    /// Port of `setNext`.
    pub fn set_next(&mut self, next_link: SaturationSuccessorDataId) -> &mut Self {
        self.next_link = Id32::new(next_link);
        self
    }
}

/// Port of `CIndividualSaturationSuccessorLinkDataLinker`.
///
/// Konclude's linker is `CLinkerBase<CSaturationSuccessorData*, ...>`: the data
/// payload is a successor-data record and the base next pointer chains linkers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndividualSaturationSuccessorLinkDataLinker {
    /// `CLinkerBase` data.
    pub successor_link_data: SaturationSuccessorDataId,
    /// Intrusive next pointer.
    pub next: IndividualSaturationSuccessorLinkDataLinkerId,
}

impl Default for IndividualSaturationSuccessorLinkDataLinker {
    fn default() -> Self {
        Self {
            successor_link_data: SaturationSuccessorDataId::NONE,
            next: IndividualSaturationSuccessorLinkDataLinkerId::NONE,
        }
    }
}

impl IndividualSaturationSuccessorLinkDataLinker {
    /// Port of `CIndividualSaturationSuccessorLinkDataLinker::CIndividualSaturationSuccessorLinkDataLinker`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initSuccessorLinkDataLinker`.
    pub fn init_successor_link_data_linker(
        &mut self,
        succ_link_data: SaturationSuccessorDataId,
    ) -> &mut Self {
        self.successor_link_data = succ_link_data;
        self.next = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        self
    }

    /// Port of `CLinkerBase::getData`.
    pub fn get_data(&self) -> SaturationSuccessorDataId {
        self.successor_link_data
    }

    /// Port of `CLinkerBase::getNext`.
    pub fn get_next(&self) -> IndividualSaturationSuccessorLinkDataLinkerId {
        self.next
    }

    /// Port of `CLinkerBase::setNext`.
    pub fn set_next(&mut self, next: IndividualSaturationSuccessorLinkDataLinkerId) -> &mut Self {
        self.next = next;
        self
    }

    /// Port of `CLinkerBase::clearNext`.
    pub fn clear_next(&mut self) -> &mut Self {
        self.next = IndividualSaturationSuccessorLinkDataLinkerId::NONE;
        self
    }
}

// ===========================================================================
// CLinkedRoleSaturationSuccessorData
// ===========================================================================

/// Compact sorted map from successor node id (`Cint64`) to
/// `SaturationSuccessorDataId` (`CLinkedRoleSaturationSuccessorData::mSuccNodeDataMap`).
///
/// Nearly every `LinkedRoleSaturationSuccessorData` record has zero or one
/// successor. `std::collections::BTreeMap<Cint64, SaturationSuccessorDataId>`
/// allocates a 192-byte heap leaf node on the first insertion; storing up to one
/// `(key, value)` pair inline in a sorted `SmallVec` keeps the struct size at
/// 24 bytes, preserves ascending `Cint64` iteration order, and avoids heap
/// allocation for zero- and one-successor buckets.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct CompactSuccessorNodeDataMap(SmallVec<[(Cint64, SaturationSuccessorDataId); 1]>);

impl CompactSuccessorNodeDataMap {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn get(&self, key: &Cint64) -> Option<&SaturationSuccessorDataId> {
        match self.0.as_slice() {
            [] => None,
            [(k0, v0)] => (*k0 == *key).then_some(v0),
            slice => slice
                .binary_search_by_key(key, |(k, _)| *k)
                .ok()
                .map(|idx| &slice[idx].1),
        }
    }

    #[inline]
    pub fn contains_key(&self, key: &Cint64) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    pub fn insert(
        &mut self,
        key: Cint64,
        value: SaturationSuccessorDataId,
    ) -> Option<SaturationSuccessorDataId> {
        match self.0.as_mut_slice() {
            [] => {
                self.0.push((key, value));
                None
            }
            [(k0, v0)] => {
                if *k0 == key {
                    Some(std::mem::replace(v0, value))
                } else if *k0 < key {
                    self.0.push((key, value));
                    None
                } else {
                    self.0.insert(0, (key, value));
                    None
                }
            }
            slice => match slice.binary_search_by_key(&key, |(k, _)| *k) {
                Ok(idx) => Some(std::mem::replace(&mut self.0[idx].1, value)),
                Err(idx) => {
                    self.0.insert(idx, (key, value));
                    None
                }
            },
        }
    }

    #[inline]
    pub fn remove(&mut self, key: &Cint64) -> Option<SaturationSuccessorDataId> {
        let idx = self.0.binary_search_by_key(key, |(k, _)| *k).ok()?;
        Some(self.0.remove(idx).1)
    }

    #[inline]
    pub fn iter(&self) -> impl Iterator<Item = (&Cint64, &SaturationSuccessorDataId)> {
        self.0.iter().map(|(k, v)| (k, v))
    }

    #[inline]
    pub fn values(&self) -> impl Iterator<Item = &SaturationSuccessorDataId> {
        self.0.iter().map(|(_, v)| v)
    }

    #[inline]
    pub fn keys(&self) -> impl Iterator<Item = &Cint64> {
        self.0.iter().map(|(k, _)| k)
    }
}

/// Port of `CLinkedRoleSaturationSuccessorData`.
///
/// The per-role bucket in a `CLinkedRoleSaturationSuccessorHash`: a
/// `CPROCESSMAP<cint64,CSaturationSuccessorData*>` keyed by successor node id,
/// the last successor link, the count, the (opaque) successor extension data,
/// and the ALL/FUNCTIONAL processing-queue flags.
#[derive(Clone)]
pub struct LinkedRoleSaturationSuccessorData {
    /// `mSuccNodeDataMap` (`CPROCESSMAP<cint64,CSaturationSuccessorData*>`).
    /// KONCLUDE-PORT-NOTE[ordering]: `CPROCESSMAP` is a sorted map — every
    /// verdict-relevant walk (collectATMOSTConceptRelevantSuccessors, the
    /// successor extensions) iterates it in individual-id order.
    pub succ_node_data_map: CompactSuccessorNodeDataMap,
    /// `mLastLink`.
    pub last_link: SaturationSuccessorDataId,
    /// `mSuccCount`.
    pub succ_count: Cint64,
    /// `mExtensionData`.
    pub extension_data: SaturationSuccessorExtensionDataId,
    /// `mRoleALLConceptsProcessingQueued`.
    pub role_all_concepts_processing_queued: bool,
    /// `mRoleFUNCTIONALConceptsProcessingQueued`.
    pub role_functional_concepts_processing_queued: bool,
    /// `mRoleFUNCTIONALConceptsQueuingRequired`.
    pub role_functional_concepts_queuing_required: bool,
    /// `mRoleALLConceptsQueuingRequired`.
    pub role_all_concepts_queuing_required: bool,
    /// Monotonic epoch bumped whenever a new active successor or active
    /// creation-role is added to this bucket (0 is reserved for "unprocessed").
    /// Fits in the 4-byte alignment padding after the four `bool` flags.
    pub active_successor_epoch: u32,
}

impl Default for LinkedRoleSaturationSuccessorData {
    fn default() -> Self {
        LinkedRoleSaturationSuccessorData {
            succ_node_data_map: CompactSuccessorNodeDataMap::new(),
            last_link: SaturationSuccessorDataId::NONE,
            succ_count: 0,
            extension_data: SaturationSuccessorExtensionDataId::NONE,
            role_all_concepts_processing_queued: false,
            role_functional_concepts_processing_queued: false,
            role_functional_concepts_queuing_required: false,
            role_all_concepts_queuing_required: false,
            active_successor_epoch: 1,
        }
    }
}

impl LinkedRoleSaturationSuccessorData {
    /// Port of `CLinkedRoleSaturationSuccessorData::CLinkedRoleSaturationSuccessorData`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `getSuccessorNodeDataMap` (`return &mSuccNodeDataMap`).
    pub fn get_successor_node_data_map(&self) -> &CompactSuccessorNodeDataMap {
        &self.succ_node_data_map
    }
    /// Mutable accessor for the successor-node map (`create == true` path).
    pub fn get_successor_node_data_map_mut(&mut self) -> &mut CompactSuccessorNodeDataMap {
        &mut self.succ_node_data_map
    }
    /// Port of `getLastSuccessorLinkData` (`return mLastLink`).
    pub fn get_last_successor_link_data(&self) -> SaturationSuccessorDataId {
        self.last_link
    }
    /// Port of `getSuccessorCount` (`return mSuccCount`).
    pub fn get_successor_count(&self) -> Cint64 {
        self.succ_count
    }
    /// Port of `setSuccessorCount`.
    pub fn set_successor_count(&mut self, succ_count: Cint64) -> &mut Self {
        self.succ_count = succ_count;
        self
    }
    /// Port of `setLastSuccessorLinkData`.
    pub fn set_last_successor_link_data(
        &mut self,
        last_link: SaturationSuccessorDataId,
    ) -> &mut Self {
        self.last_link = last_link;
        self.bump_active_successor_epoch();
        self
    }
    /// Advance `active_successor_epoch` (skipping `0`, which marks an
    /// unprocessed predecessor-merge cursor).
    #[inline]
    pub fn bump_active_successor_epoch(&mut self) {
        self.active_successor_epoch = self.active_successor_epoch.wrapping_add(1);
        if self.active_successor_epoch == 0 {
            self.active_successor_epoch = 1;
        }
    }
    /// Port of `getSucessorExtensionData` (`return mExtensionData`).
    pub fn get_sucessor_extension_data(&self) -> SaturationSuccessorExtensionDataId {
        self.extension_data
    }
}

// ===========================================================================
// CSaturationSuccessorExtensionData
// ===========================================================================

/// Port of `CSaturationSuccessorExtensionData`.
#[derive(Clone)]
pub struct SaturationSuccessorExtensionData {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mLastExaminedLinkLinker`.
    pub last_examined_link_linker: SaturationSuccessorDataId,
    /// `mLastExaminedALLConReaDes`.
    pub last_examined_all_concept_reapply_descriptor:
        BackwardSaturationPropagationReapplyDescriptorId,
    /// w6: the `reapply_set` of the role when it was last examined.
    pub last_examined_reapply_set: u32,
}

impl Default for SaturationSuccessorExtensionData {
    fn default() -> Self {
        Self {
            process_context: INVALID,
            last_examined_link_linker: SaturationSuccessorDataId::NONE,
            last_examined_all_concept_reapply_descriptor:
                BackwardSaturationPropagationReapplyDescriptorId::NONE,
            last_examined_reapply_set: 0,
        }
    }
}

impl SaturationSuccessorExtensionData {
    /// Port of `CSaturationSuccessorExtensionData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        Self {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initSuccessorExtensionData`.
    pub fn init_successor_extension_data(&mut self) -> &mut Self {
        self.last_examined_all_concept_reapply_descriptor =
            BackwardSaturationPropagationReapplyDescriptorId::NONE;
        self.last_examined_reapply_set = 0;
        self.last_examined_link_linker = SaturationSuccessorDataId::NONE;
        self
    }

    /// Port of `getLastExaminedALLConceptReapplyDescriptor`.
    pub fn get_last_examined_all_concept_reapply_descriptor(
        &self,
    ) -> BackwardSaturationPropagationReapplyDescriptorId {
        self.last_examined_all_concept_reapply_descriptor
    }

    /// Port of `setLastExaminedALLConceptReapplyDescriptor`.
    pub fn set_last_examined_all_concept_reapply_descriptor(
        &mut self,
        rea_des: BackwardSaturationPropagationReapplyDescriptorId,
    ) -> &mut Self {
        self.last_examined_all_concept_reapply_descriptor = rea_des;
        self
    }

    /// Port of `getLastExaminedLinkLinker`.
    pub fn get_last_examined_link_linker(&self) -> SaturationSuccessorDataId {
        self.last_examined_link_linker
    }

    /// Port of `setLastExaminedLinkLinker`.
    pub fn set_last_examined_link_linker(
        &mut self,
        link_linker: SaturationSuccessorDataId,
    ) -> &mut Self {
        self.last_examined_link_linker = link_linker;
        self
    }
}

// ===========================================================================
// CLinkedRoleSaturationSuccessorHash
// ===========================================================================

/// Port of `CLinkedRoleSaturationSuccessorHash`.
///
/// The per-node role→successor-bucket hash
/// (`CPROCESSHASH<CRole*,CLinkedRoleSaturationSuccessorData*>`) plus the
/// last-examined concept-descriptor / role-assertion-linker cursors.
///
/// KONCLUDE-PORT-NOTE[api]: the mutating successor-management surface
/// (`addLinkedSuccessor`, `hasActiveLinkedSuccessor`, `deactivateLinkedSuccessor`,
/// `reduceLinkedSuccessorCount`, …) walks the (opaque) `CSaturationSuccessorExtensionData`
/// / `CSaturationSuccessorRoleAssertionLinker` and allocates `CSaturationSuccessorData`
/// from the pool; those bodies are `W4.5-DEFER` until the extension/assertion-linker
/// sub-structs port. The struct + ctor + map/cursor accessors are ported here so
/// the per-node extension data and the s-units can hold and thread the hash.
#[derive(Clone)]
pub struct LinkedRoleSaturationSuccessorHash {
    /// `mRoleSuccDataHash` (`CPROCESSHASH<CRole*,CLinkedRoleSaturationSuccessorData*>`).
    pub role_succ_data_hash: SaturationRoleIdMap<LinkedRoleSaturationSuccessorDataId>,
    /// `mLastExaminedConDes`.
    pub last_examined_con_des: ConceptSaturationDescriptorId,
    /// w6: the automaton set of the label when `last_examined_con_des` was
    /// recorded (family members are not in the chain, so the head alone no
    /// longer says whether the label grew).
    pub last_examined_lane_set: u32,
    /// `mLastExaminedRoleAssLinker` (`CSaturationSuccessorRoleAssertionLinker*`, opaque).
    pub last_examined_role_ass_linker: Cint64,
    /// True once `create_ancestor_successor_merging_extension` has installed a
    /// genuinely new predecessor-merge extension link on this node (not already
    /// covered by a non-extension link from this node's own label/assertions).
    /// Copy-dependent nodes do not receive those structural extension links, so
    /// any existing or future copy-dependent of a flagged node is conservatively
    /// marked `INDSATFLAGINSUFFICIENT` (monotone O(|V| + |E_copy|)).
    pub has_predecessor_merged_extension_link: bool,
}

impl Default for LinkedRoleSaturationSuccessorHash {
    fn default() -> Self {
        LinkedRoleSaturationSuccessorHash {
            role_succ_data_hash: SaturationRoleIdMap::default(),
            last_examined_con_des: ConceptSaturationDescriptorId::NONE,
            last_examined_lane_set: 0,
            last_examined_role_ass_linker: INVALID,
            has_predecessor_merged_extension_link: false,
        }
    }
}

impl LinkedRoleSaturationSuccessorHash {
    /// Port of `CLinkedRoleSaturationSuccessorHash::CLinkedRoleSaturationSuccessorHash`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initRoleSuccessorHash` (clears the per-test state).
    pub fn init_role_successor_hash(&mut self) -> &mut Self {
        self.role_succ_data_hash.clear();
        self.last_examined_con_des = ConceptSaturationDescriptorId::NONE;
        self.last_examined_lane_set = 0;
        self.last_examined_role_ass_linker = INVALID;
        self.has_predecessor_merged_extension_link = false;
        self
    }
    /// Port of `copyRoleSuccessorHash` (copy-construct the per-test state).
    pub fn copy_role_successor_hash(
        &mut self,
        copy: &LinkedRoleSaturationSuccessorHash,
    ) -> &mut Self {
        self.role_succ_data_hash = copy.role_succ_data_hash.clone();
        self.last_examined_con_des = copy.last_examined_con_des;
        self.last_examined_lane_set = copy.last_examined_lane_set;
        self.last_examined_role_ass_linker = copy.last_examined_role_ass_linker;
        self.has_predecessor_merged_extension_link = copy.has_predecessor_merged_extension_link;
        self
    }
    /// Port of `getLinkedRoleSuccessorHash` (`return &mRoleSuccDataHash`).
    pub fn get_linked_role_successor_hash(
        &self,
    ) -> &SaturationRoleIdMap<LinkedRoleSaturationSuccessorDataId> {
        &self.role_succ_data_hash
    }
    /// Port of `hasLinkedRoleSuccessorData` (`return mRoleSuccDataHash.contains(role)`).
    pub fn has_linked_role_successor_data(&self, role: RoleId) -> bool {
        self.role_succ_data_hash.contains_key(&role)
    }
    /// Port of `getLinkedRoleSuccessorData(role,false)`.
    ///
    /// The `create == true` overload allocates through `ProcessContext`; see
    /// `ProcessContext::linked_role_successor_data`.
    pub fn get_linked_role_successor_data(
        &self,
        role: RoleId,
    ) -> LinkedRoleSaturationSuccessorDataId {
        self.role_succ_data_hash
            .get(&role)
            .copied()
            .unwrap_or(LinkedRoleSaturationSuccessorDataId::NONE)
    }
    /// Port of `getLastExaminedConceptDescriptor` (`return mLastExaminedConDes`).
    pub fn get_last_examined_concept_descriptor(&self) -> ConceptSaturationDescriptorId {
        self.last_examined_con_des
    }
    /// Port of `setLastExaminedConceptDescriptor` (`mLastExaminedConDes = conDes`).
    pub fn set_last_examined_concept_descriptor(
        &mut self,
        con_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.last_examined_con_des = con_des;
        self
    }
    /// Port of `getLastExaminedRoleAssertionLinker` (`return mLastExaminedRoleAssLinker`).
    pub fn get_last_examined_role_assertion_linker(&self) -> Cint64 {
        self.last_examined_role_ass_linker
    }
    /// Port of `setLastExaminedRoleAssertionLinker` (`mLastExaminedRoleAssLinker = roleAssLinker`).
    pub fn set_last_examined_role_assertion_linker(
        &mut self,
        role_ass_linker: Cint64,
    ) -> &mut Self {
        self.last_examined_role_ass_linker = role_ass_linker;
        self
    }

    // W4.5-DEFER[api]: the mutating successor-management surface
    // (`getLinkedRoleSuccessorData(role,create)`, `hasLinkedSuccessor`,
    // `hasActiveLinkedSuccessor`, `addLinkedSuccessor`, `addLinkedVALUESuccessor`,
    // `deactivateLinkedSuccessor`, `reduceLinkedSuccessorCount`,
    // `increaseLinkedSuccessorCount`, `addExtensionSuccessor`,
    // `setSuccessorMergedCreation`, `hasActiveCreationRole`) needs the
    // `CSaturationSuccessorExtensionData` port + `&mut ProcessContext` to allocate
    // `CSaturationSuccessorData`. Faithful bodies land with those sub-structs.
}

// ===========================================================================
// CLinkedDataValueAssertionSaturationData
// ===========================================================================

/// Port of the anonymous `CXLinker<CRole*>` chain owned by
/// `CLinkedDataValueAssertionSaturationData`.
#[derive(Clone)]
pub struct DataValueRoleAssertionLinker {
    /// `CLinkerBase` data (`CRole*`).
    pub data: RoleId,
    /// Intrusive next link.
    pub next: DataValueRoleAssertionLinkerId,
}

impl Default for DataValueRoleAssertionLinker {
    fn default() -> Self {
        DataValueRoleAssertionLinker {
            data: RoleId::NONE,
            next: DataValueRoleAssertionLinkerId::NONE,
        }
    }
}

impl DataValueRoleAssertionLinker {
    /// Port of `CXLinker<CRole*>::CXLinker`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initLinker(dataRole)`.
    pub fn init_linker(&mut self, data_role: RoleId) -> &mut Self {
        self.data = data_role;
        self.next = DataValueRoleAssertionLinkerId::NONE;
        self
    }
    /// Port of `getData()`.
    pub fn get_data(&self) -> RoleId {
        self.data
    }
    /// Typed convenience alias for the carried `CRole*`.
    pub fn get_role(&self) -> RoleId {
        self.data
    }
    /// Port of `getNext()`.
    pub fn get_next(&self) -> DataValueRoleAssertionLinkerId {
        self.next
    }
    /// Port of `setNext(next)`.
    pub fn set_next(&mut self, next: DataValueRoleAssertionLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

/// Port of `CLinkedDataValueAssertionSaturationData`.
///
/// Konclude stores only a role-linker chain here. The `CDataLiteral*` parameter
/// of `addDataValueAssertion` is unused in the C++ implementation; the Rust
/// context helper keeps it as an opaque `Cint64` argument and ignores it
/// likewise.
#[derive(Clone)]
pub struct LinkedDataValueAssertionSaturationData {
    /// `mContext` (opaque per-test owner handle).
    pub process_context: Cint64,
    /// `mDataRoleLinker`.
    pub data_role_linker: DataValueRoleAssertionLinkerId,
}

impl Default for LinkedDataValueAssertionSaturationData {
    fn default() -> Self {
        LinkedDataValueAssertionSaturationData {
            process_context: INVALID,
            data_role_linker: DataValueRoleAssertionLinkerId::NONE,
        }
    }
}

impl LinkedDataValueAssertionSaturationData {
    /// Port of `CLinkedDataValueAssertionSaturationData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        LinkedDataValueAssertionSaturationData {
            process_context,
            ..Default::default()
        }
    }
    /// Port of `initDataValueAssertionData`.
    pub fn init_data_value_assertion_data(&mut self) -> &mut Self {
        self.data_role_linker = DataValueRoleAssertionLinkerId::NONE;
        self
    }
    /// Port of `copyDataValueAssertionData`.
    ///
    /// The C++ copy is shallow: it copies the head pointer and does not clone the
    /// linker chain.
    pub fn copy_data_value_assertion_data(
        &mut self,
        copy_data_value_assertion_data: &Self,
    ) -> &mut Self {
        self.data_role_linker = copy_data_value_assertion_data.data_role_linker;
        self
    }
    /// Port of `getDataValueRoleAssertionLinker`.
    pub fn get_data_value_role_assertion_linker(&self) -> DataValueRoleAssertionLinkerId {
        self.data_role_linker
    }
}

// ===========================================================================
// CSaturationSuccessorRoleAssertionLinker
// ===========================================================================

/// Port of `CSaturationSuccessorRoleAssertionLinker`.
#[derive(Clone)]
pub struct SaturationSuccessorRoleAssertionLinker {
    /// `CLinkerBase` data (`CIndividualSaturationProcessNode*`).
    pub destination_node: SatNodeId,
    /// `CLinkerBase` intrusive next link.
    pub next: SaturationSuccessorRoleAssertionLinkerId,
    /// `mRole`.
    pub role: RoleId,
    /// `mRoleNegation`.
    pub role_negation: bool,
}

impl Default for SaturationSuccessorRoleAssertionLinker {
    fn default() -> Self {
        SaturationSuccessorRoleAssertionLinker {
            destination_node: SatNodeId::NONE,
            next: SaturationSuccessorRoleAssertionLinkerId::NONE,
            role: RoleId::NONE,
            role_negation: false,
        }
    }
}

impl SaturationSuccessorRoleAssertionLinker {
    /// Port of `CSaturationSuccessorRoleAssertionLinker::CSaturationSuccessorRoleAssertionLinker`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initSaturationSuccessorRoleAssertionLinker`.
    pub fn init_saturation_successor_role_assertion_linker(
        &mut self,
        indi_sat_node: SatNodeId,
        role: RoleId,
        role_negation: bool,
    ) -> &mut Self {
        self.destination_node = indi_sat_node;
        self.next = SaturationSuccessorRoleAssertionLinkerId::NONE;
        self.role = role;
        self.role_negation = role_negation;
        self
    }

    /// Port of `getAssertionRole`.
    pub fn get_assertion_role(&self) -> RoleId {
        self.role
    }

    /// Port of `getAssertionRoleNegation`.
    pub fn get_assertion_role_negation(&self) -> bool {
        self.role_negation
    }

    /// Port of `getAssertionDestinationNode`.
    pub fn get_assertion_destination_node(&self) -> SatNodeId {
        self.destination_node
    }

    /// Port of `getNext`.
    pub fn get_next(&self) -> SaturationSuccessorRoleAssertionLinkerId {
        self.next
    }

    /// Port of `setNext`.
    pub fn set_next(&mut self, next: SaturationSuccessorRoleAssertionLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

// ===========================================================================
// CCriticalPredecessorRoleCardinalityData / Hash
// ===========================================================================

/// Port of `CCriticalPredecessorRoleCardinalityData`.
#[derive(Clone)]
pub struct CriticalPredecessorRoleCardinalityData {
    /// `mUnproblematicConceptLinker` (`CXNegLinker<CConcept*>*`).
    pub unproblematic_concept_linker: Vec<NegLink<ConceptId>>,
}

impl Default for CriticalPredecessorRoleCardinalityData {
    fn default() -> Self {
        CriticalPredecessorRoleCardinalityData {
            unproblematic_concept_linker: Vec::new(),
        }
    }
}

impl CriticalPredecessorRoleCardinalityData {
    /// Port of `CCriticalPredecessorRoleCardinalityData::CCriticalPredecessorRoleCardinalityData`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port-facing read of `mUnproblematicConceptLinker`.
    pub fn get_unproblematic_concept_linker(&self) -> &[NegLink<ConceptId>] {
        &self.unproblematic_concept_linker
    }
}

/// Port of `CCriticalPredecessorRoleCardinalityHash`.
#[derive(Clone)]
pub struct CriticalPredecessorRoleCardinalityHash {
    /// `mContext`.
    pub process_context: Cint64,
    /// `mCriticalPredecessorRoleDataHash`.
    pub critical_predecessor_role_data_hash:
        SaturationRoleIdMap<CriticalPredecessorRoleCardinalityDataId>,
}

impl Default for CriticalPredecessorRoleCardinalityHash {
    fn default() -> Self {
        CriticalPredecessorRoleCardinalityHash {
            process_context: INVALID,
            critical_predecessor_role_data_hash: SaturationRoleIdMap::default(),
        }
    }
}

impl CriticalPredecessorRoleCardinalityHash {
    /// Port of `CCriticalPredecessorRoleCardinalityHash(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        CriticalPredecessorRoleCardinalityHash {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initCriticalPredecessorRoleCardinalityHash`.
    pub fn init_critical_predecessor_role_cardinality_hash(&mut self) -> &mut Self {
        self.critical_predecessor_role_data_hash.clear();
        self
    }

    /// Port of `copyCriticalPredecessorRoleCardinalityHash`.
    pub fn copy_critical_predecessor_role_cardinality_hash(
        &mut self,
        copy_role_succ_hash: &Self,
    ) -> &mut Self {
        self.critical_predecessor_role_data_hash = copy_role_succ_hash
            .critical_predecessor_role_data_hash
            .clone();
        self
    }

    /// Port of `getCriticalPredecessorRoleCardinalityData`.
    pub fn get_critical_predecessor_role_cardinality_data(
        &self,
        role: RoleId,
    ) -> CriticalPredecessorRoleCardinalityDataId {
        self.critical_predecessor_role_data_hash
            .get(&role)
            .copied()
            .unwrap_or(CriticalPredecessorRoleCardinalityDataId::NONE)
    }
}

// ===========================================================================
// CSaturationDisjunctCommonConceptCountHash / Extraction data
// ===========================================================================

/// Port of `CSaturationDisjunctCommonConceptCountHashData`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaturationDisjunctCommonConceptCountHashData {
    /// `mConceptCount`.
    pub concept_count: Cint64,
    /// `mConcept`.
    pub concept: ConceptId,
    /// `mNegation`.
    pub negation: bool,
}

impl Default for SaturationDisjunctCommonConceptCountHashData {
    fn default() -> Self {
        SaturationDisjunctCommonConceptCountHashData {
            concept_count: 0,
            concept: ConceptId::NONE,
            negation: false,
        }
    }
}

impl SaturationDisjunctCommonConceptCountHashData {
    /// Port of `CSaturationDisjunctCommonConceptCountHashData::CSaturationDisjunctCommonConceptCountHashData`.
    pub fn new() -> Self {
        Self::default()
    }
}

/// Port of `CSaturationDisjunctCommonConceptCountHash`.
#[derive(Clone)]
pub struct SaturationDisjunctCommonConceptCountHash {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mCommonConceptCountHash`.
    pub common_concept_count_hash: HashMap<Cint64, SaturationDisjunctCommonConceptCountHashData>,
    /// `mDisjunctCount`.
    pub disjunct_count: Cint64,
}

impl Default for SaturationDisjunctCommonConceptCountHash {
    fn default() -> Self {
        SaturationDisjunctCommonConceptCountHash {
            process_context: INVALID,
            common_concept_count_hash: HashMap::default(),
            disjunct_count: 0,
        }
    }
}

impl SaturationDisjunctCommonConceptCountHash {
    /// Port of `CSaturationDisjunctCommonConceptCountHash(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationDisjunctCommonConceptCountHash {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initCommonConceptCountHash`.
    pub fn init_common_concept_count_hash(&mut self) -> &mut Self {
        self.common_concept_count_hash.clear();
        self.disjunct_count = 0;
        self
    }

    /// Port of `setDisjunctCount`.
    pub fn set_disjunct_count(&mut self, disjunct_count: Cint64) -> &mut Self {
        self.disjunct_count = disjunct_count;
        self
    }

    /// Port of `getCommonConceptCountHash`.
    pub fn get_common_concept_count_hash(
        &self,
    ) -> &HashMap<Cint64, SaturationDisjunctCommonConceptCountHashData> {
        &self.common_concept_count_hash
    }

    /// Port of `getCommonConceptCountData(cint64 conceptTag)`.
    pub fn get_common_concept_count_data_by_tag(
        &mut self,
        concept_tag: Cint64,
    ) -> &mut SaturationDisjunctCommonConceptCountHashData {
        self.common_concept_count_hash
            .entry(concept_tag)
            .or_insert_with(SaturationDisjunctCommonConceptCountHashData::new)
    }

    /// Port of `getCommonConceptCountData(CConcept* concept)`.
    pub fn get_common_concept_count_data_for_concept(
        &mut self,
        concept: ConceptId,
        onto: &OntologyArenas,
    ) -> &mut SaturationDisjunctCommonConceptCountHashData {
        let concept_tag = onto.concept(concept).get_concept_tag();
        self.get_common_concept_count_data_by_tag(concept_tag)
    }

    /// Port of `getCommonConceptCountData(CConceptSaturationDescriptor*)`.
    pub fn get_common_concept_count_data_for_descriptor(
        &mut self,
        con_sat_des: &ConceptSaturationDescriptor,
        onto: &OntologyArenas,
    ) -> &mut SaturationDisjunctCommonConceptCountHashData {
        self.get_common_concept_count_data_by_tag(con_sat_des.get_concept_tag(onto))
    }

    /// Port of `removeCommonConceptData`.
    pub fn remove_common_concept_data(
        &mut self,
        con_sat_des: &ConceptSaturationDescriptor,
        onto: &OntologyArenas,
    ) -> &mut Self {
        self.common_concept_count_hash
            .remove(&con_sat_des.get_concept_tag(onto));
        self
    }

    /// Port of `incCommonConceptCountReturnMaxReached`.
    pub fn inc_common_concept_count_return_max_reached(
        &mut self,
        con_sat_des: &ConceptSaturationDescriptor,
        onto: &OntologyArenas,
    ) -> bool {
        self.inc_common_concept_count_for_value_return_max_reached(
            con_sat_des.get_concept(),
            con_sat_des.get_negation(),
            con_sat_des.get_concept_tag(onto),
        )
    }

    /// Borrow-split counterpart of the descriptor overload.  Konclude keys
    /// this hash by concept tag and stores the concept/polarity as its value;
    /// callers that already decomposed an arena descriptor can pass exactly
    /// those three fields without retaining a second arena borrow.
    pub fn inc_common_concept_count_for_value_return_max_reached(
        &mut self,
        concept: ConceptId,
        negation: bool,
        concept_tag: Cint64,
    ) -> bool {
        let hash_data = self
            .common_concept_count_hash
            .entry(concept_tag)
            .or_insert_with(SaturationDisjunctCommonConceptCountHashData::new);
        if hash_data.concept.is_none() {
            hash_data.concept = concept;
            hash_data.negation = negation;
        }
        if hash_data.negation != negation {
            return false;
        }
        hash_data.concept_count += 1;
        hash_data.concept_count >= self.disjunct_count
    }
}

/// Port of `CSaturationDisjunctExtractionLinker`.
#[derive(Clone)]
pub struct SaturationDisjunctExtractionLinker {
    /// `CLinkerBase` data (`CIndividualSaturationProcessNode*`).
    pub disjunct_node: SatNodeId,
    /// `CLinkerBase` intrusive next link.
    pub next: SaturationDisjunctExtractionLinkerId,
    /// `mLastExaminedConSatDes`.
    pub last_examined_con_sat_des: ConceptSaturationDescriptorId,
    /// w6: the automaton set of the disjunct node's label when it was last
    /// examined (the set counterpart of `last_examined_con_sat_des`).
    pub last_examined_lane_set: u32,
}

impl Default for SaturationDisjunctExtractionLinker {
    fn default() -> Self {
        SaturationDisjunctExtractionLinker {
            disjunct_node: SatNodeId::NONE,
            next: SaturationDisjunctExtractionLinkerId::NONE,
            last_examined_con_sat_des: ConceptSaturationDescriptorId::NONE,
            last_examined_lane_set: 0,
        }
    }
}

impl SaturationDisjunctExtractionLinker {
    /// Port of `CSaturationDisjunctExtractionLinker::CSaturationDisjunctExtractionLinker`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initSaturationDisjunctExtractionLinker`.
    pub fn init_saturation_disjunct_extraction_linker(
        &mut self,
        disj_node: SatNodeId,
        last_examined_con_sat_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.last_examined_con_sat_des = last_examined_con_sat_des;
        self.disjunct_node = disj_node;
        self.next = SaturationDisjunctExtractionLinkerId::NONE;
        self
    }

    /// Port of `getLastExaminedConceptSaturationDescriptor`.
    pub fn get_last_examined_concept_saturation_descriptor(&self) -> ConceptSaturationDescriptorId {
        self.last_examined_con_sat_des
    }

    /// Port of `getDisjunctIndividualSaturationProcessNode`.
    pub fn get_disjunct_individual_saturation_process_node(&self) -> SatNodeId {
        self.disjunct_node
    }

    /// Port of `setLastExaminedConceptSaturationDescriptor`.
    pub fn set_last_examined_concept_saturation_descriptor(
        &mut self,
        con_sat_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.last_examined_con_sat_des = con_sat_des;
        self
    }

    /// Port of `getNext`.
    pub fn get_next(&self) -> SaturationDisjunctExtractionLinkerId {
        self.next
    }

    /// Port of `setNext`.
    pub fn set_next(&mut self, next: SaturationDisjunctExtractionLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

/// Port of `CSaturationDisjunctCommonConceptExtractionData`.
#[derive(Clone)]
pub struct SaturationDisjunctCommonConceptExtractionData {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mCommonConceptCountHash`.
    pub common_concept_count_hash: SaturationDisjunctCommonConceptCountHash,
    /// `mDisjunctExtractionLinker`.
    pub disjunct_extraction_linker: SaturationDisjunctExtractionLinkerId,
    /// `mExtConIndiProcessLinker`.
    pub ext_con_indi_process_linker: IndividualSaturationProcessNodeLinkerId,
}

impl Default for SaturationDisjunctCommonConceptExtractionData {
    fn default() -> Self {
        SaturationDisjunctCommonConceptExtractionData {
            process_context: INVALID,
            common_concept_count_hash: SaturationDisjunctCommonConceptCountHash::new(INVALID),
            disjunct_extraction_linker: SaturationDisjunctExtractionLinkerId::NONE,
            ext_con_indi_process_linker: IndividualSaturationProcessNodeLinkerId::NONE,
        }
    }
}

impl SaturationDisjunctCommonConceptExtractionData {
    /// Port of `CSaturationDisjunctCommonConceptExtractionData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationDisjunctCommonConceptExtractionData {
            process_context,
            common_concept_count_hash: SaturationDisjunctCommonConceptCountHash::new(
                process_context,
            ),
            ..Default::default()
        }
    }

    /// Port of `initExtractionData`.
    pub fn init_extraction_data(&mut self, disjunction_indi_process_node: SatNodeId) -> &mut Self {
        self.common_concept_count_hash
            .init_common_concept_count_hash();
        let _ = disjunction_indi_process_node;
        self.ext_con_indi_process_linker = IndividualSaturationProcessNodeLinkerId::NONE;
        self.disjunct_extraction_linker = SaturationDisjunctExtractionLinkerId::NONE;
        self
    }

    /// Port of `getSaturationDisjunctCommonConceptCountHash`.
    pub fn get_saturation_disjunct_common_concept_count_hash(
        &self,
    ) -> &SaturationDisjunctCommonConceptCountHash {
        &self.common_concept_count_hash
    }

    /// Mutable counterpart for the in-place C++ hash reference.
    pub fn get_saturation_disjunct_common_concept_count_hash_mut(
        &mut self,
    ) -> &mut SaturationDisjunctCommonConceptCountHash {
        &mut self.common_concept_count_hash
    }

    /// Port of `getDisjunctIndividualNodeExtractionLinker`.
    pub fn get_disjunct_individual_node_extraction_linker(
        &self,
    ) -> SaturationDisjunctExtractionLinkerId {
        self.disjunct_extraction_linker
    }

    /// Port of `addDisjunctIndividualNodeExtractionLinker`.
    pub fn set_disjunct_individual_node_extraction_linker(
        &mut self,
        dis_node_ext_linker: SaturationDisjunctExtractionLinkerId,
    ) -> &mut Self {
        self.disjunct_extraction_linker = dis_node_ext_linker;
        self
    }

    /// Port of `getExtractionContinueProcessLinker`.
    pub fn get_extraction_continue_process_linker(
        &self,
    ) -> IndividualSaturationProcessNodeLinkerId {
        self.ext_con_indi_process_linker
    }

    /// Port-facing setter for `mExtConIndiProcessLinker`.
    pub fn set_extraction_continue_process_linker(
        &mut self,
        linker: IndividualSaturationProcessNodeLinkerId,
    ) -> &mut Self {
        self.ext_con_indi_process_linker = linker;
        self
    }

    /// Port of `isExtractionContinueProcessingQueued`.
    pub fn is_extraction_continue_processing_queued(
        &self,
        linkers: &Arena<IndividualSaturationProcessNodeLinker>,
    ) -> bool {
        self.ext_con_indi_process_linker.is_some()
            && linkers
                .get(self.ext_con_indi_process_linker)
                .is_processing_queued()
    }
}

// ===========================================================================
// CSaturationATMOSTSuccessorMergingHash / Data
// ===========================================================================

/// Port of `CSaturationATMOSTSuccessorMergingHashData`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SaturationAtmostSuccessorMergingHashData {
    /// `mInitialized`.
    pub initialized: bool,
    /// `mQueued`.
    pub queued: bool,
    /// `mSuccessorLinkMergingLinker`.
    pub successor_link_merging_linker: IndividualSaturationSuccessorLinkDataLinkerId,
    /// `mLastSuccessorNode`.
    pub last_successor_node: SatNodeId,
    /// `mLastSuccessorCreationRoleLinker` (`CXNegLinker<CRole*>*`).
    pub last_successor_creation_role_linker: Vec<NegLink<RoleId>>,
    /// `mFoundCardinality`.
    pub found_cardinality: Cint64,
    /// `mMergeableCardinality`.
    pub mergeable_cardinality: Cint64,
    /// `mMinCardinality`.
    pub min_cardinality: Cint64,
}

impl Default for SaturationAtmostSuccessorMergingHashData {
    fn default() -> Self {
        SaturationAtmostSuccessorMergingHashData {
            initialized: false,
            queued: false,
            successor_link_merging_linker: IndividualSaturationSuccessorLinkDataLinkerId::NONE,
            last_successor_node: SatNodeId::NONE,
            last_successor_creation_role_linker: Vec::new(),
            found_cardinality: 0,
            mergeable_cardinality: 0,
            min_cardinality: 0,
        }
    }
}

impl SaturationAtmostSuccessorMergingHashData {
    /// Port of `CSaturationATMOSTSuccessorMergingHashData::CSaturationATMOSTSuccessorMergingHashData`.
    pub fn new() -> Self {
        Self::default()
    }
}

/// Port of `CSaturationATMOSTSuccessorMergingHash`.
#[derive(Clone)]
pub struct SaturationAtmostSuccessorMergingHash {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `CPROCESSHASH<CConceptSaturationDescriptor*, CSaturationATMOSTSuccessorMergingHashData>`.
    pub atmost_concept_merging_data_hash:
        HashMap<ConceptSaturationDescriptorId, SaturationAtmostSuccessorMergingHashData>,
}

impl Default for SaturationAtmostSuccessorMergingHash {
    fn default() -> Self {
        SaturationAtmostSuccessorMergingHash {
            process_context: INVALID,
            atmost_concept_merging_data_hash: HashMap::default(),
        }
    }
}

impl SaturationAtmostSuccessorMergingHash {
    /// Port of `CSaturationATMOSTSuccessorMergingHash(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationAtmostSuccessorMergingHash {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initATMOSTConceptDescriptorMergingHash`.
    pub fn init_atmost_concept_descriptor_merging_hash(
        &mut self,
        prev_hash: Option<&Self>,
    ) -> &mut Self {
        self.atmost_concept_merging_data_hash.clear();
        if let Some(prev_hash) = prev_hash {
            self.atmost_concept_merging_data_hash
                .clone_from(&prev_hash.atmost_concept_merging_data_hash);
        }
        self
    }

    /// Port of `getATMOSTConceptMergingData`.
    pub fn get_atmost_concept_merging_data(
        &mut self,
        con_sat_des: ConceptSaturationDescriptorId,
    ) -> &mut SaturationAtmostSuccessorMergingHashData {
        self.atmost_concept_merging_data_hash
            .entry(con_sat_des)
            .or_insert_with(SaturationAtmostSuccessorMergingHashData::new)
    }
}

/// Port of `CSaturationATMOSTSuccessorMergingData`.
#[derive(Clone)]
pub struct SaturationAtmostSuccessorMergingData {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mNewSuccessorHash`.
    pub new_successor_hash: LinkedRoleSaturationSuccessorHashId,
    /// `mMergingIndiProcessLinker`.
    pub merging_indi_process_linker: IndividualSaturationProcessNodeLinker,
    /// `mMergingConceptLinker`.
    pub merging_concept_linker: ConceptSaturationProcessLinkerId,
    /// `mConceptMergingDataHash`.
    pub concept_merging_data_hash: SaturationAtmostSuccessorMergingHashId,
    /// `mRemainMergeableCardHash`.
    pub remain_mergeable_card_hash: HashMap<SaturationSuccessorDataId, Cint64>,
    /// `mMergeDistintHash`.
    pub merge_distinct_hash: HashMap<SaturationSuccessorDataId, SaturationSuccessorDataId>,
    /// `mMergeDistintSet`.
    pub merge_distinct_set: HashSet<(SaturationSuccessorDataId, SaturationSuccessorDataId)>,
    /// Whether `mRemainMergeableCardHash` has been lazily materialized.
    pub has_remain_mergeable_card_hash: bool,
    /// Whether `mMergeDistintHash` has been lazily materialized.
    pub has_merge_distinct_hash: bool,
    /// Whether `mMergeDistintSet` has been lazily materialized.
    pub has_merge_distinct_set: bool,
}

impl Default for SaturationAtmostSuccessorMergingData {
    fn default() -> Self {
        SaturationAtmostSuccessorMergingData {
            process_context: INVALID,
            new_successor_hash: LinkedRoleSaturationSuccessorHashId::NONE,
            merging_indi_process_linker: IndividualSaturationProcessNodeLinker::new(),
            merging_concept_linker: ConceptSaturationProcessLinkerId::NONE,
            concept_merging_data_hash: SaturationAtmostSuccessorMergingHashId::NONE,
            remain_mergeable_card_hash: HashMap::default(),
            merge_distinct_hash: HashMap::default(),
            merge_distinct_set: HashSet::default(),
            has_remain_mergeable_card_hash: false,
            has_merge_distinct_hash: false,
            has_merge_distinct_set: false,
        }
    }
}

impl SaturationAtmostSuccessorMergingData {
    /// Port of `CSaturationATMOSTSuccessorMergingData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationAtmostSuccessorMergingData {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initSuccessorMergingData`.
    pub fn init_successor_merging_data(&mut self, indi_process_node: SatNodeId) -> &mut Self {
        self.new_successor_hash = LinkedRoleSaturationSuccessorHashId::NONE;
        self.merging_indi_process_linker
            .init_process_node_linker(indi_process_node, false);
        self.concept_merging_data_hash = SaturationAtmostSuccessorMergingHashId::NONE;
        self.merging_concept_linker = ConceptSaturationProcessLinkerId::NONE;
        self.remain_mergeable_card_hash.clear();
        self.merge_distinct_hash.clear();
        self.merge_distinct_set.clear();
        self.has_remain_mergeable_card_hash = false;
        self.has_merge_distinct_hash = false;
        self.has_merge_distinct_set = false;
        self
    }

    /// Port of `getMergingIndividualProcessLinker`.
    pub fn get_merging_individual_process_linker(&self) -> &IndividualSaturationProcessNodeLinker {
        &self.merging_indi_process_linker
    }

    /// Mutable counterpart for `getMergingIndividualProcessLinker`.
    pub fn get_merging_individual_process_linker_mut(
        &mut self,
    ) -> &mut IndividualSaturationProcessNodeLinker {
        &mut self.merging_indi_process_linker
    }

    /// Port of `isMergingProcessingQueued`.
    pub fn is_merging_processing_queued(&self) -> bool {
        self.merging_indi_process_linker.is_processing_queued()
    }

    /// Port of `getMergingConceptLinker`.
    pub fn get_merging_concept_linker(&self) -> ConceptSaturationProcessLinkerId {
        self.merging_concept_linker
    }

    /// Port of `setMergingConceptLinker`.
    pub fn set_merging_concept_linker(
        &mut self,
        concept_linker: ConceptSaturationProcessLinkerId,
    ) -> &mut Self {
        self.merging_concept_linker = concept_linker;
        self
    }

    /// Port-facing read for `getATMOSTConceptMergingDataHash(false)`.
    pub fn get_atmost_concept_merging_data_hash(&self) -> SaturationAtmostSuccessorMergingHashId {
        self.concept_merging_data_hash
    }

    /// Port-facing read for `getMergedLinkedRoleSaturationSuccessorHash(false)`.
    pub fn get_merged_linked_role_saturation_successor_hash(
        &self,
    ) -> LinkedRoleSaturationSuccessorHashId {
        self.new_successor_hash
    }

    /// Port-facing read for `getRemainingMergeableCardinalityHash(false)`.
    pub fn get_remaining_mergeable_cardinality_hash(
        &self,
    ) -> Option<&HashMap<SaturationSuccessorDataId, Cint64>> {
        self.has_remain_mergeable_card_hash
            .then_some(&self.remain_mergeable_card_hash)
    }

    /// Mutable counterpart for `getRemainingMergeableCardinalityHash`.
    pub fn get_remaining_mergeable_cardinality_hash_mut(
        &mut self,
    ) -> Option<&mut HashMap<SaturationSuccessorDataId, Cint64>> {
        self.has_remain_mergeable_card_hash
            .then_some(&mut self.remain_mergeable_card_hash)
    }

    /// Port-facing read for `getMergingDistintHash(false)`.
    pub fn get_merging_distinct_hash(
        &self,
    ) -> Option<&HashMap<SaturationSuccessorDataId, SaturationSuccessorDataId>> {
        self.has_merge_distinct_hash
            .then_some(&self.merge_distinct_hash)
    }

    /// Mutable counterpart for `getMergingDistintHash`.
    pub fn get_merging_distinct_hash_mut(
        &mut self,
    ) -> Option<&mut HashMap<SaturationSuccessorDataId, SaturationSuccessorDataId>> {
        self.has_merge_distinct_hash
            .then_some(&mut self.merge_distinct_hash)
    }

    /// Port-facing read for `getMergingDistintSet(false)`.
    pub fn get_merging_distinct_set(
        &self,
    ) -> Option<&HashSet<(SaturationSuccessorDataId, SaturationSuccessorDataId)>> {
        self.has_merge_distinct_set
            .then_some(&self.merge_distinct_set)
    }

    /// Mutable counterpart for `getMergingDistintSet`.
    pub fn get_merging_distinct_set_mut(
        &mut self,
    ) -> Option<&mut HashSet<(SaturationSuccessorDataId, SaturationSuccessorDataId)>> {
        self.has_merge_distinct_set
            .then_some(&mut self.merge_distinct_set)
    }
}

// ===========================================================================
// CIndividualSaturationProcessNodeExtensionData
// ===========================================================================

/// Port of `CIndividualSaturationProcessNodeExtensionData`.
///
/// The per-node lazily-allocated extension-data block: the linked-role-successor
/// hash (ported), the linked data-value assertion data (ported), plus a family
/// of opaque saturation sub-structs (disjunct
/// common-concept extraction, critical-concept-type queues, successor / nominal
/// handling / datatype / ATMOST-merging data, the neighbour-role-assertion hash,
/// the successor-role-assertion linker).
///
/// KONCLUDE-PORT-NOTE[api]: `mLinkedRoleSuccHash`,
/// `mLinkedDataValueAssertionData`, and `mRoleAssertionLinker` resolve to real
/// ported types; the remaining `mXxx*` members stay opaque `Cint64`
/// (`INVALID` == `nullptr`). Their lazy create-getters are `W4.5-DEFER`.
#[derive(Clone)]
pub struct IndividualSaturationProcessNodeExtensionData {
    /// `mProcessContext` (opaque per-test owner handle).
    pub process_context: Cint64,
    /// `mMemAllocMan` (opaque pool handle).
    pub mem_alloc_man: Cint64,
    /// `mIndiNode`.
    pub indi_node: SatNodeId,
    /// `mDisComConExtData` (`CSaturationDisjunctCommonConceptExtractionData*`).
    pub dis_com_con_ext_data: SaturationDisjunctCommonConceptExtractionDataId,
    /// `mLinkedRoleSuccHash` (`CLinkedRoleSaturationSuccessorHash*`, ported).
    pub linked_role_succ_hash: LinkedRoleSaturationSuccessorHashId,
    /// `mCriticalConceptTypeQueues` (`CCriticalSaturationConceptTypeQueues*`).
    pub critical_concept_type_queues: CriticalSaturationConceptTypeQueuesId,
    /// `mSuccessorExtensionData` (`CSaturationIndividualNodeSuccessorExtensionData*`).
    pub successor_extension_data: SaturationIndividualNodeSuccessorExtensionDataId,
    /// `mNominalHandlingData` (`CSaturationIndividualNodeNominalHandlingData*`).
    pub nominal_handling_data: SaturationIndividualNodeNominalHandlingDataId,
    /// `mATMOSTSuccessorMergingData` (`CSaturationATMOSTSuccessorMergingData*`).
    pub atmost_successor_merging_data: SaturationAtmostSuccessorMergingDataId,
    /// `mCriticalPredRoleCardHash` (`CCriticalPredecessorRoleCardinalityHash*`).
    pub critical_pred_role_card_hash: CriticalPredecessorRoleCardinalityHashId,
    /// `mRoleAssertionLinker` (`CSaturationSuccessorRoleAssertionLinker*`).
    pub role_assertion_linker: SaturationSuccessorRoleAssertionLinkerId,
    /// `mAppliedDatatypeData` (`CSaturationIndividualNodeDatatypeData*`).
    pub applied_datatype_data: SaturationIndividualNodeDatatypeDataId,
    /// `mLinkedNeighbourRoleAssertionHash` (`CLinkedNeighbourRoleAssertionSaturationHash*`, opaque).
    pub linked_neighbour_role_assertion_hash: Cint64,
    /// `mLinkedDataValueAssertionData` (`CLinkedDataValueAssertionSaturationData*`).
    pub linked_data_value_assertion_data: LinkedDataValueAssertionSaturationDataId,
}

impl Default for IndividualSaturationProcessNodeExtensionData {
    fn default() -> Self {
        IndividualSaturationProcessNodeExtensionData {
            process_context: INVALID,
            mem_alloc_man: INVALID,
            indi_node: SatNodeId::NONE,
            dis_com_con_ext_data: SaturationDisjunctCommonConceptExtractionDataId::NONE,
            linked_role_succ_hash: LinkedRoleSaturationSuccessorHashId::NONE,
            critical_concept_type_queues: CriticalSaturationConceptTypeQueuesId::NONE,
            successor_extension_data: SaturationIndividualNodeSuccessorExtensionDataId::NONE,
            nominal_handling_data: SaturationIndividualNodeNominalHandlingDataId::NONE,
            atmost_successor_merging_data: SaturationAtmostSuccessorMergingDataId::NONE,
            critical_pred_role_card_hash: CriticalPredecessorRoleCardinalityHashId::NONE,
            role_assertion_linker: SaturationSuccessorRoleAssertionLinkerId::NONE,
            applied_datatype_data: SaturationIndividualNodeDatatypeDataId::NONE,
            linked_neighbour_role_assertion_hash: INVALID,
            linked_data_value_assertion_data: LinkedDataValueAssertionSaturationDataId::NONE,
        }
    }
}

impl IndividualSaturationProcessNodeExtensionData {
    /// Port of the `CIndividualSaturationProcessNodeExtensionData(CProcessContext*)` ctor.
    pub fn new(process_context: Cint64) -> Self {
        IndividualSaturationProcessNodeExtensionData {
            process_context,
            ..Default::default()
        }
    }
    /// Port of `initIndividualExtensionData` (`mIndiNode = indiNode; …` reset).
    pub fn init_individual_extension_data(&mut self, indi_node: SatNodeId) -> &mut Self {
        self.indi_node = indi_node;
        self.dis_com_con_ext_data = SaturationDisjunctCommonConceptExtractionDataId::NONE;
        self.linked_role_succ_hash = LinkedRoleSaturationSuccessorHashId::NONE;
        self.critical_concept_type_queues = CriticalSaturationConceptTypeQueuesId::NONE;
        self.successor_extension_data = SaturationIndividualNodeSuccessorExtensionDataId::NONE;
        self.nominal_handling_data = SaturationIndividualNodeNominalHandlingDataId::NONE;
        self.atmost_successor_merging_data = SaturationAtmostSuccessorMergingDataId::NONE;
        self.critical_pred_role_card_hash = CriticalPredecessorRoleCardinalityHashId::NONE;
        self.role_assertion_linker = SaturationSuccessorRoleAssertionLinkerId::NONE;
        self.applied_datatype_data = SaturationIndividualNodeDatatypeDataId::NONE;
        self.linked_neighbour_role_assertion_hash = INVALID;
        self.linked_data_value_assertion_data = LinkedDataValueAssertionSaturationDataId::NONE;
        self
    }
    /// `create == false` read of the linked-role-successor hash (`return mLinkedRoleSuccHash`).
    /// The `create == true` lazy-alloc path is the context-threaded
    /// `ProcessContext::sat_node_ext_linked_role_successor_hash` getter.
    pub fn get_linked_role_successor_hash(&self) -> LinkedRoleSaturationSuccessorHashId {
        self.linked_role_succ_hash
    }
    /// `create == false` read of the linked data-value assertion data
    /// (`return mLinkedDataValueAssertionData`). The `create == true` lazy-alloc
    /// path is `ProcessContext::sat_node_ext_linked_data_value_assertion_data`.
    pub fn get_linked_data_value_assertion_data(&self) -> LinkedDataValueAssertionSaturationDataId {
        self.linked_data_value_assertion_data
    }
    /// `create == false` read of the successor-extension data
    /// (`return mSuccessorExtensionData`). The `create == true` lazy-alloc path
    /// is `ProcessContext::sat_node_ext_successor_extension_data`.
    pub fn get_successor_extension_data(&self) -> SaturationIndividualNodeSuccessorExtensionDataId {
        self.successor_extension_data
    }
    /// `create == false` read of the disjunct common-concept extraction data
    /// (`return mDisComConExtData`). The `create == true` lazy-alloc path is
    /// `ProcessContext::sat_node_ext_disjunct_common_concept_extraction_data`.
    pub fn get_disjunct_common_concept_extraction_data(
        &self,
    ) -> SaturationDisjunctCommonConceptExtractionDataId {
        self.dis_com_con_ext_data
    }
    /// Port of `getRoleAssertionLinker` (`return mRoleAssertionLinker`).
    pub fn get_role_assertion_linker(&self) -> SaturationSuccessorRoleAssertionLinkerId {
        self.role_assertion_linker
    }

    /// `create == false` read of the critical predecessor role-cardinality hash
    /// (`return mCriticalPredRoleCardHash`). The `create == true` lazy-alloc path
    /// is `ProcessContext::sat_node_ext_critical_predecessor_role_cardinality_hash`.
    pub fn get_critical_predecessor_role_cardinality_hash(
        &self,
    ) -> CriticalPredecessorRoleCardinalityHashId {
        self.critical_pred_role_card_hash
    }

    /// `create == false` read of the ATMOST successor-merging data
    /// (`return mATMOSTSuccessorMergingData`). The `create == true` lazy-alloc
    /// path is `ProcessContext::sat_node_ext_atmost_successor_merging_data`.
    pub fn get_atmost_successor_merging_data(&self) -> SaturationAtmostSuccessorMergingDataId {
        self.atmost_successor_merging_data
    }

    // W4.5-DEFER[api]: the lazy create-getters for the opaque sub-structs
    // (`getCriticalConceptTypeQueues`, `getNominalHandlingData`,
    // `getLinkedNeighbourRoleAssertionHash`) land with those sub-structs.
}

// ===========================================================================
// CSaturationIndividualNodeSuccessorExtensionData
// ===========================================================================

/// Value of C++ `CConceptNegationPair`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConceptNegationPair {
    pub concept: ConceptId,
    pub negation: bool,
}

impl ConceptNegationPair {
    pub fn new(concept: ConceptId, negation: bool) -> Self {
        Self { concept, negation }
    }
}

/// Port-facing temporary map for
/// `CPROCESSINGHASH<cint64,CConceptNegationPair>`.
#[derive(Clone)]
pub struct SaturationConceptExtensionMap {
    pub concept_extension_map: HashMap<Cint64, ConceptNegationPair>,
    /// The map is keyed by concept tag, so it holds one polarity per concept.
    /// Set when an insertion met the opposite polarity of a concept already in
    /// the map: the extended node would carry `C` and `¬C`, which the map
    /// cannot express (the first entry is kept).
    pub polarity_conflict: bool,
}

impl Default for SaturationConceptExtensionMap {
    fn default() -> Self {
        Self {
            concept_extension_map: HashMap::default(),
            polarity_conflict: false,
        }
    }
}

impl SaturationConceptExtensionMap {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn insert(&mut self, concept_tag: Cint64, pair: ConceptNegationPair) -> &mut Self {
        match self.concept_extension_map.get(&concept_tag) {
            Some(existing) if existing.negation != pair.negation => self.polarity_conflict = true,
            Some(_) => {}
            None => {
                self.concept_extension_map.insert(concept_tag, pair);
            }
        }
        self
    }
    pub fn iter(&self) -> impl Iterator<Item = (&Cint64, &ConceptNegationPair)> {
        self.concept_extension_map.iter()
    }
    pub fn is_empty(&self) -> bool {
        self.concept_extension_map.is_empty()
    }
}

/// Port of `CSaturationSuccessorConceptExtensionMapData`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaturationSuccessorConceptExtensionMapData {
    /// `mConcept`.
    pub concept: ConceptId,
    /// `mPositive`.
    pub positive: bool,
    /// `mNegative`.
    pub negative: bool,
}

impl Default for SaturationSuccessorConceptExtensionMapData {
    fn default() -> Self {
        Self {
            concept: ConceptId::NONE,
            positive: false,
            negative: false,
        }
    }
}

impl SaturationSuccessorConceptExtensionMapData {
    /// Port of `CSaturationSuccessorConceptExtensionMapData::CSaturationSuccessorConceptExtensionMapData`.
    pub fn new() -> Self {
        Self::default()
    }
}

/// Port of `CSaturationSuccessorConceptExtensionMap`.
#[derive(Clone)]
pub struct SaturationSuccessorConceptExtensionMap {
    /// `mConceptExtensionMap`.
    pub concept_extension_map: Arc<SaturationSuccessorConceptMap>,
    /// w6 (lane mode 3): the role-chain automaton concepts of the extension,
    /// a reference into `ProcessContext::sat_lane.sets`.
    pub lane_set: u32,
}

pub type SaturationSuccessorConceptMap =
    HashMap<Cint64, SaturationSuccessorConceptExtensionMapData>;

impl Default for SaturationSuccessorConceptExtensionMap {
    fn default() -> Self {
        Self {
            concept_extension_map: Arc::new(HashMap::default()),
            lane_set: 0,
        }
    }
}

impl SaturationSuccessorConceptExtensionMap {
    /// Port of `CSaturationSuccessorConceptExtensionMap::CSaturationSuccessorConceptExtensionMap`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initSuccessorConceptExtensionMap`.
    pub fn init_successor_concept_extension_map(&mut self) -> &mut Self {
        Arc::make_mut(&mut self.concept_extension_map).clear();
        self.lane_set = 0;
        self
    }
    /// Port-facing accessor for `getSuccessorConceptExtensionMap`.
    pub fn get_successor_concept_extension_map(
        &self,
    ) -> &HashMap<Cint64, SaturationSuccessorConceptExtensionMapData> {
        self.concept_extension_map.as_ref()
    }
    /// Mutable port-facing accessor for `getSuccessorConceptExtensionMap`.
    pub fn get_successor_concept_extension_map_mut(
        &mut self,
    ) -> &mut HashMap<Cint64, SaturationSuccessorConceptExtensionMapData> {
        Arc::make_mut(&mut self.concept_extension_map)
    }
    /// Port of `addExtensionConcept`.
    pub fn add_extension_concept(
        &mut self,
        concept: ConceptId,
        negation: bool,
        concept_tag: Cint64,
    ) -> bool {
        let data = Arc::make_mut(&mut self.concept_extension_map)
            .entry(concept_tag)
            .or_default();
        data.concept = concept;
        let modified = if negation {
            !data.negative
        } else {
            !data.positive
        };
        if negation {
            data.negative = true;
        } else {
            data.positive = true;
        }
        modified
    }
    pub fn iter(
        &self,
    ) -> impl Iterator<Item = (&Cint64, &SaturationSuccessorConceptExtensionMapData)> {
        self.concept_extension_map.iter()
    }
    pub fn is_empty(&self) -> bool {
        self.concept_extension_map.is_empty() && self.lane_set == 0
    }
}

// ===========================================================================
// CSaturationSuccessorALLConceptExtensionData
// ===========================================================================

/// Port of `CSaturationSuccessorALLConceptExtensionData`.
///
/// C++ derives from `CLinkerBase<bool,Self>`: the boolean payload is the
/// extension-processing queued flag and the intrusive next pointer chains the
/// node-level ALL extension process queue.
#[derive(Clone)]
pub struct SaturationSuccessorAllConceptExtensionData {
    /// `CLinkerBase` data (`isExtensionProcessingQueued`).
    pub extension_processing_queued: bool,
    /// `CLinkerBase` next.
    pub next: SaturationSuccessorAllConceptExtensionDataId,
    /// `mRole`.
    pub role: RoleId,
    /// `mConceptsUpdatedFlag`.
    pub concepts_updated_flag: bool,
    /// `mSuccessorCardinalityUpdatedFlag`.
    pub successor_cardinality_updated_flag: bool,
    /// `mRequiredSuccCount`.
    pub required_successor_count: Cint64,
    /// `mLastConnectedSuccCount`.
    pub last_connected_successor_count: Cint64,
    /// `mIndiProcSatNode`.
    pub indi_proc_sat_node: SatNodeId,
    /// `mLastResolvedIndiProcSatNode`.
    pub last_resolved_indi_proc_sat_node: SatNodeId,
    /// `mConceptExtensionMap`.
    pub concept_extension_map: SaturationSuccessorConceptExtensionMapId,
}

impl Default for SaturationSuccessorAllConceptExtensionData {
    fn default() -> Self {
        Self {
            extension_processing_queued: false,
            next: SaturationSuccessorAllConceptExtensionDataId::NONE,
            role: RoleId::NONE,
            concepts_updated_flag: false,
            successor_cardinality_updated_flag: false,
            required_successor_count: 0,
            last_connected_successor_count: 0,
            indi_proc_sat_node: SatNodeId::NONE,
            last_resolved_indi_proc_sat_node: SatNodeId::NONE,
            concept_extension_map: SaturationSuccessorConceptExtensionMapId::NONE,
        }
    }
}

impl SaturationSuccessorAllConceptExtensionData {
    /// Port of `CSaturationSuccessorALLConceptExtensionData(CProcessContext*)`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initSuccessorConceptExtensionData`.
    pub fn init_successor_concept_extension_data(
        &mut self,
        role: RoleId,
        indi_proc_sat_node: SatNodeId,
        concept_extension_map: SaturationSuccessorConceptExtensionMapId,
    ) -> &mut Self {
        self.extension_processing_queued = false;
        self.next = SaturationSuccessorAllConceptExtensionDataId::NONE;
        self.role = role;
        self.indi_proc_sat_node = indi_proc_sat_node;
        self.last_resolved_indi_proc_sat_node = SatNodeId::NONE;
        self.required_successor_count = 0;
        self.last_connected_successor_count = 0;
        self.successor_cardinality_updated_flag = false;
        self.concepts_updated_flag = false;
        self.concept_extension_map = concept_extension_map;
        self
    }

    /// Port of `isExtensionProcessingQueued`.
    pub fn is_extension_processing_queued(&self) -> bool {
        self.extension_processing_queued
    }

    /// Port of `setExtensionProcessingQueued`.
    pub fn set_extension_processing_queued(&mut self, queued: bool) -> &mut Self {
        self.extension_processing_queued = queued;
        self
    }

    /// Port of `getSuccessorConceptExtensionMap`.
    pub fn get_successor_concept_extension_map(&self) -> SaturationSuccessorConceptExtensionMapId {
        self.concept_extension_map
    }

    /// Port of `getRole`.
    pub fn get_role(&self) -> RoleId {
        self.role
    }

    /// Port of `getIndividualNode`.
    pub fn get_individual_node(&self) -> SatNodeId {
        self.indi_proc_sat_node
    }

    /// Port of `getLastResolvedIndividualNode`.
    pub fn get_last_resolved_individual_node(&self) -> SatNodeId {
        self.last_resolved_indi_proc_sat_node
    }

    /// Port of `setLastResolvedIndividualNode`.
    pub fn set_last_resolved_individual_node(&mut self, indi_node: SatNodeId) -> &mut Self {
        self.last_resolved_indi_proc_sat_node = indi_node;
        self
    }

    /// Port of `getRequiredSuccessorCardinality`.
    pub fn get_required_successor_cardinality(&self) -> Cint64 {
        self.required_successor_count
    }

    /// Port of `setRequiredSuccessorCardinality`.
    pub fn set_required_successor_cardinality(&mut self, succ_card: Cint64) -> &mut Self {
        self.required_successor_count = succ_card;
        self
    }

    /// Port of `getLastConnectedSuccessorCardinality`.
    pub fn get_last_connected_successor_cardinality(&self) -> Cint64 {
        self.last_connected_successor_count
    }

    /// Port of `setLastConnectedSuccessorCardinality`.
    pub fn set_last_connected_successor_cardinality(&mut self, succ_card: Cint64) -> &mut Self {
        self.last_connected_successor_count = succ_card;
        self
    }

    /// Port of `addRequiredSuccessorCardinality`.
    pub fn add_required_successor_cardinality(&mut self, succ_card: Cint64) -> bool {
        if self.required_successor_count < succ_card {
            self.required_successor_count = succ_card;
            self.successor_cardinality_updated_flag = true;
        }
        self.successor_cardinality_updated_flag
    }

    /// Port of `hasSuccessorCardinalityUpdatedFlag`.
    ///
    /// Konclude's implementation returns `mConceptsUpdatedFlag`; this preserves
    /// that exact behaviour.
    pub fn has_successor_cardinality_updated_flag(&self) -> bool {
        self.concepts_updated_flag
    }

    /// Port of `hasConceptsUpdatedFlag`.
    ///
    /// Konclude's implementation returns `mSuccessorCardinalityUpdatedFlag`; this
    /// preserves that exact behaviour.
    pub fn has_concepts_updated_flag(&self) -> bool {
        self.successor_cardinality_updated_flag
    }

    /// Port of `clearUpdatedFlags`.
    pub fn clear_updated_flags(&mut self) -> &mut Self {
        self.concepts_updated_flag = false;
        self.successor_cardinality_updated_flag = false;
        self
    }

    /// Port of linker `clearNext`.
    pub fn clear_next(&mut self) -> &mut Self {
        self.next = SaturationSuccessorAllConceptExtensionDataId::NONE;
        self
    }
}

// ===========================================================================
// CSaturationLinkedSuccessorIndividualALLConceptsExtensionData
// ===========================================================================

/// Port of `CSaturationLinkedSuccessorIndividualALLConceptsExtensionData`.
#[derive(Clone)]
pub struct SaturationLinkedSuccessorIndividualAllConceptsExtensionData {
    /// `mIndiProcSatNode`.
    pub indi_proc_sat_node: SatNodeId,
    /// `mRoleConceptExtensionHash`.
    pub role_concept_extension_hash: SaturationRoleIdMap<SaturationSuccessorAllConceptExtensionDataId>,
    /// `mOnlyRole`.
    pub only_role: RoleId,
    /// `mOnlyAllConceptExtData`.
    pub only_all_concept_ext_data: SaturationSuccessorAllConceptExtensionDataId,
}

impl Default for SaturationLinkedSuccessorIndividualAllConceptsExtensionData {
    fn default() -> Self {
        Self {
            indi_proc_sat_node: SatNodeId::NONE,
            role_concept_extension_hash: SaturationRoleIdMap::default(),
            only_role: RoleId::NONE,
            only_all_concept_ext_data: SaturationSuccessorAllConceptExtensionDataId::NONE,
        }
    }
}

impl SaturationLinkedSuccessorIndividualAllConceptsExtensionData {
    /// Port of `CSaturationLinkedSuccessorIndividualALLConceptsExtensionData`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initLinkedSuccessorIndividualALLConceptsExtensionData`.
    pub fn init_linked_successor_individual_all_concepts_extension_data(
        &mut self,
        indi_proc_sat_node: SatNodeId,
    ) -> &mut Self {
        self.indi_proc_sat_node = indi_proc_sat_node;
        self.role_concept_extension_hash.clear();
        self.only_role = RoleId::NONE;
        self.only_all_concept_ext_data = SaturationSuccessorAllConceptExtensionDataId::NONE;
        self
    }
}

// ===========================================================================
// CSaturationLinkedSuccessorIndividualALLConceptsExtensionHash
// ===========================================================================

/// Port of `CSaturationLinkedSuccessorIndividualALLConceptsExtensionHash`.
#[derive(Clone)]
pub struct SaturationLinkedSuccessorIndividualAllConceptsExtensionHash {
    /// `mLinkedSuccIndiALLConceptExtHash`.
    pub linked_successor_individual_all_concepts_extension_hash:
        HashMap<SatNodeId, SaturationLinkedSuccessorIndividualAllConceptsExtensionDataId>,
}

impl Default for SaturationLinkedSuccessorIndividualAllConceptsExtensionHash {
    fn default() -> Self {
        Self {
            linked_successor_individual_all_concepts_extension_hash: HashMap::default(),
        }
    }
}

impl SaturationLinkedSuccessorIndividualAllConceptsExtensionHash {
    /// Port of `CSaturationLinkedSuccessorIndividualALLConceptsExtensionHash`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initLinkedSuccessorIndividualALLConceptsExtensionHash`.
    pub fn init_linked_successor_individual_all_concepts_extension_hash(&mut self) -> &mut Self {
        self.linked_successor_individual_all_concepts_extension_hash
            .clear();
        self
    }
}

/// Port of `CSaturationIndividualNodeExtensionResolveHashData`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaturationIndividualNodeExtensionResolveHashData {
    /// `mResolveData`.
    pub resolve_data: SaturationIndividualNodeExtensionResolveDataId,
}

impl Default for SaturationIndividualNodeExtensionResolveHashData {
    fn default() -> Self {
        Self {
            resolve_data: SaturationIndividualNodeExtensionResolveDataId::NONE,
        }
    }
}

impl SaturationIndividualNodeExtensionResolveHashData {
    pub fn new() -> Self {
        Self::default()
    }
}

/// Port of `CSaturationIndividualNodeExtensionResolveHash`.
#[derive(Clone)]
pub struct SaturationIndividualNodeExtensionResolveHash {
    /// Concept-key slice of
    /// `CPROCESSHASH<QPair<void*,bool>,CSaturationIndividualNodeExtensionResolveHashData>`.
    pub concept_resolve_hash:
        HashMap<(ConceptId, bool), SaturationIndividualNodeExtensionResolveHashData>,
    /// Individual-node-key slice.
    pub individual_resolve_hash:
        HashMap<SatNodeId, SaturationIndividualNodeExtensionResolveHashData>,
    /// Role-key slice.
    pub role_resolve_hash: SaturationRoleIdMap<SaturationIndividualNodeExtensionResolveHashData>,
    /// Neighbour-key slice (`nullptr,true`).
    pub neighbour_resolve_data: SaturationIndividualNodeExtensionResolveHashData,
    /// w6 (lane mode 3): automaton-set-key slice.
    pub lane_resolve_hash:
        Option<Box<HashMap<u32, SaturationIndividualNodeExtensionResolveDataId>>>,
}

impl Default for SaturationIndividualNodeExtensionResolveHash {
    fn default() -> Self {
        Self {
            concept_resolve_hash: HashMap::default(),
            individual_resolve_hash: HashMap::default(),
            role_resolve_hash: SaturationRoleIdMap::default(),
            neighbour_resolve_data: SaturationIndividualNodeExtensionResolveHashData::new(),
            lane_resolve_hash: None,
        }
    }
}

impl SaturationIndividualNodeExtensionResolveHash {
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initIndividualNodeExtensionResolveHash`.
    pub fn init_individual_node_extension_resolve_hash(&mut self) -> &mut Self {
        self.concept_resolve_hash.clear();
        self.individual_resolve_hash.clear();
        self.role_resolve_hash.clear();
        self.neighbour_resolve_data = SaturationIndividualNodeExtensionResolveHashData::new();
        self.lane_resolve_hash = None;
        self
    }
    /// Port of `getIndividualNodeExtensionResolveHash`.
    pub fn get_individual_node_extension_resolve_hash(
        &self,
    ) -> &HashMap<(ConceptId, bool), SaturationIndividualNodeExtensionResolveHashData> {
        &self.concept_resolve_hash
    }
    /// Port of `getResolvedIndividualNodeExtensionData(CConcept*, bool)`.
    pub fn get_resolved_individual_node_extension_data(
        &mut self,
        concept: ConceptId,
        negation: bool,
    ) -> &mut SaturationIndividualNodeExtensionResolveHashData {
        self.concept_resolve_hash
            .entry((concept, negation))
            .or_insert_with(SaturationIndividualNodeExtensionResolveHashData::new)
    }
    /// Port of `getNonCreatingResolvedIndividualNodeExtensionData(CConcept*, bool)`.
    pub fn get_non_creating_resolved_individual_node_extension_data(
        &self,
        concept: ConceptId,
        negation: bool,
    ) -> SaturationIndividualNodeExtensionResolveHashData {
        self.concept_resolve_hash
            .get(&(concept, negation))
            .copied()
            .unwrap_or_default()
    }
    /// Port of `getResolvedIndividualNodeExtensionData(CIndividualSaturationProcessNode*)`.
    pub fn get_resolved_individual_node_extension_data_for_node(
        &mut self,
        extension_node: SatNodeId,
    ) -> &mut SaturationIndividualNodeExtensionResolveHashData {
        self.individual_resolve_hash
            .entry(extension_node)
            .or_insert_with(SaturationIndividualNodeExtensionResolveHashData::new)
    }
    /// Port of `getNonCreatingResolvedIndividualNodeExtensionData(CIndividualSaturationProcessNode*)`.
    pub fn get_non_creating_resolved_individual_node_extension_data_for_node(
        &self,
        extension_node: SatNodeId,
    ) -> SaturationIndividualNodeExtensionResolveHashData {
        self.individual_resolve_hash
            .get(&extension_node)
            .copied()
            .unwrap_or_default()
    }
}

/// Port of `CSaturationIndividualNodeExtensionResolveData`.
#[derive(Clone)]
pub struct SaturationIndividualNodeExtensionResolveData {
    /// `mExtensionResolveHash`.
    pub extension_resolve_hash: SaturationIndividualNodeExtensionResolveHashId,
    /// `mIndiNode`.
    pub indi_node: SatNodeId,
    /// `mIndiID`.
    pub indi_id: Cint64,
}

impl Default for SaturationIndividualNodeExtensionResolveData {
    fn default() -> Self {
        Self {
            extension_resolve_hash: SaturationIndividualNodeExtensionResolveHashId::NONE,
            indi_node: SatNodeId::NONE,
            indi_id: 0,
        }
    }
}

impl SaturationIndividualNodeExtensionResolveData {
    /// Port of `CSaturationIndividualNodeExtensionResolveData(CProcessContext*)`.
    pub fn new() -> Self {
        Self::default()
    }
    /// Port of `initExtensionResolveData(CIndividualSaturationProcessNode*)`.
    pub fn init_extension_resolve_data_for_node(
        &mut self,
        indi_process_node: SatNodeId,
        indi_id: Cint64,
    ) -> &mut Self {
        self.indi_node = indi_process_node;
        self.indi_id = indi_id;
        self.extension_resolve_hash = SaturationIndividualNodeExtensionResolveHashId::NONE;
        self
    }
    /// Port of `initExtensionResolveData(cint64)`.
    pub fn init_extension_resolve_data_for_id(&mut self, indi_id: Cint64) -> &mut Self {
        self.indi_node = SatNodeId::NONE;
        self.indi_id = indi_id;
        self.extension_resolve_hash = SaturationIndividualNodeExtensionResolveHashId::NONE;
        self
    }
    /// Port of `setProcessingIndividualNode`.
    pub fn set_processing_individual_node(&mut self, indi_process_node: SatNodeId) -> &mut Self {
        self.indi_node = indi_process_node;
        self
    }
    /// Port of `getProcessingIndividualNode`.
    pub fn get_processing_individual_node(&self) -> SatNodeId {
        self.indi_node
    }
    /// Port of `getProcessingIndividualNodeID`.
    pub fn get_processing_individual_node_id(&self) -> Cint64 {
        self.indi_id
    }
    /// Port of `hasProcessingIndividualNode`.
    pub fn has_processing_individual_node(&self) -> bool {
        self.indi_node.is_some()
    }
}

/// Port of `CSaturationIndividualNodeSuccessorExtensionData`.
///
/// The owning successor-extension satellite for one saturation node. Its direct
/// state and ownership boundary are ported here; the dependent resolve / ALL /
/// FUNCTIONAL extension records are not ported yet and therefore remain opaque
/// `Cint64` handles (`INVALID` == `nullptr`).
#[derive(Clone)]
pub struct SaturationIndividualNodeSuccessorExtensionData {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mExtensionProcessingQueued`.
    extension_processing_queued: bool,
    /// `mIndiProcessNode`.
    pub indi_process_node: SatNodeId,
    /// `mExtensionResolveData` (`CSaturationIndividualNodeExtensionResolveData*`).
    extension_resolve_data: SaturationIndividualNodeExtensionResolveDataId,
    /// `mAncSuccMergeResolveData` (`CSaturationIndividualNodeExtensionResolveData*`).
    anc_succ_merge_resolve_data: SaturationIndividualNodeExtensionResolveDataId,
    /// `mALLConceptsExtensionData` (`CSaturationIndividualNodeALLConceptsExtensionData*`).
    all_concepts_extension_data: SaturationIndividualNodeAllConceptsExtensionDataId,
    /// `mFUNCTIONALConceptsExtensionData`
    /// (`CSaturationIndividualNodeFUNCTIONALConceptsExtensionData*`).
    functional_concepts_extension_data: SaturationIndividualNodeFunctionalConceptsExtensionDataId,
}

impl Default for SaturationIndividualNodeSuccessorExtensionData {
    fn default() -> Self {
        SaturationIndividualNodeSuccessorExtensionData {
            process_context: INVALID,
            extension_processing_queued: false,
            indi_process_node: SatNodeId::NONE,
            extension_resolve_data: SaturationIndividualNodeExtensionResolveDataId::NONE,
            anc_succ_merge_resolve_data: SaturationIndividualNodeExtensionResolveDataId::NONE,
            all_concepts_extension_data: SaturationIndividualNodeAllConceptsExtensionDataId::NONE,
            functional_concepts_extension_data:
                SaturationIndividualNodeFunctionalConceptsExtensionDataId::NONE,
        }
    }
}

impl SaturationIndividualNodeSuccessorExtensionData {
    /// Port of `CSaturationIndividualNodeSuccessorExtensionData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationIndividualNodeSuccessorExtensionData {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initExtensionData`.
    pub fn init_extension_data(&mut self, indi_process_node: SatNodeId) -> &mut Self {
        self.extension_resolve_data = SaturationIndividualNodeExtensionResolveDataId::NONE;
        self.indi_process_node = indi_process_node;
        self.all_concepts_extension_data = SaturationIndividualNodeAllConceptsExtensionDataId::NONE;
        self.functional_concepts_extension_data =
            SaturationIndividualNodeFunctionalConceptsExtensionDataId::NONE;
        self.anc_succ_merge_resolve_data = SaturationIndividualNodeExtensionResolveDataId::NONE;
        self.extension_processing_queued = false;
        self
    }

    /// Port of `getExtensionResolveData`.
    pub fn get_extension_resolve_data(&self) -> SaturationIndividualNodeExtensionResolveDataId {
        self.extension_resolve_data
    }

    /// Port of `setExtensionResolveData`.
    pub fn set_extension_resolve_data(
        &mut self,
        resolve_data: SaturationIndividualNodeExtensionResolveDataId,
    ) -> &mut Self {
        self.extension_resolve_data = resolve_data;
        self
    }

    /// Port of `isExtensionProcessingQueued`.
    pub fn is_extension_processing_queued(&self) -> bool {
        self.extension_processing_queued
    }

    /// Port of `setExtensionProcessingQueued`.
    pub fn set_extension_processing_queued(&mut self, queued: bool) -> &mut Self {
        self.extension_processing_queued = queued;
        self
    }

    /// `create == false` read for `getAncestorSuccessorMergeResolveData`.
    pub fn get_ancestor_successor_merge_resolve_data(
        &self,
    ) -> SaturationIndividualNodeExtensionResolveDataId {
        self.anc_succ_merge_resolve_data
    }

    /// `create == false` read for `getBaseExtensionResolveData`.
    pub fn get_base_extension_resolve_data(
        &self,
    ) -> SaturationIndividualNodeExtensionResolveDataId {
        self.extension_resolve_data
    }

    /// `create == false` read for `getALLConceptsExtensionData`.
    pub fn get_all_concepts_extension_data(
        &self,
    ) -> SaturationIndividualNodeAllConceptsExtensionDataId {
        self.all_concepts_extension_data
    }

    /// Port-facing setter for the context-threaded `getALLConceptsExtensionData(true)`.
    pub fn set_all_concepts_extension_data(
        &mut self,
        data: SaturationIndividualNodeAllConceptsExtensionDataId,
    ) -> &mut Self {
        self.all_concepts_extension_data = data;
        self
    }

    /// `create == false` read for `getFUNCTIONALConceptsExtensionData`.
    pub fn get_functional_concepts_extension_data(
        &self,
    ) -> SaturationIndividualNodeFunctionalConceptsExtensionDataId {
        self.functional_concepts_extension_data
    }

    /// Port-facing setter for the context-threaded `getFUNCTIONALConceptsExtensionData(true)`.
    pub fn set_functional_concepts_extension_data(
        &mut self,
        data: SaturationIndividualNodeFunctionalConceptsExtensionDataId,
    ) -> &mut Self {
        self.functional_concepts_extension_data = data;
        self
    }
}

// ===========================================================================
// CSaturationIndividualNodeALLConceptsExtensionData
// ===========================================================================

/// Port of `CSaturationIndividualNodeALLConceptsExtensionData`.
///
/// This is the node-level ALL-concepts successor-extension worklist.
#[derive(Clone)]
pub struct SaturationIndividualNodeAllConceptsExtensionData {
    /// `mSuccessorExtensionInitialized`.
    pub successor_extension_initialized: bool,
    /// `mExtensionProcessingQueued`.
    pub extension_processing_queued: bool,
    /// `mIndiProcessNode`.
    pub indi_process_node: SatNodeId,
    /// `mRoleProcessLinker`.
    pub role_process_linker: RoleSaturationProcessLinkerId,
    /// `mLinkedSuccIdnALLConceptExtHash`.
    pub linked_successor_individual_all_concepts_extension_hash:
        SaturationLinkedSuccessorIndividualAllConceptsExtensionHash,
    /// `mExtensionProcessLinker`.
    pub extension_process_linker: SaturationSuccessorAllConceptExtensionDataId,
}

impl Default for SaturationIndividualNodeAllConceptsExtensionData {
    fn default() -> Self {
        Self {
            successor_extension_initialized: false,
            extension_processing_queued: false,
            indi_process_node: SatNodeId::NONE,
            role_process_linker: RoleSaturationProcessLinkerId::NONE,
            linked_successor_individual_all_concepts_extension_hash:
                SaturationLinkedSuccessorIndividualAllConceptsExtensionHash::new(),
            extension_process_linker: SaturationSuccessorAllConceptExtensionDataId::NONE,
        }
    }
}

impl SaturationIndividualNodeAllConceptsExtensionData {
    /// Port of `CSaturationIndividualNodeALLConceptsExtensionData(CProcessContext*)`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initALLConceptsExtensionData`.
    pub fn init_all_concepts_extension_data(&mut self, indi_process_node: SatNodeId) -> &mut Self {
        self.successor_extension_initialized = false;
        self.extension_processing_queued = false;
        self.indi_process_node = indi_process_node;
        self.role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.linked_successor_individual_all_concepts_extension_hash
            .init_linked_successor_individual_all_concepts_extension_hash();
        self.extension_process_linker = SaturationSuccessorAllConceptExtensionDataId::NONE;
        self
    }

    /// Port of `isSuccessorExtensionInitialized`.
    pub fn is_successor_extension_initialized(&self) -> bool {
        self.successor_extension_initialized
    }

    /// Port of `setSuccessorExtensionInitialized`.
    pub fn set_successor_extension_initialized(&mut self, initialized: bool) -> &mut Self {
        self.successor_extension_initialized = initialized;
        self
    }

    /// Port of `isExtensionProcessingQueued`.
    pub fn is_extension_processing_queued(&self) -> bool {
        self.extension_processing_queued
    }

    /// Port of `setExtensionProcessingQueued`.
    pub fn set_extension_processing_queued(&mut self, queued: bool) -> &mut Self {
        self.extension_processing_queued = queued;
        self
    }

    /// Port of `getRoleProcessLinker`.
    pub fn get_role_process_linker(&self) -> RoleSaturationProcessLinkerId {
        self.role_process_linker
    }

    /// Port of `getLinkedSuccessorIndividualALLConceptsExtensionHash`.
    pub fn get_linked_successor_individual_all_concepts_extension_hash(
        &self,
    ) -> &SaturationLinkedSuccessorIndividualAllConceptsExtensionHash {
        &self.linked_successor_individual_all_concepts_extension_hash
    }

    /// Mutable port-facing access to `mLinkedSuccIdnALLConceptExtHash`.
    pub fn linked_successor_individual_all_concepts_extension_hash_mut(
        &mut self,
    ) -> &mut SaturationLinkedSuccessorIndividualAllConceptsExtensionHash {
        &mut self.linked_successor_individual_all_concepts_extension_hash
    }

    /// Port of `hasExtensionProcessData`.
    pub fn has_extension_process_data(&self) -> bool {
        self.extension_process_linker.is_some()
    }

    /// Port of `getExtensionProcessDataLinker`.
    pub fn get_extension_process_data_linker(
        &self,
    ) -> SaturationSuccessorAllConceptExtensionDataId {
        self.extension_process_linker
    }

    /// Port of `addExtensionProcessData`.
    ///
    /// The caller passes the previous head after setting `process_data.next`, which
    /// mirrors `processData->append(mExtensionProcessLinker)`.
    pub fn add_extension_process_data(
        &mut self,
        process_data: SaturationSuccessorAllConceptExtensionDataId,
    ) -> &mut Self {
        self.extension_process_linker = process_data;
        self
    }
}

// ===========================================================================
// CSaturationSuccessorFUNCTIONALConceptExtensionData
// ===========================================================================

/// Port of `CSaturationSuccessorFUNCTIONALConceptExtensionData`.
///
/// C++ derives from `CLinkerBase<bool,Self>`: the boolean payload is the
/// extension-processing-queued flag and the intrusive next pointer chains
/// successor extension process data.
#[derive(Clone)]
pub struct SaturationSuccessorFunctionalConceptExtensionData {
    /// `CLinkerBase` data (`isExtensionProcessingQueued`).
    pub extension_processing_queued: bool,
    /// `CLinkerBase` next.
    pub next: SaturationSuccessorFunctionalConceptExtensionDataId,
    /// `mRole`.
    pub role: RoleId,
    /// `mLastResolvedIndiProcSatNode`.
    pub last_resolved_indi_proc_sat_node: SatNodeId,
    /// `mLastExaminedLinkedSucc`.
    pub last_examined_linked_succ: SaturationSuccessorDataId,
}

impl Default for SaturationSuccessorFunctionalConceptExtensionData {
    fn default() -> Self {
        Self {
            extension_processing_queued: false,
            next: SaturationSuccessorFunctionalConceptExtensionDataId::NONE,
            role: RoleId::NONE,
            last_resolved_indi_proc_sat_node: SatNodeId::NONE,
            last_examined_linked_succ: SaturationSuccessorDataId::NONE,
        }
    }
}

impl SaturationSuccessorFunctionalConceptExtensionData {
    /// Port of `CSaturationSuccessorFUNCTIONALConceptExtensionData(CProcessContext*)`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initSuccessorConceptExtensionData`.
    pub fn init_successor_concept_extension_data(&mut self, role: RoleId) -> &mut Self {
        self.extension_processing_queued = false;
        self.next = SaturationSuccessorFunctionalConceptExtensionDataId::NONE;
        self.role = role;
        self.last_resolved_indi_proc_sat_node = SatNodeId::NONE;
        self.last_examined_linked_succ = SaturationSuccessorDataId::NONE;
        self
    }

    /// Port of `isExtensionProcessingQueued`.
    pub fn is_extension_processing_queued(&self) -> bool {
        self.extension_processing_queued
    }

    /// Port of `setExtensionProcessingQueued`.
    pub fn set_extension_processing_queued(&mut self, queued: bool) -> &mut Self {
        self.extension_processing_queued = queued;
        self
    }

    /// Port of `getRole`.
    pub fn get_role(&self) -> RoleId {
        self.role
    }

    /// Port of `getLastResolvedIndividualNode`.
    pub fn get_last_resolved_individual_node(&self) -> SatNodeId {
        self.last_resolved_indi_proc_sat_node
    }

    /// Port of `setLastResolvedIndividualNode`.
    pub fn set_last_resolved_individual_node(&mut self, indi_node: SatNodeId) -> &mut Self {
        self.last_resolved_indi_proc_sat_node = indi_node;
        self
    }

    /// Port of `getLastExaminedLinkedSuccessorData`.
    pub fn get_last_examined_linked_successor_data(&self) -> SaturationSuccessorDataId {
        self.last_examined_linked_succ
    }

    /// Port of `setLastExaminedLinkedSuccessorData`.
    pub fn set_last_examined_linked_successor_data(
        &mut self,
        last_examined_linked_succ: SaturationSuccessorDataId,
    ) -> &mut Self {
        self.last_examined_linked_succ = last_examined_linked_succ;
        self
    }

    /// Port of linker `clearNext`.
    pub fn clear_next(&mut self) -> &mut Self {
        self.next = SaturationSuccessorFunctionalConceptExtensionDataId::NONE;
        self
    }
}

// ===========================================================================
// CSaturationLinkedSuccessorRoleFUNCTIONALConceptsExtensionHash
// ===========================================================================

/// Port of `CSaturationLinkedSuccessorRoleFUNCTIONALConceptsExtensionHash`.
#[derive(Clone)]
pub struct SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash {
    /// `mLinkedSuccRoleFUNCTIONALConceptExtHash`.
    pub linked_succ_role_functional_concept_ext_hash:
        SaturationRoleIdMap<SaturationSuccessorFunctionalConceptExtensionDataId>,
}

impl Default for SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash {
    fn default() -> Self {
        Self {
            linked_succ_role_functional_concept_ext_hash: SaturationRoleIdMap::default(),
        }
    }
}

impl SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash {
    /// Port of `CSaturationLinkedSuccessorRoleFUNCTIONALConceptsExtensionHash`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initLinkedSuccessorRoleFUNCTIONALConceptsExtensionHash`.
    pub fn init_linked_successor_role_functional_concepts_extension_hash(&mut self) -> &mut Self {
        self.linked_succ_role_functional_concept_ext_hash.clear();
        self
    }

    /// Port of `getLinkedSuccessorIndividualFUNCTIONALConceptsExtensionHash`.
    pub fn get_linked_successor_individual_functional_concepts_extension_hash(
        &self,
    ) -> &SaturationRoleIdMap<SaturationSuccessorFunctionalConceptExtensionDataId> {
        &self.linked_succ_role_functional_concept_ext_hash
    }

    /// Port of `getSuccessorFunctionalConceptsExtensionData(role,false)`.
    pub fn get_successor_functional_concepts_extension_data(
        &self,
        role: RoleId,
    ) -> SaturationSuccessorFunctionalConceptExtensionDataId {
        self.linked_succ_role_functional_concept_ext_hash
            .get(&role)
            .copied()
            .unwrap_or(SaturationSuccessorFunctionalConceptExtensionDataId::NONE)
    }
}

// ===========================================================================
// CSaturationIndividualNodeFUNCTIONALConceptsExtensionData
// ===========================================================================

/// Incremental cursor for `update_predecessor_role_functional_concepts_extensions_for_succ_data`.
///
/// Tracks the backward-propagation chain head and `LinkedRoleSaturationSuccessorData::active_successor_epoch`
/// already merged for one `(node, role)` pair, plus any already-linked predecessors whose
/// incoming cardinality rose or whose duplicate head link requested a recheck.
#[derive(Clone, Debug)]
pub struct PredecessorMergeCursor {
    pub processed_link_head: BackwardSaturationPropagationLinkId,
    pub processed_succ_epoch: u32,
    pub pending_recheck_preds: Vec<SatNodeId>,
}

impl Default for PredecessorMergeCursor {
    fn default() -> Self {
        Self {
            processed_link_head: BackwardSaturationPropagationLinkId::NONE,
            processed_succ_epoch: 0,
            pending_recheck_preds: Vec::new(),
        }
    }
}

/// Port of `CSaturationIndividualNodeFUNCTIONALConceptsExtensionData`.
///
/// W489 ports the successor-facing role-extension data surface used by SAT-6.
/// Predecessor queues, qualified-atmost queues, and forwarding hashes remain
/// represented by typed/opaque fields until their callers are ported.
#[derive(Clone)]
pub struct SaturationIndividualNodeFunctionalConceptsExtensionData {
    /// `mSuccessorExtensionInitialized`.
    pub successor_extension_initialized: bool,
    /// `mExtensionProcessingQueued`.
    pub extension_processing_queued: bool,
    /// `mIndiProcessNode`.
    pub indi_process_node: SatNodeId,
    /// `mLinkedSuccRoleFUNCTIONALConceptExtHash`.
    pub linked_succ_role_functional_concept_ext_hash:
        SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash,
    /// `mSuccessorExtensionProcessLinker`.
    pub successor_extension_process_linker: SaturationSuccessorFunctionalConceptExtensionDataId,
    /// `mLinkedSuccessorAddedRoleProcessLinker`.
    pub linked_successor_added_role_process_linker: RoleSaturationProcessLinkerId,
    /// `mFunctionalityAddedRoleProcessLinker`.
    pub functionality_added_role_process_linker: RoleSaturationProcessLinkerId,
    /// The roles on the `functionality_added_role_process_linker` chain, kept
    /// in step with every write of that field, so the chain's membership test
    /// is a set lookup instead of a walk of the (often long) pending chain.
    pub functionality_added_roles: crate::fxhash::FxHashSet<RoleId>,
    /// `mCopyingInitializingRoleProcessLinker`.
    pub copying_initializing_role_process_linker: RoleSaturationProcessLinkerId,
    /// Interned role chain of functional roles installed while this node owned a
    /// `linked_role_succ_hash`, used to lazily populate
    /// `role_functional_concepts_queuing_required` when a role bucket is first
    /// materialized instead of pre-allocating empty buckets for every role.
    pub functional_succ_queuing_role_process_linker: RoleSaturationProcessLinkerId,
    /// `mQualFuncAtmostConProcessLinker`.
    pub qual_func_atmost_con_process_linker: ConceptSaturationProcessLinkerId,
    /// `mLinkedPredecessorAddedRoleProcessLinker`.
    pub linked_predecessor_added_role_process_linker: RoleSaturationProcessLinkerId,
    /// `mPredecessorExtensionProcessLinker` (`CSaturationPredecessorFUNCTIONALConceptExtensionData*`, not yet ported).
    pub predecessor_extension_process_linker: Cint64,
    /// `mForwardingPredMergedHash` (`CPROCESSHASH<CIndividualSaturationProcessNode*,CRole*>*`).
    pub forwarding_pred_merged_hash: HashMap<SatNodeId, HashSet<RoleId>>,
    /// Monotonic maximum forwarded successor cardinality per
    /// `(anc_sat_node, indi_proc_sat_node, creation_role)`.
    /// Tracks late cardinality increases (`1 -> k`) without re-triggering when
    /// `update_role_all_concepts_extensions` resolves `indi_proc_sat_node` to a
    /// richer successor node and deactivates the original link entry.
    pub forwarding_pred_merged_count: HashMap<(SatNodeId, SatNodeId, RoleId), Cint64>,
    /// `mQualifiedFunctionalAtmostConceptProcessSet` (`CPROCESSSET<CConceptSaturationDescriptor*>*`).
    pub qualified_functional_atmost_concept_process_set:
        crate::fxhash::FxHashSet<ConceptSaturationDescriptorId>,
    /// Per-role incremental cursor for predecessor functional merging.
    pub predecessor_merge_cursors: crate::fxhash::FxHashMap<RoleId, PredecessorMergeCursor>,
}

impl Default for SaturationIndividualNodeFunctionalConceptsExtensionData {
    fn default() -> Self {
        Self {
            successor_extension_initialized: false,
            extension_processing_queued: false,
            indi_process_node: SatNodeId::NONE,
            linked_succ_role_functional_concept_ext_hash:
                SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash::new(),
            successor_extension_process_linker:
                SaturationSuccessorFunctionalConceptExtensionDataId::NONE,
            linked_successor_added_role_process_linker: RoleSaturationProcessLinkerId::NONE,
            functionality_added_role_process_linker: RoleSaturationProcessLinkerId::NONE,
            functionality_added_roles: Default::default(),
            copying_initializing_role_process_linker: RoleSaturationProcessLinkerId::NONE,
            functional_succ_queuing_role_process_linker: RoleSaturationProcessLinkerId::NONE,
            qual_func_atmost_con_process_linker: ConceptSaturationProcessLinkerId::NONE,
            linked_predecessor_added_role_process_linker: RoleSaturationProcessLinkerId::NONE,
            predecessor_extension_process_linker: INVALID,
            forwarding_pred_merged_hash: HashMap::default(),
            forwarding_pred_merged_count: HashMap::default(),
            qualified_functional_atmost_concept_process_set: Default::default(),
            predecessor_merge_cursors: Default::default(),
        }
    }
}

impl SaturationIndividualNodeFunctionalConceptsExtensionData {
    /// Port of `CSaturationIndividualNodeFUNCTIONALConceptsExtensionData(CProcessContext*)`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initFUNCTIONALConceptsExtensionData`.
    pub fn init_functional_concepts_extension_data(
        &mut self,
        indi_process_node: SatNodeId,
    ) -> &mut Self {
        self.linked_succ_role_functional_concept_ext_hash
            .init_linked_successor_role_functional_concepts_extension_hash();
        self.indi_process_node = indi_process_node;
        self.linked_successor_added_role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.linked_predecessor_added_role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.qual_func_atmost_con_process_linker = ConceptSaturationProcessLinkerId::NONE;
        self.functionality_added_role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.functionality_added_roles.clear();
        self.copying_initializing_role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.functional_succ_queuing_role_process_linker = RoleSaturationProcessLinkerId::NONE;
        self.successor_extension_initialized = false;
        self.extension_processing_queued = false;
        self.successor_extension_process_linker =
            SaturationSuccessorFunctionalConceptExtensionDataId::NONE;
        self.predecessor_extension_process_linker = INVALID;
        self.forwarding_pred_merged_hash.clear();
        self.forwarding_pred_merged_count.clear();
        self.qualified_functional_atmost_concept_process_set.clear();
        self.predecessor_merge_cursors.clear();
        self
    }

    /// Port of `isSuccessorExtensionInitialized`.
    pub fn is_successor_extension_initialized(&self) -> bool {
        self.successor_extension_initialized
    }

    /// Port of `setSuccessorExtensionInitialized`.
    pub fn set_successor_extension_initialized(&mut self, initialized: bool) -> &mut Self {
        self.successor_extension_initialized = initialized;
        self
    }

    /// Port of `isExtensionProcessingQueued`.
    pub fn is_extension_processing_queued(&self) -> bool {
        self.extension_processing_queued
    }

    /// Port of `setExtensionProcessingQueued`.
    pub fn set_extension_processing_queued(&mut self, queued: bool) -> &mut Self {
        self.extension_processing_queued = queued;
        self
    }

    /// Port of `getLinkedSuccessorRoleFUNCTIONALConceptsExtensionHash`.
    pub fn get_linked_successor_role_functional_concepts_extension_hash(
        &self,
    ) -> &SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash {
        &self.linked_succ_role_functional_concept_ext_hash
    }

    /// Mutable port-facing access to the embedded linked-successor role hash.
    pub fn linked_successor_role_functional_concepts_extension_hash_mut(
        &mut self,
    ) -> &mut SaturationLinkedSuccessorRoleFunctionalConceptsExtensionHash {
        &mut self.linked_succ_role_functional_concept_ext_hash
    }

    /// Port of `hasSuccessorExtensionProcessData`.
    pub fn has_successor_extension_process_data(&self) -> bool {
        self.successor_extension_process_linker.is_some()
    }

    /// Port of `getSuccessorExtensionProcessDataLinker`.
    pub fn get_successor_extension_process_data_linker(
        &self,
    ) -> SaturationSuccessorFunctionalConceptExtensionDataId {
        self.successor_extension_process_linker
    }

    /// Port-facing append for `addSuccessorExtensionProcessData`.
    pub fn add_successor_extension_process_data(
        &mut self,
        process_data: SaturationSuccessorFunctionalConceptExtensionDataId,
        next: SaturationSuccessorFunctionalConceptExtensionDataId,
    ) -> &mut Self {
        if process_data.is_some() {
            self.successor_extension_process_linker = process_data;
            let _ = next;
        }
        self
    }

    /// Port of `getForwardingPredecessorMergedHash`.
    ///
    /// The Rust `HashMap` is allocated with the parent struct, so `create` is a
    /// no-op preserved for the port-facing signature.
    pub fn get_forwarding_predecessor_merged_hash(
        &mut self,
        create: bool,
    ) -> &mut HashMap<SatNodeId, HashSet<RoleId>> {
        let _ = create;
        &mut self.forwarding_pred_merged_hash
    }

    /// Port of `hasIndividualNodeForwardingPredecessorMerged(indiNode)`.
    pub fn has_individual_node_forwarding_predecessor_merged_node(
        &self,
        indi_node: SatNodeId,
    ) -> bool {
        self.forwarding_pred_merged_hash.contains_key(&indi_node)
    }

    /// Port of `hasIndividualNodeForwardingPredecessorMerged(indiNode,role)`.
    pub fn has_individual_node_forwarding_predecessor_merged(
        &self,
        indi_node: SatNodeId,
        role: RoleId,
    ) -> bool {
        self.forwarding_pred_merged_hash
            .get(&indi_node)
            .map(|roles| roles.contains(&role))
            .unwrap_or(false)
    }

    /// Port of `setIndividualNodeForwardingPredecessorMerged`.
    pub fn set_individual_node_forwarding_predecessor_merged(
        &mut self,
        indi_node: SatNodeId,
        role: RoleId,
    ) -> &mut Self {
        if indi_node.is_some() && role.is_some() {
            self.forwarding_pred_merged_hash
                .entry(indi_node)
                .or_default()
                .insert(role);
        }
        self
    }

    /// Monotonic maximum cardinality already forwarded for
    /// `(anc_node, indi_proc_node, creation_role)`.
    pub fn get_individual_node_forwarding_predecessor_merged_count(
        &self,
        anc_node: SatNodeId,
        indi_proc_node: SatNodeId,
        role: RoleId,
    ) -> Cint64 {
        self.forwarding_pred_merged_count
            .get(&(anc_node, indi_proc_node, role))
            .copied()
            .unwrap_or(0)
    }

    /// Record that `(anc_node, indi_proc_node, creation_role)` was forwarded at
    /// least at `count` (monotone max).
    pub fn set_individual_node_forwarding_predecessor_merged_count(
        &mut self,
        anc_node: SatNodeId,
        indi_proc_node: SatNodeId,
        role: RoleId,
        count: Cint64,
    ) -> &mut Self {
        if anc_node.is_some() && indi_proc_node.is_some() && role.is_some() {
            let entry = self
                .forwarding_pred_merged_count
                .entry((anc_node, indi_proc_node, role))
                .or_insert(0);
            if count > *entry {
                *entry = count;
            }
        }
        self
    }
}

// ===========================================================================
// CSaturationIndividualNodeDatatypeData
// ===========================================================================

/// Port of `CSaturationIndividualNodeDatatypeData`.
#[derive(Clone)]
pub struct SaturationIndividualNodeDatatypeData {
    /// `mProcessContext`.
    pub process_context: Cint64,
    /// `mAppliedDataLiteral` (`CDataLiteral*`, opaque).
    applied_data_literal: Cint64,
    /// `mAppliedDatatype` (`CDatatype*`, opaque).
    applied_datatype: Cint64,
}

impl Default for SaturationIndividualNodeDatatypeData {
    fn default() -> Self {
        SaturationIndividualNodeDatatypeData {
            process_context: INVALID,
            applied_data_literal: INVALID,
            applied_datatype: INVALID,
        }
    }
}

impl SaturationIndividualNodeDatatypeData {
    /// Port of `CSaturationIndividualNodeDatatypeData(CProcessContext*)`.
    pub fn new(process_context: Cint64) -> Self {
        SaturationIndividualNodeDatatypeData {
            process_context,
            ..Default::default()
        }
    }

    /// Port of `initExtensionData`.
    pub fn init_extension_data(&mut self, _indi_process_node: SatNodeId) -> &mut Self {
        self.applied_datatype = INVALID;
        self.applied_data_literal = INVALID;
        self
    }

    /// Port of `getAppliedDataLiteral`.
    pub fn get_applied_data_literal(&self) -> Cint64 {
        self.applied_data_literal
    }

    /// Port of `getAppliedDatatype`.
    pub fn get_applied_datatype(&self) -> Cint64 {
        self.applied_datatype
    }

    /// Port of `setAppliedDataLiteral`.
    pub fn set_applied_data_literal(&mut self, data_literal: Cint64) -> &mut Self {
        self.applied_data_literal = data_literal;
        self
    }

    /// Port of `setAppliedDatatype`.
    pub fn set_applied_datatype(&mut self, datatype: Cint64) -> &mut Self {
        self.applied_datatype = datatype;
        self
    }
}

// ===========================================================================
// CImplicationReapplyConceptSaturationDescriptor
// ===========================================================================

/// Port of `CImplicationReapplyConceptSaturationDescriptor`.
///
/// `CLinkerBase<CConcept*,Self>` stores the implication concept as its data and
/// the intrusive self-chain next pointer. `mNextTriggerConcept` is a pointer
/// into that concept's immutable operand linker. The Rust representation keeps
/// the same non-owning cursor as an operand index, avoiding a copied `Vec` for
/// every reapply descriptor.
#[derive(Clone, Copy)]
pub struct ImplicationReapplyConceptSaturationDescriptor {
    /// `CLinkerBase` data (`getData()`): the implication concept.
    implication_concept: Id32<super::super::model::concept::Concept>,
    /// `mNextTriggerConcept`, encoded as an index into
    /// `implication_concept.getOperandList()`; `u32::MAX` is the C++ null pointer.
    next_trigger_index: u32,
    /// `CLinkerBase` intrusive next link.
    next: Id32<ImplicationReapplyConceptSaturationDescriptor>,
}

impl Default for ImplicationReapplyConceptSaturationDescriptor {
    fn default() -> Self {
        ImplicationReapplyConceptSaturationDescriptor {
            implication_concept: Id32::NONE,
            next_trigger_index: u32::MAX,
            next: Id32::NONE,
        }
    }
}

impl ImplicationReapplyConceptSaturationDescriptor {
    /// Port of `CImplicationReapplyConceptSaturationDescriptor::CImplicationReapplyConceptSaturationDescriptor`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initImplicationReapllyConceptSaturationDescriptor`.
    pub fn init_implication_reaplly_concept_saturation_descriptor(
        &mut self,
        impl_concept: ConceptId,
        next_trigger_index: Option<usize>,
    ) -> &mut Self {
        self.implication_concept = Id32::new(impl_concept);
        self.next_trigger_index = next_trigger_index.map_or(u32::MAX, |index| {
            assert!(index < u32::MAX as usize, "operand index beyond 32 bits");
            index as u32
        });
        self
    }

    /// Port of `getImplicationConcept`.
    pub fn get_implication_concept(&self) -> ConceptId {
        self.implication_concept.get()
    }

    /// Port of `getNextTriggerConcept`, represented as an immutable operand
    /// cursor rather than a Rust reference with an arena lifetime.
    pub fn get_next_trigger_index(&self) -> Option<usize> {
        (self.next_trigger_index != u32::MAX).then_some(self.next_trigger_index as usize)
    }

    /// Port of `getNext`.
    pub fn get_next(&self) -> ImplicationReapplyConceptSaturationDescriptorId {
        self.next.get()
    }

    /// Port of `setNext`.
    pub fn set_next(&mut self, next: ImplicationReapplyConceptSaturationDescriptorId) -> &mut Self {
        self.next = Id32::new(next);
        self
    }
}

// ===========================================================================
// CSaturationModifiedProcessUpdateLinker
// ===========================================================================

/// Port of `CSaturationModifiedProcessUpdateLinker::MODIFICATIONPROCESSUPDATETYPE`.
///
/// Konclude defines one value here:
/// `UPDATEPDISJUNCTCOMMONCONCEPTSEXTRACTION`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SaturationModificationProcessUpdateType {
    UpdateDisjunctCommonConceptExtraction,
}

/// Port of `CSaturationModifiedProcessUpdateLinker`.
#[derive(Clone)]
pub struct SaturationModifiedProcessUpdateLinker {
    /// `CLinkerBase` data (`CIndividualSaturationProcessNode*`).
    pub processing_individual: SatNodeId,
    /// `CLinkerBase` intrusive next link.
    pub next: SaturationModifiedProcessUpdateLinkerId,
    /// `mUpdateType`.
    pub update_type: SaturationModificationProcessUpdateType,
}

impl Default for SaturationModifiedProcessUpdateLinker {
    fn default() -> Self {
        SaturationModifiedProcessUpdateLinker {
            processing_individual: SatNodeId::NONE,
            next: SaturationModifiedProcessUpdateLinkerId::NONE,
            update_type:
                SaturationModificationProcessUpdateType::UpdateDisjunctCommonConceptExtraction,
        }
    }
}

impl SaturationModifiedProcessUpdateLinker {
    /// Port of `CSaturationModifiedProcessUpdateLinker::CSaturationModifiedProcessUpdateLinker`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Port of `initProcessUpdateLinker`.
    pub fn init_process_update_linker(
        &mut self,
        individual: SatNodeId,
        update_type: SaturationModificationProcessUpdateType,
    ) -> &mut Self {
        self.processing_individual = individual;
        self.update_type = update_type;
        self.next = SaturationModifiedProcessUpdateLinkerId::NONE;
        self
    }

    /// Port of `setProcessingIndividual`.
    pub fn set_processing_individual(&mut self, individual: SatNodeId) -> &mut Self {
        self.processing_individual = individual;
        self
    }

    /// Port of `getProcessingIndividual`.
    pub fn get_processing_individual(&self) -> SatNodeId {
        self.processing_individual
    }

    /// Port of `getUpdateType`.
    pub fn get_update_type(&self) -> SaturationModificationProcessUpdateType {
        self.update_type
    }

    /// Port of `setUpdateType`.
    pub fn set_update_type(
        &mut self,
        update_type: SaturationModificationProcessUpdateType,
    ) -> &mut Self {
        self.update_type = update_type;
        self
    }

    /// Port of `getNext`.
    pub fn get_next(&self) -> SaturationModifiedProcessUpdateLinkerId {
        self.next
    }

    /// Port of `setNext`.
    pub fn set_next(&mut self, next: SaturationModifiedProcessUpdateLinkerId) -> &mut Self {
        self.next = next;
        self
    }
}

// ===========================================================================
// CConceptSaturationDescriptorReapplyData  (by-value map value)
// ===========================================================================

/// Port of `CConceptSaturationDescriptorReapplyData`.
///
/// The value stored in `CReapplyConceptSaturationLabelSet`'s concept-dep hashes:
/// the concept saturation descriptor and the implication-reapply descriptor.
#[derive(Clone, Copy)]
pub struct ConceptSaturationDescriptorReapplyData {
    /// `mConSatDes`.
    con_sat_des: Id32<ConceptSaturationDescriptor>,
    /// `mImpReapplyConSatDes`.
    imp_reapply_con_sat_des: Id32<ImplicationReapplyConceptSaturationDescriptor>,
}

impl Default for ConceptSaturationDescriptorReapplyData {
    fn default() -> Self {
        ConceptSaturationDescriptorReapplyData {
            con_sat_des: Id32::NONE,
            imp_reapply_con_sat_des: Id32::NONE,
        }
    }
}

impl ConceptSaturationDescriptorReapplyData {
    /// Port of `CConceptSaturationDescriptorReapplyData::CConceptSaturationDescriptorReapplyData`.
    pub fn new() -> Self {
        Self::default()
    }
    #[inline]
    pub fn of(
        con_sat_des: ConceptSaturationDescriptorId,
        imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId,
    ) -> Self {
        ConceptSaturationDescriptorReapplyData {
            con_sat_des: Id32::new(con_sat_des),
            imp_reapply_con_sat_des: Id32::new(imp_reapply_con_sat_des),
        }
    }
    #[inline]
    pub fn con_sat_des(&self) -> ConceptSaturationDescriptorId {
        self.con_sat_des.get()
    }
    #[inline]
    pub fn imp_reapply_con_sat_des(&self) -> ImplicationReapplyConceptSaturationDescriptorId {
        self.imp_reapply_con_sat_des.get()
    }
    #[inline]
    pub fn set_con_sat_des(&mut self, con_sat_des: ConceptSaturationDescriptorId) {
        self.con_sat_des = Id32::new(con_sat_des);
    }
    #[inline]
    pub fn set_imp_reapply_con_sat_des(
        &mut self,
        imp_reapply_con_sat_des: ImplicationReapplyConceptSaturationDescriptorId,
    ) {
        self.imp_reapply_con_sat_des = Id32::new(imp_reapply_con_sat_des);
    }
}

/// Persistent inherited saturation-label chunks. Copying a label clones only
/// shared `Arc`s. To keep lookup time bounded on long copy chains, periodically
/// chunks are folded into one sorted checkpoint shared by the source and copy.
/// The checkpoint trades hash-table overhead for a compact binary-searchable
/// array while retaining newest-entry-wins lookup semantics.
#[derive(Clone)]
pub struct SaturationConceptTagLayers {
    checkpoint: Arc<Vec<(Cint64, ConceptSaturationDescriptorReapplyData)>>,
    layers: Arc<Vec<Arc<SaturationConceptTagMap<ConceptSaturationDescriptorReapplyData>>>>,
}

impl Default for SaturationConceptTagLayers {
    fn default() -> Self {
        Self {
            checkpoint: Arc::new(Vec::new()),
            layers: Arc::new(Vec::new()),
        }
    }
}

impl SaturationConceptTagLayers {
    #[inline]
    pub fn get(&self, key: &Cint64) -> Option<&ConceptSaturationDescriptorReapplyData> {
        self.layers
            .iter()
            .rev()
            .find_map(|layer| layer.get(key))
            .or_else(|| {
                self.checkpoint
                    .binary_search_by_key(key, |(tag, _)| *tag)
                    .ok()
                    .map(|index| &self.checkpoint[index].1)
            })
    }

    #[inline]
    pub fn contains_key(&self, key: &Cint64) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.checkpoint.len() + self.layers.iter().map(|layer| layer.len()).sum::<usize>()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.checkpoint.is_empty() && self.layers.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Cint64, &ConceptSaturationDescriptorReapplyData)> {
        self.layers
            .iter()
            .rev()
            .flat_map(|layer| layer.iter())
            .chain(self.checkpoint.iter().map(|(tag, data)| (tag, data)))
    }

    pub fn push_layer(
        &mut self,
        mut layer: SaturationConceptTagMap<ConceptSaturationDescriptorReapplyData>,
    ) {
        if layer.is_empty() {
            return;
        }

        // One tag carries two independently populated pointers. The original
        // flat overflow-map merge retained an older pointer whenever the newer
        // entry left that component empty. Preserve that component-wise merge
        // invariant before making this delta independently searchable; replacing
        // the whole value can silently discard either a concept descriptor or an
        // implication-reapply queue and makes saturation depend on checkpoint
        // frequency.
        for (tag, data) in layer.iter_mut() {
            if let Some(inherited) = self.get(tag) {
                if data.con_sat_des().is_none() {
                    data.set_con_sat_des(inherited.con_sat_des());
                }
                if data.imp_reapply_con_sat_des().is_none() {
                    data.set_imp_reapply_con_sat_des(inherited.imp_reapply_con_sat_des());
                }
            }
        }
        if self.layers.len() + 1 < saturation_label_checkpoint_layers() {
            Arc::make_mut(&mut self.layers).push(Arc::new(layer));
            return;
        }

        // Do not rebuild through a full-size temporary HashMap. On long copy
        // chains that briefly required the old checkpoint, a replacement hash
        // table, and the final vector simultaneously; glibc then retained the
        // freed multi-GiB hash allocations. Gather only the at-most-eight-layer
        // delta, collapse duplicate tags by insertion order, and merge it
        // directly with the already-sorted checkpoint.
        let delta_capacity =
            self.layers.iter().map(|chunk| chunk.len()).sum::<usize>() + layer.len();
        let mut delta = Vec::with_capacity(delta_capacity);
        for (generation, chunk) in self.layers.iter().enumerate() {
            delta.extend(chunk.iter().map(|(tag, data)| (*tag, *data, generation)));
        }
        let newest_generation = self.layers.len();
        delta.extend(
            layer
                .into_iter()
                .map(|(tag, data)| (tag, data, newest_generation)),
        );
        delta.sort_unstable_by(|left, right| {
            left.0.cmp(&right.0).then_with(|| left.2.cmp(&right.2))
        });

        let mut unique_delta = Vec::with_capacity(delta.len());
        for (tag, data, _) in delta {
            if unique_delta
                .last()
                .is_some_and(|(previous_tag, _)| *previous_tag == tag)
            {
                unique_delta.last_mut().unwrap().1 = data;
            } else {
                unique_delta.push((tag, data));
            }
        }

        let mut checkpoint = Vec::with_capacity(self.checkpoint.len() + unique_delta.len());
        let mut inherited = self.checkpoint.iter().copied().peekable();
        let mut newest = unique_delta.into_iter().peekable();
        loop {
            match (inherited.peek(), newest.peek()) {
                (Some((old_tag, _)), Some((new_tag, _))) if old_tag < new_tag => {
                    checkpoint.push(inherited.next().unwrap());
                }
                (Some((old_tag, _)), Some((new_tag, _))) if old_tag == new_tag => {
                    inherited.next();
                    checkpoint.push(newest.next().unwrap());
                }
                (Some(_), Some(_)) => checkpoint.push(newest.next().unwrap()),
                (Some(_), None) => checkpoint.extend(&mut inherited),
                (None, Some(_)) => checkpoint.extend(&mut newest),
                (None, None) => break,
            }
        }
        self.checkpoint = Arc::new(checkpoint);
        self.layers = Arc::new(Vec::new());
    }

    #[inline]
    pub fn diagnostic_vector_storage(&self) -> (usize, usize, usize) {
        (
            Arc::as_ptr(&self.layers) as usize,
            self.layers.len(),
            self.layers.capacity(),
        )
    }

    pub fn diagnostic_chunk_storage(&self) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        std::iter::once((
            Arc::as_ptr(&self.checkpoint) as usize,
            self.checkpoint.len(),
            self.checkpoint.capacity(),
        ))
        .filter(|(_, entries, _)| *entries > 0)
        .chain(
            self.layers
                .iter()
                .map(|layer| (Arc::as_ptr(layer) as usize, layer.len(), layer.capacity())),
        )
    }

    #[cfg(test)]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.checkpoint, &other.checkpoint) && Arc::ptr_eq(&self.layers, &other.layers)
    }
}

/// Snapshot entry for `CReapplyConceptSaturationLabelSetIterator`.
#[derive(Clone, Copy)]
pub struct ReapplyConceptSaturationLabelSetIteratorEntry {
    pub key: Cint64,
    pub data: ConceptSaturationDescriptorReapplyData,
}

/// Port of `CReapplyConceptSaturationLabelSetIterator`.
pub struct ReapplyConceptSaturationLabelSetIterator {
    entries: Vec<ReapplyConceptSaturationLabelSetIteratorEntry>,
    pos: usize,
    iterate_con_sat_des: bool,
    iterate_reapplies: bool,
}

impl ReapplyConceptSaturationLabelSetIterator {
    pub fn new(
        entries: Vec<ReapplyConceptSaturationLabelSetIteratorEntry>,
        iterate_con_sat_des: bool,
        iterate_reapplies: bool,
    ) -> Self {
        let mut it = Self {
            entries,
            pos: 0,
            iterate_con_sat_des,
            iterate_reapplies,
        };
        it.skip_invalid();
        it
    }

    fn is_iterator_valid_data(&self, data: &ConceptSaturationDescriptorReapplyData) -> bool {
        (data.con_sat_des().is_some() && self.iterate_con_sat_des)
            || (data.imp_reapply_con_sat_des().is_some() && self.iterate_reapplies)
    }

    fn skip_invalid(&mut self) {
        while self.pos != self.entries.len()
            && !self.is_iterator_valid_data(&self.entries[self.pos].data)
        {
            self.pos += 1;
        }
    }

    /// Port of `getDataTag`.
    pub fn get_data_tag(&self) -> Cint64 {
        if self.pos != self.entries.len() {
            self.entries[self.pos].key
        } else {
            INVALID
        }
    }

    /// Port of `getConceptSaturationDescriptor`.
    pub fn get_concept_saturation_descriptor(&self) -> ConceptSaturationDescriptorId {
        if self.pos != self.entries.len() {
            self.entries[self.pos].data.con_sat_des()
        } else {
            ConceptSaturationDescriptorId::NONE
        }
    }

    /// Port of `getImplicationReapplyConceptSaturationDescriptor`.
    pub fn get_implication_reapply_concept_saturation_descriptor(
        &self,
    ) -> ImplicationReapplyConceptSaturationDescriptorId {
        if self.pos != self.entries.len() {
            self.entries[self.pos].data.imp_reapply_con_sat_des()
        } else {
            ImplicationReapplyConceptSaturationDescriptorId::NONE
        }
    }

    /// Port of `hasNext`.
    pub fn has_next(&self) -> bool {
        self.pos != self.entries.len()
    }

    /// Port of `moveNext`.
    pub fn move_next(&mut self) -> &mut Self {
        if self.pos != self.entries.len() {
            self.pos += 1;
            self.skip_invalid();
        }
        self
    }
}

// ===========================================================================
// CReapplyConceptSaturationLabelSet
// ===========================================================================

/// Port of `CReapplyConceptSaturationLabelSet`.
///
/// The saturation twin of `CReapplyConceptLabelSet`: the per-node saturated
/// concept label, addressed by two concept-tag → reapply-data hashes (the main
/// + an additional overflow copy), the head of the concept-saturation-descriptor
/// chain, the last nominal-independent descriptor, the concept-set flags
/// (opaque), the counts, and the modified-update-linker chain.
///
/// KONCLUDE-PORT-NOTE[api]: the insertion / clash / implication-reapply insertion
/// surface is live as `ProcessContext` helpers because it mutates label-set map
/// state and descriptor arenas together. Iterator/copy/flag helpers still walk
/// opaque `CConceptSetFlags` payloads and stay deferred. The struct + ctor +
/// init/copy + count/linker accessors + the simple `hasConcept`/`containsConcept`
/// lookups are ported here so the s-units can hold and read the label set.
#[derive(Clone)]
pub struct ReapplyConceptSaturationLabelSet {
    /// `mConceptDesDepHash` (`CPROCESSHASH<cint64,CConceptSaturationDescriptorReapplyData>`).
    pub concept_des_dep_hash: SaturationConceptTagMap<ConceptSaturationDescriptorReapplyData>,
    /// `mAdditionalConceptDesDepHash` (the overflow copy, allocated lazily in C++).
    pub additional_concept_des_dep_hash: SaturationConceptTagLayers,
    /// Whether the additional overflow hash has been allocated (`mAdditional… != nullptr`).
    pub has_additional_concept_des_dep_hash: bool,
    /// `mConceptSatDesLinker` (head of the concept-saturation-descriptor chain).
    pub concept_sat_des_linker: ConceptSaturationDescriptorId,
    /// `mLastNominalIndepConSatDes`.
    pub last_nominal_indep_con_sat_des: ConceptSaturationDescriptorId,
    /// `mConceptFlags` (`CConceptSetFlags`, by value → opaque flag word).
    pub concept_flags: Cint64,
    /// `mConceptCount`.
    pub concept_count: Cint64,
    /// `mTotelCount` (C++ spelling preserved).
    pub totel_count: Cint64,
    /// `mModifiedUpdateLinker` (`CSaturationModifiedProcessUpdateLinker*`).
    pub modified_update_linker: SaturationModifiedProcessUpdateLinkerId,
    /// `mProcessContext` (opaque per-test owner handle).
    pub process_context: Cint64,
    /// w6: the positive role-chain automaton concepts of this label, as a
    /// reference into `ProcessContext::sat_lane.sets` (0 = none). They have no
    /// entry in the hashes and no descriptor in the chain; read the label
    /// through the `ProcessContext::sat_label_*` functions.
    pub lane_set: u32,
    /// w6 (lane mode 3): the part of `lane_set` whose transitions have been
    /// processed. `lane_set != lane_done` exactly while the node has the
    /// lane marker in its concept queue.
    pub lane_done: u32,
}

impl ReapplyConceptSaturationLabelSet {
    /// `ADDITIONALCOPYSIZE` (`const static cint64 = 300`).
    pub const ADDITIONALCOPYSIZE: Cint64 = 300;

    /// Port of the `CReapplyConceptSaturationLabelSet(CProcessContext*)` ctor.
    pub fn new(process_context: Cint64) -> Self {
        ReapplyConceptSaturationLabelSet {
            concept_des_dep_hash: SaturationConceptTagMap::default(),
            additional_concept_des_dep_hash: SaturationConceptTagLayers::default(),
            has_additional_concept_des_dep_hash: false,
            concept_sat_des_linker: ConceptSaturationDescriptorId::NONE,
            last_nominal_indep_con_sat_des: ConceptSaturationDescriptorId::NONE,
            concept_flags: 0,
            concept_count: 0,
            totel_count: 0,
            modified_update_linker: SaturationModifiedProcessUpdateLinkerId::NONE,
            process_context,
            lane_set: 0,
            lane_done: 0,
        }
    }
    /// Port of `initReapplyConceptSaturationLabelSet` (reset the per-test state).
    pub fn init_reapply_concept_saturation_label_set(&mut self) -> &mut Self {
        self.concept_des_dep_hash.clear();
        self.additional_concept_des_dep_hash = SaturationConceptTagLayers::default();
        self.has_additional_concept_des_dep_hash = false;
        self.concept_sat_des_linker = ConceptSaturationDescriptorId::NONE;
        self.last_nominal_indep_con_sat_des = ConceptSaturationDescriptorId::NONE;
        self.concept_flags = 0;
        self.concept_count = 0;
        self.totel_count = 0;
        self.modified_update_linker = SaturationModifiedProcessUpdateLinkerId::NONE;
        self.lane_set = 0;
        self.lane_done = 0;
        self
    }
    /// Port of `getConceptCount` (`return mConceptCount`).
    pub fn get_concept_count(&self) -> Cint64 {
        self.concept_count
    }
    /// Port of `getTotalCount` (`return mTotelCount`).
    pub fn get_total_count(&self) -> Cint64 {
        self.totel_count
    }
    /// Port of `getConceptSaturationDescriptionLinker` (`return mConceptSatDesLinker`).
    pub fn get_concept_saturation_description_linker(&self) -> ConceptSaturationDescriptorId {
        self.concept_sat_des_linker
    }
    /// Port of `getLastNominalIndependentConceptSaturationDescriptorLinker`
    /// (`return mLastNominalIndepConSatDes`).
    pub fn get_last_nominal_independent_concept_saturation_descriptor_linker(
        &self,
    ) -> ConceptSaturationDescriptorId {
        self.last_nominal_indep_con_sat_des
    }
    /// Port of `setLastNominalIndependentConceptSaturationDescriptorLinker`
    /// (`mLastNominalIndepConSatDes = conSatDes`).
    pub fn set_last_nominal_independent_concept_saturation_descriptor_linker(
        &mut self,
        con_sat_des: ConceptSaturationDescriptorId,
    ) -> &mut Self {
        self.last_nominal_indep_con_sat_des = con_sat_des;
        self
    }
    /// Port of `hasModifiedUpdateLinkers` (`return mModifiedUpdateLinker != nullptr`).
    pub fn has_modified_update_linkers(&self) -> bool {
        self.modified_update_linker.is_some()
    }
    /// Port of `getModifiedUpdateLinker` (`return mModifiedUpdateLinker`).
    pub fn get_modified_update_linker(&self) -> SaturationModifiedProcessUpdateLinkerId {
        self.modified_update_linker
    }
    /// Port of `setModifiedUpdateLinker` (`mModifiedUpdateLinker = modUpdateLinker`).
    pub fn set_modified_update_linker(
        &mut self,
        mod_update_linker: SaturationModifiedProcessUpdateLinkerId,
    ) -> &mut Self {
        self.modified_update_linker = mod_update_linker;
        self
    }
    /// Port of `getConceptFlags` (`return &mConceptFlags`).
    pub fn get_concept_flags(&self) -> Cint64 {
        self.concept_flags
    }
    /// Port of `containsConceptOrReapllyQueue(conTag)` — concept present in either
    /// hash (C++ spelling of "Reapply" preserved).
    /// Hash part only: callers use `ProcessContext::sat_label_contains_concept_or_reaplly_queue`.
    pub fn contains_concept_or_reaplly_queue_in_hash(&self, con_tag: Cint64) -> bool {
        self.concept_des_dep_hash.contains_key(&con_tag)
            || (self.has_additional_concept_des_dep_hash
                && self.additional_concept_des_dep_hash.contains_key(&con_tag))
    }

    /// The implication re-apply chain waiting for `con_tag` (hash part).
    pub fn implication_reapply_head_in_hash(
        &self,
        con_tag: Cint64,
    ) -> ImplicationReapplyConceptSaturationDescriptorId {
        let mut data = self.concept_des_dep_hash.get(&con_tag);
        if data.is_none() && self.has_additional_concept_des_dep_hash {
            data = self.additional_concept_des_dep_hash.get(&con_tag);
        }
        data.map(|data| data.imp_reapply_con_sat_des())
            .unwrap_or(ImplicationReapplyConceptSaturationDescriptorId::NONE)
    }

    /// Port of `getConceptSaturationDescriptor(cint64, ...)`.
    /// Hash part only: callers use
    /// `ProcessContext::sat_label_get_concept_saturation_descriptor_by_tag`.
    pub fn get_concept_saturation_descriptor_by_tag_in_hash(
        &self,
        con_tag: Cint64,
        con_sat_des: &mut ConceptSaturationDescriptorId,
        imp_reapply_con_sat_des: &mut ImplicationReapplyConceptSaturationDescriptorId,
    ) -> bool {
        let mut data = self.concept_des_dep_hash.get(&con_tag);
        let mut contained = data.is_some();
        if data.is_none() && self.has_additional_concept_des_dep_hash {
            data = self.additional_concept_des_dep_hash.get(&con_tag);
            contained = data.is_some();
        }
        if contained {
            let data = data.unwrap();
            *con_sat_des = data.con_sat_des();
            if con_sat_des.is_some() {
                *imp_reapply_con_sat_des = data.imp_reapply_con_sat_des();
            } else {
                *imp_reapply_con_sat_des = ImplicationReapplyConceptSaturationDescriptorId::NONE;
            }
            contained &= con_sat_des.is_some();
        }
        contained
    }

    /// Port of `getConceptDescriptorAndReapplyQueue(cint64, ...)`.
    ///
    /// Unlike `getConceptSaturationDescriptor`, this returns whether the concept
    /// tag has an entry at all, including an implication-reapply entry whose
    /// direct concept descriptor is null.
    /// Hash part only: callers use
    /// `ProcessContext::sat_label_get_concept_descriptor_and_reapply_queue_by_tag`.
    pub fn get_concept_descriptor_and_reapply_queue_by_tag_in_hash(
        &self,
        con_tag: Cint64,
        con_sat_des: &mut ConceptSaturationDescriptorId,
        imp_reapply_con_sat_des: &mut ImplicationReapplyConceptSaturationDescriptorId,
    ) -> bool {
        let mut data = self.concept_des_dep_hash.get(&con_tag);
        if data.is_none() && self.has_additional_concept_des_dep_hash {
            data = self.additional_concept_des_dep_hash.get(&con_tag);
        }
        if let Some(data) = data {
            *con_sat_des = data.con_sat_des();
            *imp_reapply_con_sat_des = data.imp_reapply_con_sat_des();
            true
        } else {
            *con_sat_des = ConceptSaturationDescriptorId::NONE;
            *imp_reapply_con_sat_des = ImplicationReapplyConceptSaturationDescriptorId::NONE;
            false
        }
    }

    /// Port of `hasConcept(cint64, bool)`.
    /// Hash part only: callers use `ProcessContext::sat_label_has_concept_by_tag`.
    pub fn has_concept_by_tag_in_hash(
        &self,
        con_tag: Cint64,
        negated: bool,
        con_sat_descs: &super::super::model::substrate::Arena<ConceptSaturationDescriptor>,
    ) -> bool {
        let mut con_sat_des = ConceptSaturationDescriptorId::NONE;
        let mut imp_reapply = ImplicationReapplyConceptSaturationDescriptorId::NONE;
        if !self.get_concept_saturation_descriptor_by_tag_in_hash(
            con_tag,
            &mut con_sat_des,
            &mut imp_reapply,
        ) {
            return false;
        }
        con_sat_des.is_some()
            && con_sat_des.index() < con_sat_descs.len()
            && con_sat_descs.get(con_sat_des).get_negation() == negated
    }

    /// Port of `getIterator(bool iterateConSatDes, bool iterateReapplies)`.
    /// Hash part only: callers use `ProcessContext::sat_label_get_iterator`.
    pub fn get_iterator_in_hash(
        &self,
        iterate_con_sat_des: bool,
        iterate_reapplies: bool,
    ) -> ReapplyConceptSaturationLabelSetIterator {
        ReapplyConceptSaturationLabelSetIterator::new(
            self.iterator_entries_in_hash(),
            iterate_con_sat_des,
            iterate_reapplies,
        )
    }

    /// The logical hash entries (main entries shadow inherited ones), sorted
    /// by tag.
    pub fn iterator_entries_in_hash(&self) -> Vec<ReapplyConceptSaturationLabelSetIteratorEntry> {
        let mut entries: Vec<_> = self
            .concept_des_dep_hash
            .iter()
            .map(
                |(key, data)| ReapplyConceptSaturationLabelSetIteratorEntry {
                    key: *key,
                    data: *data,
                },
            )
            .collect();
        if self.has_additional_concept_des_dep_hash {
            // Main entries shadow inherited entries. Layers are visited newest
            // first, so retain only the first inherited value for each tag.
            // The former flat overflow map had exactly these lookup semantics.
            let mut seen: HashSet<Cint64> = self.concept_des_dep_hash.keys().copied().collect();
            entries.extend(self.additional_concept_des_dep_hash.iter().filter_map(
                |(key, data)| {
                    seen.insert(*key)
                        .then_some(ReapplyConceptSaturationLabelSetIteratorEntry {
                            key: *key,
                            data: *data,
                        })
                },
            ));
        }
        entries.sort_by_key(|entry| entry.key);
        entries
    }

    // W4.5-DEFER[api]: the remaining polarity-sensitive iterator/flag lookups
    // (`getConceptDescriptorAndReapplyQueue`, `hasConceptSaturationDescriptor`,
    // `containsConceptSaturationDescriptor`), `copyReapplyConceptSaturationLabelSet`,
    // `areAllConceptsInAdditionalHash`, and the concept-flag mutators need the
    // `CConceptSetFlags` port + `&mut ProcessContext` to read descriptor negation/tag
    // and allocate. The insertion and modified-update-linker equivalents are live as
    // ProcessContext helpers because they mutate label-set map/linker state and
    // descriptor/linker arenas together.
}

impl Default for ReapplyConceptSaturationLabelSet {
    fn default() -> Self {
        Self::new(INVALID)
    }
}

#[cfg(test)]
mod layered_label_tests {
    use super::*;

    fn data(raw: Cint64) -> ConceptSaturationDescriptorReapplyData {
        ConceptSaturationDescriptorReapplyData::of(ConceptSaturationDescriptorId::new(raw), ImplicationReapplyConceptSaturationDescriptorId::NONE)
    }

    #[test]
    fn saturation_layers_checkpoint_and_preserve_newest_entry_lookup() {
        let _test_env = crate::test_env::read();
        let mut layers = SaturationConceptTagLayers::default();
        let checkpoint_layers = saturation_label_checkpoint_layers();
        for tag in 0..checkpoint_layers as Cint64 {
            let mut layer = SaturationConceptTagMap::default();
            layer.insert(tag, data(tag + 10));
            layers.push_layer(layer);
        }
        assert_eq!(layers.checkpoint.len(), checkpoint_layers);
        assert!(layers.layers.is_empty());
        for tag in 0..checkpoint_layers as Cint64 {
            assert_eq!(layers.get(&tag).unwrap().con_sat_des().raw, tag + 10);
        }

        let mut newest = SaturationConceptTagMap::default();
        newest.insert(3, data(99));
        layers.push_layer(newest);
        assert_eq!(layers.get(&3).unwrap().con_sat_des().raw, 99);

        // Force another checkpoint and verify that a newer layer still wins
        // over the existing sorted checkpoint after the direct delta merge.
        let refill_start = checkpoint_layers as Cint64 + 30;
        for tag in refill_start..refill_start + checkpoint_layers as Cint64 - 1 {
            let mut layer = SaturationConceptTagMap::default();
            layer.insert(tag, data(tag + 100));
            layers.push_layer(layer);
        }
        assert!(layers.layers.is_empty());
        assert_eq!(layers.get(&3).unwrap().con_sat_des().raw, 99);
        for tag in refill_start..refill_start + checkpoint_layers as Cint64 - 1 {
            assert_eq!(layers.get(&tag).unwrap().con_sat_des().raw, tag + 100);
        }

        let mut copied = layers.clone();
        assert!(copied.ptr_eq(&layers));
        let mut copied_delta = SaturationConceptTagMap::default();
        let copied_tag = checkpoint_layers as Cint64 + 20;
        copied_delta.insert(copied_tag, data(120));
        copied.push_layer(copied_delta);
        assert!(!copied.ptr_eq(&layers));
        assert!(layers.get(&copied_tag).is_none());
        assert_eq!(copied.get(&copied_tag).unwrap().con_sat_des().raw, 120);
        assert_eq!(copied.get(&3).unwrap().con_sat_des().raw, 99);
    }

    #[test]
    fn saturation_layers_preserve_independently_populated_components() {
        let _test_env = crate::test_env::read();
        let mut layers = SaturationConceptTagLayers::default();
        let tag = 17;
        let mut concept_layer = SaturationConceptTagMap::default();
        concept_layer.insert(tag, data(41));
        layers.push_layer(concept_layer);

        let implication = ImplicationReapplyConceptSaturationDescriptorId::new(73);
        let mut implication_layer = SaturationConceptTagMap::default();
        implication_layer.insert(
            tag,
            ConceptSaturationDescriptorReapplyData::of(ConceptSaturationDescriptorId::NONE, implication),
        );
        layers.push_layer(implication_layer);

        let merged = layers.get(&tag).unwrap();
        assert_eq!(merged.con_sat_des().raw, 41);
        assert_eq!(merged.imp_reapply_con_sat_des().raw, 73);
    }

    #[test]
    fn successor_creation_roles_store_one_inline_and_clone_by_value() {
        let _test_env = crate::test_env::read();
        let role_a = RoleId::new(11);
        let role_b = RoleId::new(13);
        let mut original = CompactCreationRoleLinks::from(vec![NegLink {
            target: role_a,
            negated: false,
        }]);
        let mut copied = original.clone();

        assert!(!original.0.spilled());
        assert!(!copied.0.spilled());
        copied.push(NegLink {
            target: role_b,
            negated: true,
        });

        assert!(copied.0.spilled());
        assert_eq!(original.len(), 1);
        assert_eq!(copied.len(), 2);
        original[0].negated = true;
        assert!(original[0].negated);
        assert!(!copied[0].negated);
    }
}

#[cfg(test)]
mod concept_extension_map_tests {
    use super::*;

    #[test]
    fn opposite_polarity_of_one_tag_is_a_conflict_not_an_overwrite() {
        let concept = ConceptId::new(7);
        let mut map = SaturationConceptExtensionMap::new();
        map.insert(11, ConceptNegationPair::new(concept, false));
        map.insert(11, ConceptNegationPair::new(concept, false));
        assert!(!map.polarity_conflict);
        map.insert(11, ConceptNegationPair::new(concept, true));
        assert!(map.polarity_conflict);
        let kept: Vec<_> = map.iter().map(|(tag, pair)| (*tag, pair.negation)).collect();
        assert_eq!(kept, [(11, false)]);
    }
}

#[cfg(test)]
mod packed_record_tests {
    use super::*;

    #[test]
    fn packed_records_keep_null_ids_large_ids_and_negation() {
        let largest = (u32::MAX - 1) as Cint64;
        assert!(Id32::<ConceptSaturationDescriptor>::new(Id::NONE).get().is_none());
        assert_eq!(Id32::<ConceptSaturationDescriptor>::new(Id::new(largest)).get().raw, largest);
        assert_eq!(Id32::<ConceptSaturationDescriptor>::new(Id::new(0)).get().raw, 0);

        let mut descriptor = ConceptSaturationDescriptor::new();
        assert!(descriptor.get_concept().is_none() && !descriptor.get_negation());
        for raw in [0, 1, (1 << 31) - 2] {
            for negated in [false, true] {
                descriptor.init_concept_saturation_descriptor(ConceptId::new(raw), negated);
                assert_eq!(descriptor.get_concept().raw, raw);
                assert_eq!(descriptor.get_negation(), negated);
            }
        }
        descriptor.init_concept_saturation_descriptor(ConceptId::NONE, true);
        assert!(descriptor.get_concept().is_none() && descriptor.get_negation());

        let mut implication = ImplicationReapplyConceptSaturationDescriptor::new();
        assert_eq!(implication.get_next_trigger_index(), None);
        implication.init_implication_reaplly_concept_saturation_descriptor(ConceptId::new(7), Some(0));
        assert_eq!(implication.get_next_trigger_index(), Some(0));

        assert_eq!(std::mem::size_of::<ConceptSaturationDescriptor>(), 8);
        assert_eq!(std::mem::size_of::<BackwardSaturationPropagationLink>(), 12);
        assert_eq!(std::mem::size_of::<ImplicationReapplyConceptSaturationDescriptor>(), 12);
        assert_eq!(std::mem::size_of::<(Cint64, ConceptSaturationDescriptorReapplyData)>(), 16);
        assert_eq!(std::mem::size_of::<SaturationSuccessorData>(), 40);
    }

    #[test]
    #[should_panic(expected = "id beyond 32 bits")]
    fn an_id_beyond_32_bits_is_refused_not_cut_off() {
        let _ = Id32::<ConceptSaturationDescriptor>::new(Id::new(1 << 32));
    }
}
