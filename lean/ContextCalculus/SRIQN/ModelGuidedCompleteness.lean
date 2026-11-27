import ContextCalculus.SRIQN.ModelGuidedExtraction
import ContextCalculus.SRIQN.ModelGuidedTermination
import ContextCalculus.SRIQN.NominalPromotionBound
import ContextCalculus.SRIQN.Forest

/-!
# General nominal model-to-realisation completeness

A semantic model supplies a nonempty nominal core, a terminating
model-guided witness forest, and all required supports. Its final core
has a syntax-dependent bound. The construction requires neither C2a
nor a finite semantic domain. Combining with forest soundness gives a
bounded-realisation characterisation for the normalized ALCHOIQ fragment;
this is not a refinement theorem for the production reasoner.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (upperL)
open ModelGuidedSlots
open Classical
variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]

/-- The bound depends only on nominal names, counting bounds, and the
finite record vocabulary. It is not a user-selected search cutoff. -/
def nominalCoreBound (O : Ontology CName Role) : Nat :=
  promotionBound ((upperL (basePart O)).map fun q => q.2.1).sum
    (max 1 (noms O).toFinset.card) (promotionDepth (CName := CName) (Role := Role))

/-- Every model, including an infinite one, supplies a finite nonempty
core realisation within the explicit ontology-dependent bound. -/
theorem model_has_bounded_realisation [Nonempty D] {O : Ontology CName Role}
    (I : Interp D CName Role) (hI : models I O) :
    ∃ roots : Finset D, 0 < roots.card ∧ roots.card ≤ nominalCoreBound O ∧
      Nonempty (RealisationN (basePart O) (noms O) {d // d ∈ roots}) := by
  obtain ⟨original, hpos, hbound, hcov, _⟩ := nominal_roots I hI
  have hIB := (models_iff.1 hI).1
  obtain ⟨s, hr, hq⟩ := exists_quiescent (basePart O) I hIB original
  have hw := run_wellFormed (basePart O) I hr
  refine ⟨s.roots, lt_of_lt_of_le hpos (Finset.card_le_card hw.original_roots), ?_,
    ⟨realisation_of_quiescent I hI hr hq hcov⟩⟩
  exact (run_core_bound (basePart O) I hIB hr).trans
    (promotionBound_mono_initial _ _ hbound)

/-- Completeness for all nominal ontologies at this normalized boundary.
Soundness of the converse uses the ALCHOIQ shape restriction. -/
theorem consistentN_iff_bounded_realisation {O : Ontology CName Role} (hA : IsALCHOIQ O) :
    ConsistentN O ↔ ∃ K : Type, ∃ _ : Fintype K,
      0 < Fintype.card K ∧ Fintype.card K ≤ nominalCoreBound O ∧
        Nonempty (RealisationN (basePart O) (noms O) K) := by
  constructor
  · rintro ⟨D, hD, I, hI⟩
    letI := hD
    obtain ⟨roots, hpos, hbound, hr⟩ := model_has_bounded_realisation I hI
    refine ⟨{d // d ∈ roots}, inferInstance, ?_, ?_, hr⟩
    · simpa using hpos
    · simpa using hbound
  · rintro ⟨K, hK, hpos, _, ⟨r⟩⟩
    letI := hK
    letI : Nonempty K := Fintype.card_pos_iff.1 hpos
    exact realisation_sound hA r

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.model_has_bounded_realisation
#print axioms ContextCalculus.SRIQN.consistentN_iff_bounded_realisation
