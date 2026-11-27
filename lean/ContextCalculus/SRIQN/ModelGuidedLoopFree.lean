import ContextCalculus.SRIQN.ModelGuidedReindex
import ContextCalculus.SRIQN.SelfLoop

/-! General nominal completeness with a checked restriction on core
diagonals. This retains absence of selected semantic loops through
promotion, extraction, reindexing, and forest reconstruction. -/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (labelOf)
open ModelGuidedSlots
open Classical
variable {CName Role D K : Type}

/-- No self edge for the specified directed roles. -/
def LoopFreeOn (lam : List (RoleT Role)) (I : Interp D CName Role) : Prop :=
  ∀ R ∈ lam, ∀ x, ¬ I.rt R x x

/-- The finite condition checked on a core. -/
def DiagonalFree [DecidableEq CName] [DecidableEq Role] [Fintype K]
    {B : SRIQ.Ontology CName Role} {N : List CName}
    (lam : List (RoleT Role)) (r : RealisationN B N K) : Prop :=
  ∀ c, ∀ R ∈ lam, R ∉ r.lab c c

def LoopFreeConsistentN (O : Ontology CName Role) (lam : List (RoleT Role)) : Prop :=
  ∃ (D : Type) (_ : Nonempty D) (I : Interp D CName Role), models I O ∧ LoopFreeOn lam I

variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]

theorem forestN_loopFree [Fintype K] {B : SRIQ.Ontology CName Role} {N : List CName}
    (r : RealisationN B N K) {lam : List (RoleT Role)} (hl : DiagonalFree lam r) :
    LoopFreeOn lam (forestN r) := by
  intro R hR x hx
  obtain ⟨c, _, hc⟩ := forestN_loop r hx
  exact hl c R hR hc

/-- A model with no selected loops yields a bounded numbered core with
exactly the same absence on every diagonal, including promoted roots. -/
theorem loopFree_nominal_complete {O : Ontology CName Role} {lam : List (RoleT Role)}
    (hc : LoopFreeConsistentN O lam) :
    ∃ k, 0 < k ∧ k ≤ nominalCoreBound O ∧
      ∃ r : RealisationN (basePart O) (noms O) (Fin k), DiagonalFree lam r := by
  obtain ⟨D, hD, I, hI, hloop⟩ := hc
  letI := hD
  obtain ⟨original, hpos, hb, hcov, _⟩ := nominal_roots I hI
  have hIB := (models_iff.1 hI).1
  obtain ⟨s, hr, hq⟩ := exists_quiescent (basePart O) I hIB original
  have hw := run_wellFormed (basePart O) I hr
  let r := realisation_of_quiescent I hI hr hq hcov
  refine ⟨s.roots.card, lt_of_lt_of_le hpos (Finset.card_le_card hw.original_roots),
    (run_core_bound (basePart O) I hIB hr).trans (promotionBound_mono_initial _ _ hb),
    r.reindex s.roots.equivFin, ?_⟩
  intro c R hR hmem
  exact hloop R hR _ ((SRIQ.mem_labelOf I).1 hmem)

theorem loopFree_consistent_of_realisation {O : Ontology CName Role} (hA : IsALCHOIQ O)
    [Fintype K] [Nonempty K] (r : RealisationN (basePart O) (noms O) K)
    {lam : List (RoleT Role)} (hl : DiagonalFree lam r) : LoopFreeConsistentN O lam := by
  obtain ⟨c⟩ := (inferInstance : Nonempty K)
  refine ⟨_, ⟨⟨.inl c, trivial⟩⟩, forestN r,
    models_iff.2 ⟨forestN_models_base r hA, fun a ha => forestN_nom r ha⟩,
    forestN_loopFree r hl⟩

theorem loopFree_consistent_iff_bounded {O : Ontology CName Role} (hA : IsALCHOIQ O)
    (lam : List (RoleT Role)) : LoopFreeConsistentN O lam ↔
      ∃ k, 0 < k ∧ k ≤ nominalCoreBound O ∧
        ∃ r : RealisationN (basePart O) (noms O) (Fin k), DiagonalFree lam r := by
  refine ⟨loopFree_nominal_complete, ?_⟩
  rintro ⟨k,hk,_,r,hl⟩
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact loopFree_consistent_of_realisation hA r hl

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.loopFree_nominal_complete
#print axioms ContextCalculus.SRIQN.loopFree_consistent_iff_bounded
