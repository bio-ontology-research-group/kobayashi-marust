import ContextCalculus.SRIQN.PromotionTrace

/-!
# A syntax-bounded initial core and promotion envelope for every nominal model

Nominal denotations form a finite nonempty initial root set (one arbitrary
object if there are no nominals). Model-guided return traces from those roots
have a total core bound depending only on the finite ontology vocabulary and
its at-most bounds. No C2a condition or finite object domain is assumed.

This is not yet model-to-realisation completeness: witness-slot expansion,
its projection to the return traces, termination, and certificate extraction
still need proofs.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (upperL)

variable {CName Role D : Type}
variable [DecidableEq CName] [Nonempty D]
variable {O : Ontology CName Role} (I : Interp D CName Role)

/-- The semantic nominal core exists in every model, including infinite ones.
Different nominal names are allowed to denote the same object. -/
theorem nominal_roots (hI : models I O) :
    ∃ roots : Finset D,
      0 < roots.card ∧ roots.card ≤ max 1 (noms O).toFinset.card ∧
      (∀ a ∈ noms O, ∀ x, I.c a x → x ∈ roots) ∧
      (noms O ≠ [] → ∀ x, x ∈ roots ↔ ∃ a ∈ noms O, I.c a x) := by
  classical
  obtain ⟨x0⟩ := (inferInstance : Nonempty D)
  have hnom := (models_iff.1 hI).2
  let e : CName → D := fun a => if h : NomAt I a then h.choose else x0
  have he : ∀ a ∈ noms O, ∀ x, I.c a x ↔ x = e a := by
    intro a ha x
    have h := hnom a ha
    simp only [e, dif_pos h]
    exact h.choose_spec x
  let roots : Finset D := if noms O = [] then {x0} else (noms O).toFinset.image e
  have hmem : noms O ≠ [] → ∀ x, x ∈ roots ↔ ∃ a ∈ noms O, I.c a x := by
    intro hn x
    simp only [roots, if_neg hn, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, ha, (he a ha x).2 hx.symm⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, ha, ((he a ha x).1 hx).symm⟩
  refine ⟨roots, ?_, ?_, ?_, hmem⟩
  · by_cases hn : noms O = []
    · simp [roots, hn]
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
      exact Finset.card_pos.2 ⟨e a, (hmem hn (e a)).2 ⟨a, ha, (he a ha _).2 rfl⟩⟩
  · by_cases hn : noms O = []
    · simp [roots, hn]
    · simp only [roots, if_neg hn]
      exact Finset.card_image_le.trans (le_max_right _ _)
  · intro a ha x hx
    have hn : noms O ≠ [] := by intro hn; simp [hn] at ha
    exact (hmem hn x).2 ⟨a, ha, hx⟩

variable [Fintype CName] [Fintype Role] [DecidableEq Role] [DecidableEq D]

/-- A model supplies an initial core such that every allowed promotion run
has this ontology-dependent bound. The proof derives introduction depth
from the transition rules and blocking, not from a depth hypothesis. -/
theorem nominal_promotion_bound (hI : models I O)
    (treeLabel : D → D → Finset (RoleT Role)) :
    ∃ roots : Finset D,
      0 < roots.card ∧ (∀ a ∈ noms O, ∀ x, I.c a x → x ∈ roots) ∧
      ∀ s, PromotionRun (basePart O) I treeLabel roots s →
        s.roots.card ≤ promotionBound ((upperL (basePart O)).map fun q => q.2.1).sum
          (max 1 (noms O).toFinset.card) (promotionDepth (CName := CName) (Role := Role)) := by
  obtain ⟨roots, hpos, hcard, hcov, _⟩ := nominal_roots I hI
  refine ⟨roots, hpos, hcov, fun s hs => ?_⟩
  exact (promotionRun_core_bound (basePart O) I treeLabel (models_iff.1 hI).1 hs).trans
    (promotionBound_mono_initial _ _ hcard)

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.nominal_roots
#print axioms ContextCalculus.SRIQN.nominal_promotion_bound
