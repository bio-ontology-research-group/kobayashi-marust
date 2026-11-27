import ContextCalculus.SRIQN.ModelGuidedObstruction
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Existence of a saturated model-guided forest

Every operation strictly increases finite progress: an empty position
becomes observed, or a live position becomes permanently obstructed.
Both sets grow monotonically. A reachable state of maximal progress is
therefore quiescent. No bounded execution fuel, finite semantic domain,
C2a restriction, or assumed termination premise is used.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (labelOf)
open Classical

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

noncomputable def probeUniverse (nodes : Finset (PromotionBranch D))
    (slots : Finset (PromotionBranch D × D)) : Finset (PromotionBranch D) :=
  nodes ∪ slots.image (fun e => .child e.1 0 e.2)

/-- Each operation changes at least one position's finite progress state.
Core expansion uses the would-be child position, even though no child is
created there; that position is now permanently obstructed. -/
theorem step_strict_position {original : Finset D} {s t : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (ht : Step B I original s t)
    (nodes : Finset (PromotionBranch D)) (slots : Finset (PromotionBranch D × D))
    (hsn : s.nodes ⊆ nodes) (htn : t.nodes ⊆ nodes) (hte : t.coreSlots ⊆ slots) :
    ∃ p ∈ probeUniverse nodes slots,
      (¬ Observed s p ∧ Observed t p) ∨ (¬ Obstructed s p ∧ Obstructed t p) := by
  cases ht with
  | root r y _ _ hn hempty =>
      refine ⟨.anchor r 0 y, Finset.mem_union_left _ (htn (Finset.mem_insert_self _ _)),
        Or.inl ⟨?_, Or.inl (Finset.mem_insert_self _ _)⟩⟩
      exact fun h => h.elim hempty hn
  | child p y hp _ _ _ he hempty =>
      refine ⟨.child p 0 y, Finset.mem_union_left _ (htn (Finset.mem_insert_self _ _)),
        Or.inl ⟨?_, Or.inl (Finset.mem_insert_self _ _)⟩⟩
      rintro (h | h)
      · exact hempty h
      · exact h.elim (live_unobstructed B I hs p hp) he
  | core p d hp _ _ _ he hempty =>
      refine ⟨.child p 0 d, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(p, d), hte (Finset.mem_insert_self _ _), rfl⟩),
        Or.inl ⟨?_, Or.inr (Or.inr (Finset.mem_insert_self _ _))⟩⟩
      rintro (h | h)
      · exact hempty h
      · exact h.elim (live_unobstructed B I hs p hp) he
  | ni p d hm =>
      have hp := (hs.entries p d hm).1
      exact ⟨p, Finset.mem_union_left _ (hsn hp),
        Or.inr ⟨live_unobstructed B I hs p hp, promoted_obstructed B I hs p hp⟩⟩

noncomputable def progress (positions : Finset (PromotionBranch D)) (s : ModelGuidedSlots D) : Nat :=
  (positions.filter (Observed s)).card + (positions.filter (Obstructed s)).card

theorem progress_le (positions : Finset (PromotionBranch D)) (s : ModelGuidedSlots D) :
    progress positions s ≤ 2 * positions.card := by
  have ho := Finset.card_filter_le positions (Observed s)
  have hb := Finset.card_filter_le positions (Obstructed s)
  dsimp [progress]
  omega

theorem step_progress_lt {original : Finset D} {s t : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (ht : Step B I original s t)
    (nodes : Finset (PromotionBranch D)) (slots : Finset (PromotionBranch D × D))
    (hsn : s.nodes ⊆ nodes) (htn : t.nodes ⊆ nodes) (hte : t.coreSlots ⊆ slots) :
    progress (probeUniverse nodes slots) s < progress (probeUniverse nodes slots) t := by
  let U := probeUniverse nodes slots
  have ho : U.filter (Observed s) ⊆ U.filter (Observed t) := by
    intro p hp
    obtain ⟨hp, hs0⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨hp, step_observed_mono B I hs ht p hs0⟩
  have hb : U.filter (Obstructed s) ⊆ U.filter (Obstructed t) := by
    intro p hp
    obtain ⟨hp, hs0⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨hp, step_obstructed_mono B I hs ht p hs0⟩
  have ho_le := Finset.card_le_card ho
  have hb_le := Finset.card_le_card hb
  obtain ⟨p, hp, hnew⟩ := step_strict_position B I hs ht nodes slots hsn htn hte
  rcases hnew with ⟨hno, hyes⟩ | ⟨hno, hyes⟩
  · have hlt : (U.filter (Observed s)).card < (U.filter (Observed t)).card := by
      apply Finset.card_lt_card
      refine ssubset_iff_subset_ne.2 ⟨ho, ?_⟩
      intro heq
      have hm : p ∈ U.filter (Observed t) := Finset.mem_filter.2 ⟨hp, hyes⟩
      rw [← heq] at hm
      exact hno (Finset.mem_filter.1 hm).2
    exact Nat.add_lt_add_of_lt_of_le hlt hb_le
  · have hlt : (U.filter (Obstructed s)).card < (U.filter (Obstructed t)).card := by
      apply Finset.card_lt_card
      refine ssubset_iff_subset_ne.2 ⟨hb, ?_⟩
      intro heq
      have hm : p ∈ U.filter (Obstructed t) := Finset.mem_filter.2 ⟨hp, hyes⟩
      rw [← heq] at hm
      exact hno (Finset.mem_filter.1 hm).2
    exact Nat.add_lt_add_of_le_of_lt ho_le hlt

/-- Every semantic model admits a finite reachable saturated forest.
The maximum is taken over a proved finite set of reachable states; the
strict progress theorem rules out an applicable operation at that maximum. -/
theorem exists_quiescent (hI : SRIQ.models I B) (original : Finset D) :
    ∃ s, Run B I original s ∧ Quiescent B I original s := by
  obtain ⟨roots, nodes, slots, hU⟩ := exists_run_universe B I hI original
  let score := progress (probeUniverse nodes slots)
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image {s | Run B I original s} score
    (finite_reachable_states B I hI original) ⟨initial original, Run.initial⟩
  refine ⟨s, hs, fun t ht => ?_⟩
  have hrun : Run B I original t := Run.step hs ht
  have hlt := step_progress_lt B I (run_wellFormed B I hs) ht nodes slots
    (hU s hs).2.1 (hU t hrun).2.1 (hU t hrun).2.2
  exact (Nat.not_lt_of_ge (hmax t hrun)) hlt

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.step_progress_lt
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.exists_quiescent
