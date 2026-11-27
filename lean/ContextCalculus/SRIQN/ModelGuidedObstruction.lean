import ContextCalculus.SRIQN.ModelGuidedFinite

/-!
# Consumed positions cannot reappear

A position is obstructed when its root-child image has become a root, or
some tree slot on its path has become a core slot. Actual live nodes are
unobstructed. NI makes every removed position obstructed and preserves
all previous obstructions. This supplies the missing persistence argument
behind the finite-position termination proof.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (labelOf)
open Classical

namespace PromotionBranch
variable {D : Type}

theorem lineage_depth_le {p q : PromotionBranch D} (h : p ∈ q.lineage) : p.depth ≤ q.depth := by
  induction q with
  | anchor r slot y =>
      simp only [lineage, List.mem_singleton] at h
      subst p
      exact Nat.le_refl _
  | child q slot y ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_refl _
      · exact (ih h).trans (Nat.le_succ _)

theorem child_not_parent_lineage (p : PromotionBranch D) (slot : Nat) (y : D) :
    PromotionBranch.child p slot y ∉ p.lineage := by
  intro h
  have := lineage_depth_le h
  simp only [depth] at this
  omega
end PromotionBranch

namespace ModelGuidedSlots
variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

def Obstructed (s : ModelGuidedSlots D) : PromotionBranch D → Prop
  | .anchor _ _ y => y ∈ s.roots
  | .child p _ y => Obstructed s p ∨ (p, y) ∈ s.coreSlots

def Observed (s : ModelGuidedSlots D) (p : PromotionBranch D) : Prop :=
  p ∈ s.nodes ∨ Obstructed s p

theorem obstructed_of_anchorImage {s : ModelGuidedSlots D} (p : PromotionBranch D)
    (h : p.anchorImage ∈ s.roots) : Obstructed s p := by
  induction p with
  | anchor => exact h
  | child _ _ _ ih => exact Or.inl (ih h)

theorem obstructed_of_ancestor {s : ModelGuidedSlots D} {p q : PromotionBranch D}
    (hp : Obstructed s p) (hq : p ∈ q.lineage) : Obstructed s q := by
  induction q with
  | anchor r slot y =>
      simp only [PromotionBranch.lineage, List.mem_singleton] at hq
      subst p
      exact hp
  | child q slot y ih =>
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact Or.inl (ih hq)

theorem live_unobstructed {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes) :
    ¬ Obstructed s p := by
  induction p with
  | anchor => exact (hs.parents _ hp).2
  | child p slot y ih =>
      rintro (h | h)
      · exact ih (hs.parents _ hp).1 h
      · exact hs.separate p y h slot hp

theorem obstructed_mono {s t : ModelGuidedSlots D} (hr : s.roots ⊆ t.roots)
    (he : s.coreSlots ⊆ t.coreSlots) (p : PromotionBranch D) :
    Obstructed s p → Obstructed t p := by
  induction p with
  | anchor => exact fun h => hr h
  | child _ _ _ ih => exact Or.imp ih (fun h => he h)

theorem old_entry_survives {s : ModelGuidedSlots D} {p q : PromotionBranch D} {d : D}
    (he : (q, d) ∈ s.coreSlots) (hq : q ∈ s.survivors p) :
    (q, d) ∈ (s.promote p).coreSlots := by
  have hm : (q, d) ∈ s.coreSlots.filter (fun e => e.1 ∈ s.survivors p) :=
    Finset.mem_filter.2 ⟨he, hq⟩
  cases p with
  | anchor => exact hm
  | child =>
      simp only [promote, PromotionBranch.parent]
      split_ifs
      · exact Finset.mem_insert_of_mem hm
      · exact hm

theorem promoted_obstructed {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes) :
    Obstructed (s.promote p) p := by
  cases p with
  | anchor => exact Finset.mem_insert_self _ _
  | child q slot y =>
      by_cases hq : q ∈ s.survivors (.child q slot y)
      · apply Or.inr
        simp [promote, PromotionBranch.parent, PromotionBranch.tip, hq]
      · have hq0 := (hs.parents _ hp).1
        have hne := PromotionBranch.child_not_parent_lineage q slot y
        have heq : q.anchorImage = y := by
          by_contra h
          exact hq (mem_survivors.2 ⟨hq0, hne, h⟩)
        exact Or.inl (obstructed_of_anchorImage q (by
          rw [heq]
          exact Finset.mem_insert_self _ _))

theorem removed_obstructed {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (q : PromotionBranch D) (hq : q ∈ s.nodes) (hn : q ∉ s.survivors p) :
    Obstructed (s.promote p) q := by
  by_cases ha : p ∈ q.lineage
  · exact obstructed_of_ancestor (promoted_obstructed B I hs p hp) ha
  · have heq : q.anchorImage = p.tip := by
      by_contra h
      exact hn (mem_survivors.2 ⟨hq, ha, h⟩)
    exact obstructed_of_anchorImage q (by rw [heq]; exact Finset.mem_insert_self _ _)

theorem promote_obstructed_mono {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (q : PromotionBranch D) : Obstructed s q → Obstructed (s.promote p) q := by
  induction q with
  | anchor => exact Finset.mem_insert_of_mem
  | child q slot y ih =>
      rintro (h | h)
      · exact Or.inl (ih h)
      · by_cases hq : q ∈ s.survivors p
        · exact Or.inr (old_entry_survives h hq)
        · exact Or.inl (removed_obstructed B I hs p hp q (hs.entries q y h).1 hq)

theorem promote_observed_mono {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (q : PromotionBranch D) : Observed s q → Observed (s.promote p) q := by
  rintro (h | h)
  · by_cases hq : q ∈ s.survivors p
    · exact Or.inl hq
    · exact Or.inr (removed_obstructed B I hs p hp q h hq)
  · exact Or.inr (promote_obstructed_mono B I hs p hp q h)

theorem step_obstructed_mono {original : Finset D} {s t : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (ht : Step B I original s t) (p : PromotionBranch D) :
    Obstructed s p → Obstructed t p := by
  cases ht with
  | root r y =>
      exact obstructed_mono (s := s) (t := s.expandRoot r y)
        (Finset.Subset.refl _) (Finset.Subset.refl _) p
  | child q y =>
      exact obstructed_mono (s := s) (t := s.expandChild q y)
        (Finset.Subset.refl _) (Finset.Subset.refl _) p
  | core q d =>
      exact obstructed_mono (s := s) (t := s.expandCore q d)
        (Finset.Subset.refl _) (Finset.subset_insert _ _) p
  | ni q d hm => exact promote_obstructed_mono B I hs q (hs.entries q d hm).1 p

theorem step_observed_mono {original : Finset D} {s t : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (ht : Step B I original s t) (p : PromotionBranch D) :
    Observed s p → Observed t p := by
  have ho := step_obstructed_mono B I hs ht p
  cases ht with
  | root | child => exact Or.imp Finset.mem_insert_of_mem ho
  | core => exact Or.imp id ho
  | ni q d hm => exact promote_observed_mono B I hs q (hs.entries q d hm).1 p

end ModelGuidedSlots
end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.removed_obstructed
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.step_obstructed_mono
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.step_observed_mono
