import ContextCalculus.SRIQN.ModelGuidedRun
import ContextCalculus.SRIQN.C2a

/-!
# Local semantic stars at quiescence

Quiescence covers every fixed model witness, at roots and at unblocked
tree nodes. The resulting finite neighbour sets satisfy all local clauses,
including upper bounds, by their injective inclusion in the original
model. `starOK_of_sub` is reused from C2a, but has no C2a hypothesis.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (wit labelOf typeOf StarOK entry)
open Classical

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

noncomputable def coreTargets (s : ModelGuidedSlots D) (p : PromotionBranch D) : Finset D :=
  (s.coreSlots.filter fun e => e.1 = p).image Prod.snd

theorem mem_coreTargets {s : ModelGuidedSlots D} {p : PromotionBranch D} {d : D} :
    d ∈ s.coreTargets p ↔ (p, d) ∈ s.coreSlots := by
  simp [coreTargets, Prod.exists]

noncomputable def childTargets (s : ModelGuidedSlots D) (p : PromotionBranch D) : Finset D :=
  (wit B I p.tip).toFinset.filter fun y => PromotionBranch.child p 0 y ∈ s.nodes

noncomputable def treeNeighbours (s : ModelGuidedSlots D) (p : PromotionBranch D) : Finset D :=
  insert p.parentImage (s.coreTargets p ∪ childTargets B I s p)

noncomputable def rootChildren (s : ModelGuidedSlots D) (r : D) : Finset D :=
  (wit B I r).toFinset.filter fun y => PromotionBranch.anchor r 0 y ∈ s.nodes

noncomputable def rootNeighbours (s : ModelGuidedSlots D) (r : D) : Finset D :=
  s.roots ∪ rootChildren B I s r

theorem quiescent_tree_witnesses {original : Finset D} {s : ModelGuidedSlots D}
    (hq : Quiescent B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (hu : p.Unblocked I (labelOf I)) {y : D} (hy : y ∈ wit B I p.tip) :
    y ∈ treeNeighbours B I s p := by
  by_cases hparent : y = p.parentImage
  · exact Finset.mem_insert.2 (Or.inl hparent)
  apply Finset.mem_insert.2 ∘ Or.inr
  by_cases he : (p, y) ∈ s.coreSlots
  · exact Finset.mem_union_left _ (mem_coreTargets.2 he)
  by_cases hc : PromotionBranch.child p 0 y ∈ s.nodes
  · exact Finset.mem_union_right _ (by simp [childTargets, hy, hc])
  by_cases ho : y ∈ original
  · exact (hq _ (.core s p y hp hu ⟨hy, hparent⟩ ho he hc)).elim
  · exact (hq _ (.child s p y hp hu ⟨hy, hparent⟩ ho he hc)).elim

theorem quiescent_root_witnesses {original : Finset D} {s : ModelGuidedSlots D}
    (hq : Quiescent B I original s) (r : D) (hr : r ∈ s.roots)
    {y : D} (hy : y ∈ wit B I r) : y ∈ rootNeighbours B I s r := by
  by_cases hyr : y ∈ s.roots
  · exact Finset.mem_union_left _ hyr
  by_cases hc : PromotionBranch.anchor r 0 y ∈ s.nodes
  · exact Finset.mem_union_right _ (by simp [rootChildren, hy, hc])
  · exact (hq _ (.root s r y hr hy hyr hc)).elim

/-- All lower and upper local constraints hold on actual surviving
neighbours of an unblocked node, without assuming a forest certificate. -/
theorem quiescent_tree_star (hI : SRIQ.models I B)
    {original : Finset D} {s : ModelGuidedSlots D} (hq : Quiescent B I original s)
    (p : PromotionBranch D) (hp : p ∈ s.nodes) (hu : p.Unblocked I (labelOf I)) :
    StarOK B (typeOf I p.tip) ((treeNeighbours B I s p).toList.map (entry I p.tip)) := by
  apply starOK_of_sub I hI p.tip _ (Finset.nodup_toList _) (labelOf I p.tip)
  · intro y _; exact Finset.Subset.refl _
  · intro y _; exact upClosed_labelOf I hI _ _
  · intro q _ _ y hy hR
    exact ⟨Finset.mem_toList.2 (quiescent_tree_witnesses B I hq p hp hu hy),
      (SRIQ.mem_labelOf I).2 hR⟩

theorem quiescent_root_star (hI : SRIQ.models I B)
    {original : Finset D} {s : ModelGuidedSlots D} (hq : Quiescent B I original s)
    (r : D) (hr : r ∈ s.roots) :
    StarOK B (typeOf I r) ((rootNeighbours B I s r).toList.map (entry I r)) := by
  apply starOK_of_sub I hI r _ (Finset.nodup_toList _) (labelOf I r)
  · intro y _; exact Finset.Subset.refl _
  · intro y _; exact upClosed_labelOf I hI _ _
  · intro q _ _ y hy hR
    exact ⟨Finset.mem_toList.2 (quiescent_root_witnesses B I hq r hr hy),
      (SRIQ.mem_labelOf I).2 hR⟩

/-- The finset star does not conceal duplicate model neighbours across
parent, core, and child positions: the forest invariant separates them. -/
theorem tree_neighbour_separation {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) :
    p.parentImage ∉ s.coreTargets p ∧ p.parentImage ∉ childTargets B I s p ∧
      Disjoint (s.coreTargets p) (childTargets B I s p) := by
  refine ⟨?_, ?_, Finset.disjoint_left.2 ?_⟩
  · intro h
    exact (hs.entries p _ (mem_coreTargets.1 h)).2.2.2.2 rfl
  · intro h
    have hn := (Finset.mem_filter.1 h).2
    exact (hs.parents _ hn).2.2.2 rfl
  · intro y hc hk
    exact hs.separate p y (mem_coreTargets.1 hc) 0 (Finset.mem_filter.1 hk).2

theorem root_neighbour_separation {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (r : D) :
    Disjoint s.roots (rootChildren B I s r) := by
  refine Finset.disjoint_left.2 ?_
  intro y hy hc
  exact (hs.parents _ (Finset.mem_filter.1 hc).2).2 hy

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.quiescent_tree_star
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.quiescent_root_star
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.tree_neighbour_separation
