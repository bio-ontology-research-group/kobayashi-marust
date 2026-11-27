import ContextCalculus.SRIQN.ModelGuidedStars

/-!
Structural records and representatives of blocked nodes. A copied model
image may already belong to the promoted core; its record still uses its
actual tree parent. Blocking changes the chosen support, not this record.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (labelOf typeOf)
open Classical
variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

noncomputable def branchRec (s : ModelGuidedSlots D) (p : PromotionBranch D)
    (hr : p.root ∈ s.roots) : RecN CName Role {d // d ∈ s.roots} :=
  match p with
  | .anchor r _ y => (typeOf I y, .inr (⟨r, hr⟩, labelOf I y r))
  | .child q _ y => (typeOf I y, .inl (labelOf I y q.tip, typeOf I q.tip))

@[simp] theorem branchRec_type (s : ModelGuidedSlots D) (p : PromotionBranch D)
    (hr : p.root ∈ s.roots) : (branchRec I s p hr).1 = typeOf I p.tip := by
  cases p <;> rfl

@[simp] theorem branchRec_parent (s : ModelGuidedSlots D) (p : PromotionBranch D)
    (hr : p.root ∈ s.roots) :
    parentE (fun d : {d // d ∈ s.roots} => typeOf I d.val) (branchRec I s p hr).2 =
      (labelOf I p.tip p.parentImage, typeOf I p.parentImage) := by
  cases p <;> rfl

/-- Every pattern on an unblocked live branch has a live unblocked
structural record, including when the semantic parent image is a root. -/
theorem pattern_representative {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (hu : p.Unblocked I (labelOf I)) (t : PromotionPattern CName Role)
    (ht : t ∈ p.patterns I (labelOf I)) :
    ∃ q, ∃ hq : q ∈ s.nodes, q.Unblocked I (labelOf I) ∧
      branchRec I s q (hs.rooted q hq) = (t.1, .inl t.2) := by
  induction p with
  | anchor => simp [PromotionBranch.patterns] at ht
  | child p slot y ih =>
      rcases List.mem_cons.1 ht with ht | ht
      · subst t
        exact ⟨.child p slot y, hp, hu, rfl⟩
      · exact ih (hs.parents _ hp).1 (hs.parents _ hp).2.1 ht

/-- A blocked leaf shares its record with an unblocked live ancestor.
Anchors cannot be blocked, and well-formedness gives an unblocked parent. -/
theorem record_representative {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes) :
    ∃ q, ∃ hq : q ∈ s.nodes, q.Unblocked I (labelOf I) ∧
      branchRec I s q (hs.rooted q hq) = branchRec I s p (hs.rooted p hp) := by
  by_cases hu : p.Unblocked I (labelOf I)
  · exact ⟨p, hp, hu, rfl⟩
  cases p with
  | anchor => exact (hu (by simp [PromotionBranch.Unblocked, PromotionBranch.patterns])).elim
  | child p slot y =>
      have hv := hs.parents _ hp
      have hm : (typeOf I y, labelOf I y p.tip, typeOf I p.tip) ∈
          p.patterns I (labelOf I) := by
        by_contra hn
        exact hu (List.nodup_cons.2 ⟨hn, hv.2.1⟩)
      exact pattern_representative B I hs p hv.1 hv.2.1 _ hm

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.record_representative
