import ContextCalculus.SRIQN.ModelGuidedInvariant

/-!
# Model-guided expansion and nominal-introduction runs

These are actual updates of finite witness-slot forests. Structural and
semantic invariants, their projection to bounded promotion traces, and
counted-entry exclusion at quiescence are proved. Existence of a quiescent
run and extraction of all record supports remain separate obligations.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (wit labelOf typeOf upperL flipL flipL_labelOf)
open Classical

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

inductive Step (original : Finset D) : ModelGuidedSlots D → ModelGuidedSlots D → Prop
  | root (s) (r y : D) (hr : r ∈ s.roots) (hw : y ∈ wit B I r)
      (hn : y ∉ s.roots) (hempty : PromotionBranch.anchor r 0 y ∉ s.nodes) :
      Step original s (s.expandRoot r y)
  | child (s) (p : PromotionBranch D) (y : D) (hp : p ∈ s.nodes)
      (hu : p.Unblocked I (labelOf I)) (hw : WitnessSlot B I p y) (ho : y ∉ original)
      (he : (p, y) ∉ s.coreSlots) (hempty : PromotionBranch.child p 0 y ∉ s.nodes) :
      Step original s (s.expandChild p y)
  | core (s) (p : PromotionBranch D) (d : D) (hp : p ∈ s.nodes)
      (hu : p.Unblocked I (labelOf I)) (hw : WitnessSlot B I p d) (hd : d ∈ original)
      (he : (p, d) ∉ s.coreSlots) (hempty : PromotionBranch.child p 0 d ∉ s.nodes) :
      Step original s (s.expandCore p d)
  | ni (s) (p : PromotionBranch D) (d : D) (hm : (p, d) ∈ s.coreSlots)
      (hc : CountedEdge B I d p.tip) : Step original s (s.promote p)

inductive Run (original : Finset D) : ModelGuidedSlots D → Prop
  | initial : Run original (initial original)
  | step {s t} : Run original s → Step B I original s t → Run original t

theorem wellFormed_step {original : Finset D} {s t : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (ht : Step B I original s t) :
    WellFormed B I original t := by
  cases ht with
  | root r y hr hw hn => exact wellFormed_expandRoot B I hs r y hr hw hn
  | child p y hp hu hw ho he => exact wellFormed_expandChild B I hs p y hp hu hw ho he
  | core p d hp hu hw hd _ hempty => exact wellFormed_expandCore B I hs p d hp hu hw hd hempty
  | ni p d hm => exact wellFormed_promote B I hs p d hm

theorem run_wellFormed {original : Finset D} {s : ModelGuidedSlots D}
    (hr : Run B I original s) : WellFormed B I original s := by
  induction hr with
  | initial => exact wellFormed_initial B I _
  | step _ ht ih => exact wellFormed_step B I ih ht

/-- Every actual forest update projects to the abstract bounded trace.
The original-root and blocking obligations are derived from forest guards
and the preserved invariant, not supplied as independent run assumptions. -/
theorem run_projection {original : Finset D} {s : ModelGuidedSlots D}
    (hr : Run B I original s) : PromotionRun B I (labelOf I) original (projection B I s) := by
  induction hr with
  | initial => simpa [projection, initial] using (PromotionRun.initial (B := B) (I := I)
      (treeLabel := labelOf I) (original := original))
  | step hrun ht ih =>
      have hs := run_wellFormed B I hrun
      cases ht with
      | root => exact ih
      | child => exact ih
      | core p d hp hu _ hd => exact projection_expandCore B I ih p d (hs.rooted p hp) hd hu
      | ni p d hm hc => exact projection_promote B I ih p d hm hc

theorem run_core_bound (hI : SRIQ.models I B) {original : Finset D} {s : ModelGuidedSlots D}
    (hr : Run B I original s) :
    s.roots.card ≤ promotionBound ((upperL B).map fun q => q.2.1).sum original.card
      (promotionDepth (CName := CName) (Role := Role)) :=
  promotionRun_core_bound B I (labelOf I) hI (run_projection B I hr)

def Quiescent (original : Finset D) (s : ModelGuidedSlots D) : Prop :=
  ∀ t, ¬ Step B I original s t

/-- A core slot retains its full semantic edge label. Missing slots have
the empty label. The same function can later be restricted to the finite
subtype of current roots when forming a `SupportsN` certificate. -/
noncomputable def coreLabel (s : ModelGuidedSlots D) (p : PromotionBranch D) (d : D) :
    Finset (RoleT Role) := if (p, d) ∈ s.coreSlots then labelOf I p.tip d else ∅

theorem quiescent_no_counted {original : Finset D} {s : ModelGuidedSlots D}
    (hq : Quiescent B I original s) (p : PromotionBranch D) (d : D)
    (hm : (p, d) ∈ s.coreSlots) : ¬ CountedEdge B I d p.tip :=
  fun hc => hq _ (.ni s p d hm hc)

/-- The actual `SupportsN.unc` formula follows from no applicable NI rule;
it is not an extra syntactic or model-side exclusion assumption. -/
theorem quiescent_coreLabel_uncounted {original : Finset D} {s : ModelGuidedSlots D}
    (hq : Quiescent B I original s) (p : PromotionBranch D) (d : D) :
    ¬ Counted B (typeOf I d) (flipL (coreLabel I s p d)) (typeOf I p.tip) := by
  by_cases hm : (p, d) ∈ s.coreSlots
  · simpa only [coreLabel, if_pos hm, flipL_labelOf] using quiescent_no_counted B I hq p d hm
  · intro hc
    obtain ⟨a, k, R, b, _, _, hR, _⟩ := hc
    simpa [coreLabel, hm, flipL] using hR

theorem run_preserves_nominals {original : Finset D} {s : ModelGuidedSlots D}
    (hr : Run B I original s) (N : List CName)
    (hcov : ∀ a ∈ N, ∀ x, I.c a x → x ∈ original)
    (p : PromotionBranch D) (hp : p ∈ s.nodes) : ∀ a ∈ N, a ∉ typeOf I p.tip := by
  intro a ha hax
  exact (run_wellFormed B I hr).noOriginal p hp
    (hcov a ha p.tip ((SRIQ.mem_typeOf I).1 hax))

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.run_projection
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.run_core_bound
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.quiescent_coreLabel_uncounted
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.run_preserves_nominals
