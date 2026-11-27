import ContextCalculus.SRIQN.ModelGuidedSlots

/-!
# Semantic and structural invariants of model-guided slots

All live nodes carry original model images and witness neighbours. A tree
slot never duplicates the parent image, and a core slot never duplicates a
child slot. Original roots cannot occur as tree images, preserving nominal
identities. Promotion removes actual subtrees, rather than assuming that
some suitably closed survivor set exists.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (wit labelOf)
open Classical

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

/-- A witness not already supplied by the parent entry. -/
def WitnessSlot (p : PromotionBranch D) (y : D) : Prop :=
  y ∈ wit B I p.tip ∧ y ≠ p.parentImage

structure WellFormed (original : Finset D) (s : ModelGuidedSlots D) : Prop where
  original_roots : original ⊆ s.roots
  rooted : ∀ p ∈ s.nodes, p.root ∈ s.roots
  noOriginal : ∀ p ∈ s.nodes, p.tip ∉ original
  canonical : ∀ p ∈ s.nodes, p.slot = 0
  parents : ∀ p ∈ s.nodes, match p with
    | .anchor r _ y => y ∈ wit B I r ∧ y ∉ s.roots
    | .child q _ y => q ∈ s.nodes ∧ q.Unblocked I (labelOf I) ∧ WitnessSlot B I q y
  entries : ∀ p d, (p, d) ∈ s.coreSlots →
    p ∈ s.nodes ∧ d ∈ s.roots ∧ p.Unblocked I (labelOf I) ∧ WitnessSlot B I p d
  separate : ∀ p d, (p, d) ∈ s.coreSlots →
    ∀ slot, PromotionBranch.child p slot d ∉ s.nodes

theorem wellFormed_initial (original : Finset D) :
    WellFormed B I original (initial original) := by
  refine ⟨Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initial]

theorem survivor_parent {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) {p q : PromotionBranch D} {slot : Nat} {y : D}
    (hq : PromotionBranch.child q slot y ∈ s.survivors p) : q ∈ s.survivors p := by
  obtain ⟨hq, hn, ha⟩ := mem_survivors.1 hq
  refine mem_survivors.2 ⟨(hs.parents _ hq).1, ?_, ha⟩
  intro hp
  exact hn (List.mem_cons_of_mem _ hp)

/-- NI preserves the actual forest and witness invariants, including
parent closure when root-child redirection deletes an additional subtree. -/
theorem wellFormed_promote {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (d : D)
    (hm : (p, d) ∈ s.coreSlots) : WellFormed B I original (s.promote p) := by
  have hp := (hs.entries p d hm).1
  have hsub : s.survivors p ⊆ s.nodes := fun _ h => (mem_survivors.1 h).1
  have hroot : s.roots ⊆ (s.promote p).roots := Finset.subset_insert _ _
  have hnew : p.tip ∈ (s.promote p).roots := Finset.mem_insert_self _ _
  refine ⟨fun _ h => hroot (hs.original_roots h),
    fun q h => hroot (hs.rooted q (hsub h)),
    fun q h => hs.noOriginal q (hsub h),
    fun q h => hs.canonical q (hsub h), ?_, ?_, ?_⟩
  · intro q hq
    have hq0 := hsub hq
    cases q with
    | anchor r slot y =>
        refine ⟨(hs.parents _ hq0).1, ?_⟩
        intro hy
        rcases Finset.mem_insert.1 hy with hy | hy
        · exact (mem_survivors.1 hq).2.2 hy
        · exact (hs.parents _ hq0).2 hy
    | child q slot y =>
        exact ⟨survivor_parent B I hs hq, (hs.parents _ hq0).2⟩
  · intro q e he
    have hold : (q, e) ∈ s.coreSlots → q ∈ s.survivors p →
        q ∈ (s.promote p).nodes ∧ e ∈ (s.promote p).roots ∧
          q.Unblocked I (labelOf I) ∧ WitnessSlot B I q e := by
      intro he hq
      have hv := hs.entries q e he
      exact ⟨hq, hroot hv.2.1, hv.2.2⟩
    cases p with
    | anchor r slot y =>
        simp only [promote, PromotionBranch.parent, Finset.mem_filter] at he
        exact hold he.1 he.2
    | child t slot y =>
        simp only [promote, PromotionBranch.parent, PromotionBranch.tip] at he
        split_ifs at he with ht
        · rcases Finset.mem_insert.1 he with he | he
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            exact ⟨ht, hnew, (hs.parents _ hp).2⟩
          · exact hold (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2
        · exact hold (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2
  · intro q e he slot hchild
    have hold : (q, e) ∈ s.coreSlots → False :=
      fun he => hs.separate q e he slot (hsub hchild)
    cases p with
    | anchor r pslot y =>
        simp only [promote, PromotionBranch.parent, Finset.mem_filter] at he
        exact hold he.1
    | child t pslot y =>
        simp only [promote, PromotionBranch.parent, PromotionBranch.tip] at he
        split_ifs at he with ht
        · rcases Finset.mem_insert.1 he with he | he
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            have hp0 := hs.canonical _ hp
            have hc0 := hs.canonical _ (hsub hchild)
            simp only [PromotionBranch.slot] at hp0 hc0
            subst pslot
            subst slot
            exact promoted_not_surviving s _ hchild
          · exact hold (Finset.mem_filter.1 he).1
        · exact hold (Finset.mem_filter.1 he).1

theorem wellFormed_expandRoot {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (r y : D) (hr : r ∈ s.roots)
    (hy : y ∈ wit B I r) (hn : y ∉ s.roots) :
    WellFormed B I original (s.expandRoot r y) := by
  have hsub : s.nodes ⊆ (s.expandRoot r y).nodes := Finset.subset_insert _ _
  refine ⟨hs.original_roots, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hr
    · exact hs.rooted p hp
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact fun h => hn (hs.original_roots h)
    · exact hs.noOriginal p hp
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rfl
    · exact hs.canonical p hp
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨hy, hn⟩
    · cases p with
      | anchor => exact hs.parents _ hp
      | child => exact ⟨hsub (hs.parents _ hp).1, (hs.parents _ hp).2⟩
  · intro p d he
    exact ⟨hsub (hs.entries p d he).1, (hs.entries p d he).2⟩
  · intro p d he slot hn
    rcases Finset.mem_insert.1 hn with h | h
    · cases h
    · exact hs.separate p d he slot h

theorem wellFormed_expandChild {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (y : D)
    (hp : p ∈ s.nodes) (hu : p.Unblocked I (labelOf I)) (hw : WitnessSlot B I p y)
    (ho : y ∉ original) (he : (p, y) ∉ s.coreSlots) :
    WellFormed B I original (s.expandChild p y) := by
  have hsub : s.nodes ⊆ (s.expandChild p y).nodes := Finset.subset_insert _ _
  refine ⟨hs.original_roots, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hs.rooted p hp
    · exact hs.rooted q hq
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ho
    · exact hs.noOriginal q hq
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · rfl
    · exact hs.canonical q hq
  · intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨hsub hp, hu, hw⟩
    · cases q with
      | anchor => exact hs.parents _ hq
      | child => exact ⟨hsub (hs.parents _ hq).1, (hs.parents _ hq).2⟩
  · intro q d he
    exact ⟨hsub (hs.entries q d he).1, (hs.entries q d he).2⟩
  · intro q d hqd slot hn
    rcases Finset.mem_insert.1 hn with h | h
    · obtain ⟨rfl, rfl, rfl⟩ := PromotionBranch.child.inj h
      exact he hqd
    · exact hs.separate q d hqd slot h

theorem wellFormed_expandCore {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (d : D)
    (hp : p ∈ s.nodes) (hu : p.Unblocked I (labelOf I)) (hw : WitnessSlot B I p d)
    (hd : d ∈ original) (hchild : PromotionBranch.child p 0 d ∉ s.nodes) :
    WellFormed B I original (s.expandCore p d) := by
  refine ⟨hs.original_roots, hs.rooted, hs.noOriginal, hs.canonical, hs.parents, ?_, ?_⟩
  · intro q e he
    rcases Finset.mem_insert.1 he with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hp, hs.original_roots hd, hu, hw⟩
    · exact hs.entries q e he
  · intro q e he slot hn
    rcases Finset.mem_insert.1 he with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hz := hs.canonical _ hn
      simp only [PromotionBranch.slot] at hz
      subst slot
      exact hchild hn
    · exact hs.separate q e he slot hn

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.wellFormed_promote
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.wellFormed_expandRoot
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.wellFormed_expandChild
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.wellFormed_expandCore
