import ContextCalculus.SRIQN.ModelGuidedRecords

/-!
A quiescent reachable model-guided forest yields an actual nominal
realisation. Neighbour lists retain multiplicity after mapping model
images to role/type pairs. No C2a syntactic restriction is assumed.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (labelOf typeOf entry StarOK flipL flipL_labelOf nbrs)
open Classical
variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

noncomputable def liveCore (s : ModelGuidedSlots D) (p : PromotionBranch D) :
    List {d // d ∈ s.roots} :=
  (Finset.univ.filter fun d : {d // d ∈ s.roots} => coreLabel I s p d.val ≠ ∅).toList

noncomputable def childEntries (s : ModelGuidedSlots D) (p : PromotionBranch D) :=
  (childTargets B I s p).toList.map (entry I p.tip)

noncomputable def liveRecords {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) : Set (RecN CName Role {d // d ∈ s.roots}) :=
  {ρ | ∃ p, ∃ hp : p ∈ s.nodes, p.Unblocked I (labelOf I) ∧
    ρ = branchRec I s p (hs.rooted p hp)}

theorem mem_liveCore {s : ModelGuidedSlots D} {p : PromotionBranch D}
    {d : {d // d ∈ s.roots}} : d ∈ liveCore I s p ↔
      (p, d.val) ∈ s.coreSlots ∧ labelOf I p.tip d.val ≠ ∅ := by
  simp only [liveCore, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (p, d.val) ∈ s.coreSlots <;> simp [coreLabel, h]

theorem liveCore_label {s : ModelGuidedSlots D} {p : PromotionBranch D}
    {d : {d // d ∈ s.roots}} (hd : d ∈ liveCore I s p) :
    coreLabel I s p d.val = labelOf I p.tip d.val := by
  simp [coreLabel, (mem_liveCore I).1 hd |>.1]

theorem support_star (hI : SRIQ.models I B)
    {original : Finset D} {s : ModelGuidedSlots D} (hs : WellFormed B I original s)
    (hq : Quiescent B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes)
    (hu : p.Unblocked I (labelOf I)) :
    StarOK B (typeOf I p.tip)
      ((parentE (fun d : {d // d ∈ s.roots} => typeOf I d.val)
        (branchRec I s p (hs.rooted p hp)).2 ::
        cEntries (fun d : {d // d ∈ s.roots} => typeOf I d.val)
          (fun d => coreLabel I s p d.val)) ++ childEntries B I s p) := by
  let E := p.parentImage :: ((liveCore I s p).map Subtype.val ++ (childTargets B I s p).toList)
  have sep := tree_neighbour_separation B I hs p
  have hnd : E.Nodup := by
    apply List.nodup_cons.2
    constructor
    · intro h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨d, hd, heq⟩ := List.mem_map.1 h
        exact sep.1 (heq ▸ mem_coreTargets.2 ((mem_liveCore I).1 hd).1)
      · exact sep.2.1 (Finset.mem_toList.1 h)
    · apply List.nodup_append.2
      refine ⟨(Finset.nodup_toList _).map Subtype.val_injective, Finset.nodup_toList _, ?_⟩
      intro x hx y hy heq
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact Finset.disjoint_left.1 sep.2.2
        (mem_coreTargets.2 ((mem_liveCore I).1 hd).1) (heq ▸ Finset.mem_toList.1 hy)
  have hstar : StarOK B (typeOf I p.tip) (E.map (entry I p.tip)) := by
    apply starOK_of_sub I hI p.tip E hnd (labelOf I p.tip)
    · intro y _; exact Finset.Subset.refl _
    · intro y _; exact upClosed_labelOf I hI _ _
    · intro q _ _ y hy hR
      refine ⟨?_, (SRIQ.mem_labelOf I).2 hR⟩
      have hn := quiescent_tree_witnesses B I hq p hp hu hy
      rcases Finset.mem_insert.1 hn with hn | hn
      · exact List.mem_cons.2 (Or.inl hn)
      · apply List.mem_cons_of_mem
        rcases Finset.mem_union.1 hn with hn | hn
        · have he := mem_coreTargets.1 hn
          let d : {d // d ∈ s.roots} := ⟨y, (hs.entries p y he).2.1⟩
          apply List.mem_append_left
          apply List.mem_map.2
          refine ⟨d, (mem_liveCore I).2 ⟨he, ?_⟩, rfl⟩
          intro hz
          have := (SRIQ.mem_labelOf I).2 hR
          rw [hz] at this
          exact Finset.notMem_empty _ this
        · exact List.mem_append_right _ (Finset.mem_toList.2 hn)
  have hc : cEntries (fun d : {d // d ∈ s.roots} => typeOf I d.val)
      (fun d => coreLabel I s p d.val) =
      ((liveCore I s p).map Subtype.val).map (entry I p.tip) := by
    simp only [cEntries, liveCore, List.map_map]
    apply List.map_congr_left
    intro d hd
    exact Prod.ext (liveCore_label I hd) rfl
  rw [branchRec_parent, hc]
  simpa only [E, childEntries, List.map_cons, List.map_append, List.cons_append, entry] using hstar


theorem liveRecords_selfSupp (hI : SRIQ.models I B)
    {original : Finset D} {s : ModelGuidedSlots D} (hs : WellFormed B I original s)
    (hq : Quiescent B I original s) (N : List CName)
    (hcov : ∀ a ∈ N, ∀ x, I.c a x → x ∈ original) :
    SelfSuppN B N (fun d : {d // d ∈ s.roots} => typeOf I d.val) (liveRecords B I hs) := by
  rintro ρ ⟨p, hp, hu, rfl⟩
  refine ⟨(fun d => coreLabel I s p d.val, childEntries B I s p), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha hax
    exact hs.noOriginal p hp (hcov a ha p.tip ((SRIQ.mem_typeOf I).1 (by simpa only [branchRec_type] using hax)))
  · intro c L heq
    cases p with
    | child => cases heq
    | anchor r slot y =>
        have hcr : c.val = r := by
          have := congrArg (fun z => match z with
            | Sum.inl _ => r
            | Sum.inr t => t.1.val) heq
          exact this.symm
        have hn : (.anchor r slot y, c.val) ∉ s.coreSlots := by
          intro hm
          exact (hs.entries _ _ hm).2.2.2.2 hcr
        simp [coreLabel, hn]
  · intro d
    simpa only [branchRec_type] using quiescent_coreLabel_uncounted B I hq p d.val
  · simpa only [branchRec_type] using support_star B I hI hs hq p hp hu
  · intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    have hchild := (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
    obtain ⟨q, hq, hqu, heq⟩ := record_representative B I hs (.child p 0 y) hchild
    refine ⟨q, hq, hqu, ?_⟩
    rw [heq]
    cases p <;> simp [childRecN, entry, branchRec, flipL_labelOf, PromotionBranch.tip]

noncomputable def rootEntries (s : ModelGuidedSlots D) (r : D) :=
  (rootChildren B I s r).toList.map (entry I r)

theorem root_support_star (hI : SRIQ.models I B)
    {original : Finset D} {s : ModelGuidedSlots D} (hs : WellFormed B I original s)
    (hq : Quiescent B I original s) (r : {d // d ∈ s.roots}) :
    StarOK B (typeOf I r.val)
      (nbrs (fun d : {d // d ∈ s.roots} => typeOf I d.val)
        (fun c d => labelOf I c.val d.val) r ++ rootEntries B I s r.val) := by
  let cs := (Finset.univ.filter fun d : {d // d ∈ s.roots} => labelOf I r.val d.val ≠ ∅).toList
  let E := cs.map Subtype.val ++ (rootChildren B I s r.val).toList
  have hnd : E.Nodup := by
    apply List.nodup_append.2
    refine ⟨(Finset.nodup_toList _).map Subtype.val_injective, Finset.nodup_toList _, ?_⟩
    intro x hx y hy heq
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
    exact Finset.disjoint_left.1 (root_neighbour_separation B I hs r.val)
      d.property (heq ▸ Finset.mem_toList.1 hy)
  have hstar : StarOK B (typeOf I r.val) (E.map (entry I r.val)) := by
    apply starOK_of_sub I hI r.val E hnd (labelOf I r.val)
    · intro y _; exact Finset.Subset.refl _
    · intro y _; exact upClosed_labelOf I hI _ _
    · intro q _ _ y hy hR
      refine ⟨?_, (SRIQ.mem_labelOf I).2 hR⟩
      have hn := quiescent_root_witnesses B I hq r.val r.property hy
      rcases Finset.mem_union.1 hn with hn | hn
      · apply List.mem_append_left
        refine List.mem_map.2 ⟨⟨y, hn⟩, ?_, rfl⟩
        apply Finset.mem_toList.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        intro hz
        have := (SRIQ.mem_labelOf I).2 hR
        rw [hz] at this
        exact Finset.notMem_empty _ this
      · exact List.mem_append_right _ (Finset.mem_toList.2 hn)
  simpa only [E, cs, rootEntries, nbrs, List.map_append, List.map_map, entry] using hstar

/-- Extraction uses an actual reachable state and its quiescence. The
separate termination theorem supplies such a state; this construction
assumes neither C2a nor an independently postulated support table. -/
noncomputable def realisation_of_quiescent {O : Ontology CName Role}
    (hI : models I O) {original : Finset D} {s : ModelGuidedSlots D}
    (hr : Run (basePart O) I original s) (hq : Quiescent (basePart O) I original s)
    (hcov : ∀ a ∈ noms O, ∀ x, I.c a x → x ∈ original) :
    RealisationN (basePart O) (noms O) {d // d ∈ s.roots} where
  ty d := typeOf I d.val
  lab c d := labelOf I c.val d.val
  symm c d := (flipL_labelOf I c.val d.val).symm
  nom a ha := by
    obtain ⟨x, hx⟩ := (models_iff.1 hI).2 a ha
    have hw := run_wellFormed (basePart O) I hr
    let c : {d // d ∈ s.roots} := ⟨x, hw.original_roots
      (hcov a ha x ((hx x).2 rfl))⟩
    refine ⟨c, (SRIQ.mem_typeOf I).2 ((hx x).2 rfl), ?_⟩
    intro d hd
    apply Subtype.ext
    exact (hx d.val).1 ((SRIQ.mem_typeOf I).1 hd)
  kids c := by
    have hw := run_wellFormed (basePart O) I hr
    have hIB := (models_iff.1 hI).1
    refine ⟨rootEntries (basePart O) I s c.val,
      root_support_star (basePart O) I hIB hw hq c, ?_⟩
    intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    have hn := (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
    refine ⟨liveRecords (basePart O) I hw, ?_,
      liveRecords_selfSupp (basePart O) I hIB hw hq (noms O) hcov⟩
    refine ⟨.anchor c.val 0 y, hn, by simp [PromotionBranch.Unblocked, PromotionBranch.patterns], ?_⟩
    simp [anchorRec, entry, branchRec, flipL_labelOf]

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.liveRecords_selfSupp
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.realisation_of_quiescent
