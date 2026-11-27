import ContextCalculus.SRIQN.ModelGuidedRun

/-!
# A fixed finite universe for every model-guided forest run

Promotion paths bound the possible root images. Pairwise blocking bounds
tree depth, and every node uses one of the model's fixed finite witness
lists. Consequently all states reachable from the original roots belong
to one finite set, even when the semantic model is infinite. Finiteness
of the state space alone does not prove termination: a progress argument
excluding cycles remains necessary.
-/
namespace ContextCalculus.SRIQN.ModelGuidedSlots
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (wit labelOf)
open Classical

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

theorem wellFormed_node_depth {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (p : PromotionBranch D) (hp : p ∈ s.nodes) :
    p.depth ≤ promotionDepth (CName := CName) (Role := Role) + 1 := by
  cases p with
  | anchor => simp [PromotionBranch.depth]
  | child p slot y =>
      exact Nat.add_le_add_right (p.unblocked_depth I (labelOf I) (hs.parents _ hp).2.1) 1

noncomputable def branchUniverse (roots : Finset D) : Nat → Finset (PromotionBranch D)
  | 0 => ∅
  | n + 1 =>
      (roots.biUnion fun r => (wit B I r).toFinset.image (fun y => .anchor r 0 y)) ∪
        ((branchUniverse roots n).biUnion fun p =>
          (wit B I p.tip).toFinset.image (fun y => .child p 0 y))

theorem mem_branchUniverse {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (roots : Finset D) (hr : s.roots ⊆ roots)
    (n : Nat) (p : PromotionBranch D) (hp : p ∈ s.nodes) (hn : p.depth ≤ n) :
    p ∈ branchUniverse B I roots n := by
  induction n generalizing p with
  | zero => have := p.depth_pos; omega
  | succ n ih =>
      have hz := hs.canonical p hp
      cases p with
      | anchor r slot y =>
          simp only [PromotionBranch.slot] at hz
          subst slot
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.2 ⟨r, hr (hs.rooted _ hp),
            Finset.mem_image.2 ⟨y, List.mem_toFinset.2 (hs.parents _ hp).1, rfl⟩⟩
      | child p slot y =>
          simp only [PromotionBranch.slot] at hz
          subst slot
          have hpar := hs.parents _ hp
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.2 ⟨p, ih p hpar.1 (Nat.le_of_succ_le_succ hn),
            Finset.mem_image.2 ⟨y, List.mem_toFinset.2 hpar.2.2.1, rfl⟩⟩

noncomputable def slotUniverse (nodes : Finset (PromotionBranch D)) :
    Finset (PromotionBranch D × D) :=
  nodes.biUnion fun p => (wit B I p.tip).toFinset.image fun y => (p, y)

theorem coreSlots_subset_slotUniverse {original : Finset D} {s : ModelGuidedSlots D}
    (hs : WellFormed B I original s) (nodes : Finset (PromotionBranch D))
    (hn : s.nodes ⊆ nodes) : s.coreSlots ⊆ slotUniverse B I nodes := by
  rintro ⟨p, d⟩ hm
  have hv := hs.entries p d hm
  exact Finset.mem_biUnion.2 ⟨p, hn hv.1,
    Finset.mem_image.2 ⟨d, List.mem_toFinset.2 hv.2.2.2.1, rfl⟩⟩

/-- All future runs use these same finite sets; they are selected from
the original model once, not chosen separately for each finite run. -/
theorem exists_run_universe (hI : SRIQ.models I B) (original : Finset D) :
    ∃ roots : Finset D, ∃ nodes : Finset (PromotionBranch D),
      ∃ slots : Finset (PromotionBranch D × D),
        ∀ s, Run B I original s → s.roots ⊆ roots ∧ s.nodes ⊆ nodes ∧ s.coreSlots ⊆ slots := by
  let depth := promotionDepth (CName := CName) (Role := Role)
  let roots := promotionEnvelope B I hI original depth
  let nodes := branchUniverse B I roots (depth + 1)
  refine ⟨roots, nodes, slotUniverse B I nodes, ?_⟩
  intro s hs
  have hw := run_wellFormed B I hs
  have hr : s.roots ⊆ roots := by
    intro x hx
    exact (mem_promotionEnvelope B I hI original depth x).2
      (promotionRun_depth B I (labelOf I) (run_projection B I hs) x hx)
  have hn : s.nodes ⊆ nodes := fun p hp =>
    mem_branchUniverse B I hw roots hr (depth + 1) p hp (wellFormed_node_depth B I hw p hp)
  exact ⟨hr, hn, coreSlots_subset_slotUniverse B I hw nodes hn⟩

/-- A finite set contains every reachable concrete forest state. This is
one prerequisite for termination, not a termination theorem by itself. -/
theorem finite_reachable_states (hI : SRIQ.models I B) (original : Finset D) :
    Set.Finite {s | Run B I original s} := by
  obtain ⟨rs, ns, es, hU⟩ := exists_run_universe B I hI original
  let all : Finset (ModelGuidedSlots D) := rs.powerset.biUnion fun roots =>
    ns.powerset.biUnion fun nodes => es.powerset.image fun slots => ⟨roots, nodes, slots⟩
  apply all.finite_toSet.subset
  intro s hs
  obtain ⟨hr, hn, he⟩ := hU s hs
  exact Finset.mem_biUnion.2 ⟨s.roots, Finset.mem_powerset.2 hr,
    Finset.mem_biUnion.2 ⟨s.nodes, Finset.mem_powerset.2 hn,
      Finset.mem_image.2 ⟨s.coreSlots, Finset.mem_powerset.2 he, by cases s; rfl⟩⟩⟩

end ContextCalculus.SRIQN.ModelGuidedSlots

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.wellFormed_node_depth
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.exists_run_universe
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.finite_reachable_states
