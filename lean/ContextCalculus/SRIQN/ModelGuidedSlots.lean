import ContextCalculus.SRIQN.PromotionOperations

/-!
# Model-guided witness slots and their return-trace projection

Nodes copy elements of an arbitrary semantic model. A slot is identified
by its witness image, so distinct slots at one centre remain distinct model
neighbours. The parent image is excluded from child/core slots because it
already supplies the parent neighbour. Full model labels are used; no
minimal-label assumption or finite interpretation domain is required.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp)
open ContextCalculus.SRIQ (wit labelOf typeOf)
open Classical

namespace PromotionBranch
variable {D : Type}

def parent : PromotionBranch D → Option (PromotionBranch D)
  | .anchor .. => none
  | .child p _ _ => some p

def parentImage : PromotionBranch D → D
  | .anchor r _ _ => r
  | .child p _ _ => p.tip

def slot : PromotionBranch D → Nat
  | .anchor _ s _ | .child _ s _ => s

def anchorImage : PromotionBranch D → D
  | .anchor _ _ y => y
  | .child p _ _ => p.anchorImage

/-- Includes the node itself and all its tree ancestors. -/
def lineage : PromotionBranch D → List (PromotionBranch D)
  | p@(.anchor ..) => [p]
  | q@(.child p ..) => q :: p.lineage

theorem mem_lineage_self (p : PromotionBranch D) : p ∈ p.lineage := by
  cases p <;> exact List.mem_cons_self

end PromotionBranch

/-- A finite partial forest. Root-to-core slots are implicit: a root
witness already in `roots` is supplied directly by the core. -/
structure ModelGuidedSlots (D : Type) where
  roots : Finset D
  nodes : Finset (PromotionBranch D)
  coreSlots : Finset (PromotionBranch D × D)

namespace ModelGuidedSlots
variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)

noncomputable def initial (original : Finset D) : ModelGuidedSlots D :=
  ⟨original, ∅, ∅⟩

noncomputable def projection (s : ModelGuidedSlots D) : PromotionState D :=
  ⟨s.roots, (s.coreSlots.filter fun e => CountedEdge B I e.2 e.1.tip).toList⟩

theorem mem_projection {s : ModelGuidedSlots D} {p : PromotionBranch D} {d : D} :
    (p, d) ∈ (projection B I s).returns ↔
      (p, d) ∈ s.coreSlots ∧ CountedEdge B I d p.tip := by
  simp [projection]

noncomputable def expandRoot (s : ModelGuidedSlots D) (r y : D) : ModelGuidedSlots D :=
  { s with nodes := insert (.anchor r 0 y) s.nodes }

noncomputable def expandChild (s : ModelGuidedSlots D) (p : PromotionBranch D) (y : D) :
    ModelGuidedSlots D := { s with nodes := insert (.child p 0 y) s.nodes }

noncomputable def expandCore (s : ModelGuidedSlots D) (p : PromotionBranch D) (d : D) :
    ModelGuidedSlots D := { s with coreSlots := insert (p, d) s.coreSlots }

/-- NI deletes the selected subtree and every root-child subtree whose
first image is the promoted element. The latter redirects root slots. -/
noncomputable def survivors (s : ModelGuidedSlots D) (p : PromotionBranch D) :
    Finset (PromotionBranch D) :=
  s.nodes.filter fun q => p ∉ q.lineage ∧ q.anchorImage ≠ p.tip

/-- The exact update, including deletion of the inherited tree parent. -/
noncomputable def promote (s : ModelGuidedSlots D) (p : PromotionBranch D) : ModelGuidedSlots D :=
  let ns := s.survivors p
  let es := s.coreSlots.filter fun e => e.1 ∈ ns
  ⟨insert p.tip s.roots, ns,
    match p.parent with
    | none => es
    | some q => if q ∈ ns then insert (q, p.tip) es else es⟩

theorem mem_survivors {s : ModelGuidedSlots D} {p q : PromotionBranch D} :
    q ∈ s.survivors p ↔ q ∈ s.nodes ∧ p ∉ q.lineage ∧ q.anchorImage ≠ p.tip := by
  simp [survivors, and_assoc]

theorem promoted_not_surviving (s : ModelGuidedSlots D) (p : PromotionBranch D) :
    p ∉ s.survivors p := by
  intro h
  exact (mem_survivors.1 h).2.1 p.mem_lineage_self

theorem promote_projection_subset (s : ModelGuidedSlots D) (p : PromotionBranch D) :
    ∀ e ∈ (projection B I (s.promote p)).returns,
      e ∈ inheritedPromotionReturn B I p ++ (projection B I s).returns := by
  intro e he
  obtain ⟨q, d⟩ := e
  obtain ⟨hm, hc⟩ := (mem_projection B I).1 he
  have old : (q, d) ∈ s.coreSlots →
      (q, d) ∈ inheritedPromotionReturn B I p ++ (projection B I s).returns :=
    fun h => List.mem_append_right _ ((mem_projection B I).2 ⟨h, hc⟩)
  cases p with
  | anchor r slot y =>
      simp only [promote, PromotionBranch.parent, Finset.mem_filter] at hm
      exact old hm.1
  | child t slot y =>
      simp only [promote, PromotionBranch.parent, PromotionBranch.tip] at hm
      split_ifs at hm with ht
      · rcases Finset.mem_insert.1 hm with heq | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact List.mem_append_left _ (by simp [inheritedPromotionReturn, hc])
        · exact old (Finset.mem_filter.1 hm).1
      · exact old (Finset.mem_filter.1 hm).1

/-- The concrete subtree and root-child deletion update projects to the
proved bounded trace; the survivor-subset obligation is discharged here. -/
theorem projection_promote {original : Finset D} {s : ModelGuidedSlots D}
    (hr : PromotionRun B I (labelOf I) original (projection B I s))
    (p : PromotionBranch D) (d : D) (hm : (p, d) ∈ s.coreSlots)
    (hc : CountedEdge B I d p.tip) :
    PromotionRun B I (labelOf I) original (projection B I (s.promote p)) := by
  exact promotionRun_nominalIntroduction B I (labelOf I) hr p d
    ((mem_projection B I).2 ⟨hm, hc⟩) _ (promote_projection_subset B I s p)

theorem projection_expandRoot (s : ModelGuidedSlots D) (r y : D) :
    projection B I (s.expandRoot r y) = projection B I s := rfl

theorem projection_expandChild (s : ModelGuidedSlots D) (p : PromotionBranch D) (y : D) :
    projection B I (s.expandChild p y) = projection B I s := rfl

/-- Exposing an original-root slot either adds a counted return or leaves
the counted projection unchanged. Iteration order is immaterial. -/
theorem projection_expandCore {original : Finset D} {s : ModelGuidedSlots D}
    (hr : PromotionRun B I (labelOf I) original (projection B I s))
    (p : PromotionBranch D) (d : D) (hroot : p.root ∈ s.roots)
    (hd : d ∈ original) (hu : p.Unblocked I (labelOf I)) :
    PromotionRun B I (labelOf I) original (projection B I (s.expandCore p d)) := by
  by_cases hc : CountedEdge B I d p.tip
  · have hr' := hr.step (.expose _ p d hroot hd hu hc)
    apply hr'.step (.prune _ _ ?_)
    rintro ⟨q, e⟩ hm
    obtain ⟨hm, he⟩ := (mem_projection B I).1 hm
    rcases Finset.mem_insert.1 hm with heq | hm
    · exact List.mem_cons.2 (Or.inl heq)
    · exact List.mem_cons_of_mem _ ((mem_projection B I).2 ⟨hm, he⟩)
  · apply hr.step (.prune _ _ ?_)
    rintro ⟨q, e⟩ hm
    obtain ⟨hm, he⟩ := (mem_projection B I).1 hm
    rcases Finset.mem_insert.1 hm with heq | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (hc he).elim
    · exact (mem_projection B I).2 ⟨hm, he⟩

end ModelGuidedSlots
end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.projection_promote
#print axioms ContextCalculus.SRIQN.ModelGuidedSlots.projection_expandCore
