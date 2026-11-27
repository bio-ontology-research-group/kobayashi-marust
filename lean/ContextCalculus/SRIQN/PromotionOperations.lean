import ContextCalculus.SRIQN.PromotionTrace

/-!
# Composite nominal-introduction operations

The only new tree-to-core return produced by NI is the promoted node's
parent edge, when that parent is a tree node. Deleting its subtree and
redirecting other root children can remove arbitrary returns. This module
embeds that entire update into the bounded promotion trace, including when
the inherited parent itself is removed by a subsequent deletion.

This is an operation-level projection, not a formalisation of the Python
forest, its witness-slot bookkeeping, saturation, or certificate extraction.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (typeOf labelOf)

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)
  (treeLabel : D → D → Finset (RoleT Role))

omit [DecidableEq CName] [DecidableEq Role] in
/-- Counting with a witness label is sound for model counting when the
witness label is contained in the model label. The converse is unnecessary:
the trace may retain returns that the concrete NI scheduler never selects. -/
theorem countedEdge_of_witness {x y : D} {L : Finset (RoleT Role)}
    (hL : L ⊆ labelOf I x y) (h : Counted B (typeOf I x) L (typeOf I y)) :
    CountedEdge B I x y := by
  obtain ⟨a, k, R, b, hc, ha, hR, hb⟩ := h
  exact ⟨a, k, R, b, hc, ha, hL hR, hb⟩

/-- A promoted anchor has a core parent, so creates no tree return. A
promoted child may leave one counted return at its surviving tree parent. -/
noncomputable def inheritedPromotionReturn : PromotionBranch D → List (PromotionBranch D × D)
  | .anchor .. => []
  | .child p _ y => by
      classical
      exact if CountedEdge B I y p.tip then [(p, y)] else []

variable [DecidableEq D]

omit [DecidableEq CName] [DecidableEq Role] in
/-- NI followed by all subtree/root-child deletion is a valid trace update.
The resulting list can be any sublist in the membership sense, accounting
also for iteration order, duplicated observations, and deletion of the newly
inherited return. It does not assume a bound on promotion depth. -/
theorem promotionRun_nominalIntroduction {original : Finset D} {s : PromotionState D}
    (hrun : PromotionRun B I treeLabel original s)
    (p : PromotionBranch D) (d : D) (hm : (p, d) ∈ s.returns)
    (returns : List (PromotionBranch D × D))
    (hreturns : ∀ e ∈ returns, e ∈ inheritedPromotionReturn B I p ++ s.returns) :
    PromotionRun B I treeLabel original ⟨insert p.tip s.roots, returns⟩ := by
  classical
  cases p with
  | anchor r slot y =>
      have hp := hrun.step (.promote s (.anchor r slot y) d hm)
      apply hp.step (.prune _ returns ?_)
      simpa only [inheritedPromotionReturn, List.nil_append] using hreturns
  | child p slot y =>
      by_cases hc : CountedEdge B I y p.tip
      · have hp := hrun.step (.redirect s p slot y d hm hc)
        apply hp.step (.prune _ returns ?_)
        simpa only [inheritedPromotionReturn, if_pos hc, List.singleton_append] using hreturns
      · have hp := hrun.step (.promote s (.child p slot y) d hm)
        apply hp.step (.prune _ returns ?_)
        simpa only [inheritedPromotionReturn, if_neg hc, List.nil_append] using hreturns

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.countedEdge_of_witness
#print axioms ContextCalculus.SRIQN.promotionRun_nominalIntroduction
