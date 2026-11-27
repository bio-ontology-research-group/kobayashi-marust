import ContextCalculus.SRIQN.PromotionEnvelope

/-!
# A derived bound for nominal-introduction return traces

This is the return-edge projection of model-guided expansion and nominal
introduction. Initial returns target original roots, and are exposed only on
unblocked branches. Promoting a branch tip can redirect its parent to that
new root. The redirection consumes one tree edge, so introduction distance
plus remaining branch depth never exceeds the finite pair-pattern bound.

The projection deliberately permits retaining stale returns; actual subtree
deletions are represented by `prune`. Thus its root bound covers a larger
transition system than a witness-slot forest. It does not prove saturation,
termination of all transitions (stuttering is possible), or extraction of a
realisation. It does prove the depth and total-root bounds without assuming
a finite model domain or bounded introduction depth.
-/
namespace ContextCalculus.SRIQN
open ContextCalculus.SRI (Interp RoleT)
open ContextCalculus.SRIQ (typeOf labelOf upperL)

/-- Slots distinguish copies with the same model image. -/
inductive PromotionBranch (D : Type)
  | anchor (root : D) (slot : Nat) (image : D)
  | child (parent : PromotionBranch D) (slot : Nat) (image : D)

namespace PromotionBranch
variable {D : Type}

def tip : PromotionBranch D → D
  | .anchor _ _ x | .child _ _ x => x

def root : PromotionBranch D → D
  | .anchor r _ _ => r
  | .child p _ _ => p.root

def depth : PromotionBranch D → Nat
  | .anchor .. => 1
  | .child p _ _ => p.depth + 1

theorem depth_pos (p : PromotionBranch D) : 0 < p.depth := by
  cases p <;> simp [depth]

end PromotionBranch

abbrev PromotionPattern (CName Role : Type) :=
  Finset CName × Finset (RoleT Role) × Finset CName

variable {CName Role D : Type}
variable [Fintype CName] [DecidableEq CName] [Fintype Role] [DecidableEq Role]
variable (B : SRIQ.Ontology CName Role) (I : Interp D CName Role)
  (treeLabel : D → D → Finset (RoleT Role))

/-- Anchor records have a core identity; the repeated pair patterns begin
only at depth two, exactly as in the pairwise blocking policy. `treeLabel`
may be the model labels or the symmetric witness labels used by the
construction; the combinatorial depth argument works for either. -/
noncomputable def PromotionBranch.patterns : PromotionBranch D → List (PromotionPattern CName Role)
  | .anchor .. => []
  | .child p _ x => (typeOf I x, treeLabel x p.tip, typeOf I p.tip) :: PromotionBranch.patterns p

def PromotionBranch.Unblocked (p : PromotionBranch D) : Prop := (p.patterns I treeLabel).Nodup

def promotionDepth : Nat := Fintype.card (PromotionPattern CName Role) + 1

omit [DecidableEq CName] [DecidableEq Role] [Fintype Role] in
theorem PromotionBranch.depth_eq_patterns (p : PromotionBranch D) :
    p.depth = (p.patterns I treeLabel).length + 1 := by
  induction p with
  | anchor => rfl
  | child p _ _ ih => simp only [depth, patterns, List.length_cons, ih]

omit [DecidableEq CName] [DecidableEq Role] in
/-- The depth bound follows from blocking; it is not a premise of promotion. -/
theorem PromotionBranch.unblocked_depth {p : PromotionBranch D} (h : p.Unblocked I treeLabel) :
    p.depth ≤ promotionDepth (CName := CName) (Role := Role) := by
  have hlen := List.Nodup.length_le_card h
  rw [p.depth_eq_patterns I treeLabel]
  exact Nat.add_le_add_right hlen 1

/-- A finite collection of roots and currently exposed counted return edges. -/
structure PromotionState (D : Type) where
  roots : Finset D
  returns : List (PromotionBranch D × D)

variable [DecidableEq D]

/-- Expansion exposes only returns to original roots. NI redirects only the
parent of an existing return's source. Additional deletion is harmless.
Every counted edge is checked in the fixed semantic model. -/
inductive PromotionStep (original : Finset D) : PromotionState D → PromotionState D → Prop
  | expose (s : PromotionState D) (p : PromotionBranch D) (d : D)
      (anchor_mem : p.root ∈ s.roots) (original_mem : d ∈ original)
      (unblocked : p.Unblocked I treeLabel) (counted : CountedEdge B I d p.tip) :
      PromotionStep original s ⟨s.roots, (p, d) :: s.returns⟩
  | promote (s : PromotionState D) (p : PromotionBranch D) (d : D)
      (mem : (p, d) ∈ s.returns) :
      PromotionStep original s ⟨insert p.tip s.roots, s.returns⟩
  | redirect (s : PromotionState D) (p : PromotionBranch D) (slot : Nat) (y d : D)
      (mem : (.child p slot y, d) ∈ s.returns) (counted : CountedEdge B I y p.tip) :
      PromotionStep original s ⟨insert y s.roots, (p, y) :: s.returns⟩
  | prune (s : PromotionState D) (rs : List (PromotionBranch D × D))
      (subset : ∀ e ∈ rs, e ∈ s.returns) :
      PromotionStep original s ⟨s.roots, rs⟩

inductive PromotionRun (original : Finset D) : PromotionState D → Prop
  | initial : PromotionRun original ⟨original, []⟩
  | step {s t} : PromotionRun original s → PromotionStep B I treeLabel original s t → PromotionRun original t

/-- Distances are witnessed by paths of actual counted model neighbours.
A return carries the stronger distance-plus-tree-depth invariant. -/
structure PromotionInvariant (original : Finset D) (s : PromotionState D) : Prop where
  roots : ∀ x ∈ s.roots, ∃ n,
    n ≤ promotionDepth (CName := CName) (Role := Role) ∧ CountedReach B I original n x
  returns : ∀ p d, (p, d) ∈ s.returns →
    CountedEdge B I d p.tip ∧ p.Unblocked I treeLabel ∧
      ∃ n, CountedReach B I original n d ∧
        n + p.depth ≤ promotionDepth (CName := CName) (Role := Role)

omit [DecidableEq CName] [DecidableEq Role] [DecidableEq D] in
theorem promotionInvariant_initial (original : Finset D) :
    PromotionInvariant B I treeLabel original ⟨original, []⟩ := by
  refine ⟨fun x hx => ⟨0, Nat.zero_le _, .root hx⟩, ?_⟩
  intro p d h
  simp at h

omit [DecidableEq CName] [DecidableEq Role] in
/-- NI preserves the depth invariant by trading one tree edge for one
introduction edge. No upper bound on introduction depth is assumed here. -/
theorem promotionInvariant_step {original : Finset D} {s t : PromotionState D}
    (hs : PromotionInvariant B I treeLabel original s) (hstep : PromotionStep B I treeLabel original s t) :
    PromotionInvariant B I treeLabel original t := by
  cases hstep with
  | expose p d _ hd hu hc =>
      refine ⟨hs.roots, ?_⟩
      intro q e he
      rcases List.mem_cons.1 he with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hc, hu, 0, .root hd, by simpa using PromotionBranch.unblocked_depth I treeLabel hu⟩
      · exact hs.returns q e he
  | promote p d hm =>
      obtain ⟨hc, _, n, hr, hn⟩ := hs.returns p d hm
      refine ⟨?_, hs.returns⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨n + 1, by have := p.depth_pos; omega, .step hr hc⟩
      · exact hs.roots x hx
  | redirect p slot y d hm hc =>
      obtain ⟨hc0, hu, n, hr, hn⟩ := hs.returns (.child p slot y) d hm
      have hy : CountedReach B I original (n + 1) y := .step hr hc0
      simp only [PromotionBranch.depth] at hn
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨n + 1, by have := p.depth_pos; omega, hy⟩
        · exact hs.roots x hx
      · intro q e he
        rcases List.mem_cons.1 he with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          have hup := List.Nodup.of_cons hu
          exact ⟨hc, hup, n + 1, hy, by omega⟩
        · exact hs.returns q e he
  | prune rs hsub =>
      exact ⟨hs.roots, fun p d hm => hs.returns p d (hsub _ hm)⟩

theorem promotionRun_invariant {original : Finset D} {s : PromotionState D}
    (h : PromotionRun B I treeLabel original s) : PromotionInvariant B I treeLabel original s := by
  induction h with
  | initial => exact promotionInvariant_initial B I treeLabel _
  | step _ hstep ih => exact promotionInvariant_step B I treeLabel ih hstep

/-- Every promoted root has a counted introduction path bounded by the
finite number of pair patterns, even for an infinite interpretation domain. -/
theorem promotionRun_depth {original : Finset D} {s : PromotionState D}
    (h : PromotionRun B I treeLabel original s) (x : D) (hx : x ∈ s.roots) :
    ∃ n, n ≤ promotionDepth (CName := CName) (Role := Role) ∧ CountedReach B I original n x :=
  (promotionRun_invariant B I treeLabel h).roots x hx

/-- Explicit total core bound derived from the return rules and blocking.
Counted fan-out alone would not suffice: the introduction depth here is a
conclusion of `promotionRun_invariant`. -/
theorem promotionRun_core_bound (hI : SRIQ.models I B)
    {original : Finset D} {s : PromotionState D} (h : PromotionRun B I treeLabel original s) :
    s.roots.card ≤ promotionBound ((upperL B).map fun q => q.2.1).sum original.card
      (promotionDepth (CName := CName) (Role := Role)) := by
  exact promotion_roots_bound B I hI original s.roots _ (promotionRun_depth B I treeLabel h)

end ContextCalculus.SRIQN

#print axioms ContextCalculus.SRIQN.PromotionBranch.unblocked_depth
#print axioms ContextCalculus.SRIQN.promotionInvariant_step
#print axioms ContextCalculus.SRIQN.promotionRun_depth
#print axioms ContextCalculus.SRIQN.promotionRun_core_bound
