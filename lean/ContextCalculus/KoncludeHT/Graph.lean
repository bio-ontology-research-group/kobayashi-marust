import ContextCalculus.KoncludeHT.Syntax

/-!
# Konclude-port hypertableau: completion graphs, blocking and rules

## Completion graphs

A node is a path `List Nat` from the root `[]`.  The child that the SOME rule
creates at node `x` for the descriptor at closure index `k` is `x ++ [k]`.
The port allocates integer node ids (`CIndividualProcessNode::getIndividualID`)
instead; the intended correspondence maps a port node to the sequence of
generating SOME-descriptor indices along its ancestor chain (see
`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`).

`label x` is the concept label set (`CReapplyConceptLabelSet`), `edge y` the
role set of the edge from the parent of `y` to `y` (the port's
`CIndividualLinkEdge` roles).

## Blocking

`Graph.Repeats bm G z` holds when a proper ancestor `a` of `z` has a label
that blocks `z`: equal labels (`BlockMode.equal`, needed with inverse roles)
or `L(z) ⊆ L(a)` (`BlockMode.subset`, Konclude's subset blocking, sound for
inverse-free terminologies).  A node is *blocked* when it or an ancestor
repeats and *indirectly blocked* when a proper ancestor repeats.  As in
Konclude, the generating rule (SOME) is not applied to blocked nodes, and no
rule is applied to indirectly blocked nodes.

## Rules

`Step bm T cl G Gs` is one rule application on `G` with alternatives `Gs`
(one alternative for deterministic rules, two for OR).  The rules mirror
`CCalculationTableauCompletionTaskHandleAlgorithm::apply*Rule`:
AND (`applyANDRule`), OR (`applyORRule`), SOME (`applySOMERule`),
ALL (`applyALLRule`), local terminology rules (`applyIMPLICATIONRule` and the
lazy unfolding in `addConceptToIndividual`), and domain/range concepts at
link install.  The model is strategy-free: every theorem holds for every
order of rule applications, so the port's priority-queue strategy is one
instance.
-/

namespace ContextCalculus.KoncludeHT

abbrev Node := List Nat

inductive BlockMode where
  | equal
  | subset
deriving DecidableEq, Repr

def BlockMode.blocks : BlockMode → Finset SC → Finset SC → Prop
  | .equal, blocked, blocker => blocked = blocker
  | .subset, blocked, blocker => blocked ⊆ blocker

theorem BlockMode.blocks_subset {bm : BlockMode} {a b : Finset SC} (h : bm.blocks a b) :
    a ⊆ b := by
  cases bm
  · simp only [BlockMode.blocks] at h; subst h; exact fun _ h => h
  · exact h

theorem BlockMode.blocks_of_eq (bm : BlockMode) {a b : Finset SC} (h : a = b) :
    bm.blocks a b := by
  cases bm
  · exact h
  · subst h; exact fun _ h => h

/-! ## Descriptor shapes (rule dispatch on operator code and negation) -/

/-- Negated operand links: `¬C` with flag `b` is `C` with flag `!b`. -/
def SC.notPart : SC → Option SC
  | ⟨.not c, b⟩ => some ⟨c, !b⟩
  | _ => none

/-- Conjunctive descriptors: `C ⊓ D` and `¬(C ⊔ D)`. -/
def SC.andParts : SC → Option (SC × SC)
  | ⟨.and c d, false⟩ => some (⟨c, false⟩, ⟨d, false⟩)
  | ⟨.or c d, true⟩ => some (⟨c, true⟩, ⟨d, true⟩)
  | _ => none

/-- Disjunctive descriptors: `C ⊔ D` and `¬(C ⊓ D)`. -/
def SC.orParts : SC → Option (SC × SC)
  | ⟨.or c d, false⟩ => some (⟨c, false⟩, ⟨d, false⟩)
  | ⟨.and c d, true⟩ => some (⟨c, true⟩, ⟨d, true⟩)
  | _ => none

/-- Existential descriptors: `∃R.C` and `¬∀R.C`. -/
def SC.exFiller : SC → Option (Role × SC)
  | ⟨.some r c, false⟩ => some (r, ⟨c, false⟩)
  | ⟨.all r c, true⟩ => some (r, ⟨c, true⟩)
  | _ => none

/-- Universal descriptors: `∀R.C` and `¬∃R.C`. -/
def SC.allFiller : SC → Option (Role × SC)
  | ⟨.all r c, false⟩ => some (r, ⟨c, false⟩)
  | ⟨.some r c, true⟩ => some (r, ⟨c, true⟩)
  | _ => none

/-- The universal descriptor with the same filler and polarity over another
role (`∀S.C ↦ ∀R.C`, `¬∃S.C ↦ ¬∃R.C`): what the transitivity rule adds. -/
def SC.retarget : SC → Role → SC
  | ⟨.all _ c, false⟩, R => ⟨.all R c, false⟩
  | ⟨.some _ c, true⟩, R => ⟨.some R c, true⟩
  | s, _ => s

theorem SC.allFiller_retarget {s f : SC} {S : Role} (h : s.allFiller = some (S, f)) (R : Role) :
    (s.retarget R).allFiller = some (R, f) := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [SC.retarget, SC.allFiller]

theorem SC.retarget_retarget {s f : SC} {S : Role} (h : s.allFiller = some (S, f)) (R R' : Role) :
    (s.retarget R).retarget R' = s.retarget R' := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [SC.allFiller] at h <;> simp [SC.retarget]

/-! ## Graphs -/

structure Graph where
  nodes : Finset Node
  label : Node → Finset SC
  edge : Node → Finset Role

namespace Graph

/-- The initial graph of a satisfiability test: one root with label `S`. -/
def init (S : Finset SC) : Graph where
  nodes := {[]}
  label x := if x = [] then S else ∅
  edge _ := ∅

/-- `y` is an `r`-neighbour of `x` (role hierarchy `H`, inverse-aware). -/
def Nbr (H : List RIA) (G : Graph) (x : Node) (r : Role) (y : Node) : Prop :=
  x ∈ G.nodes ∧ y ∈ G.nodes ∧
    ((∃ k, y = x ++ [k] ∧ ∃ r' ∈ G.edge y, SubRole H r' r) ∨
     (∃ k, x = y ++ [k] ∧ ∃ r' ∈ G.edge x, SubRole H r'.inverse r))

def Repeats (bm : BlockMode) (G : Graph) (z : Node) : Prop :=
  ∃ a, a <+: z ∧ a ≠ z ∧ bm.blocks (G.label z) (G.label a)

def Blocked (bm : BlockMode) (G : Graph) (y : Node) : Prop :=
  ∃ z, z <+: y ∧ G.Repeats bm z

def IndBlocked (bm : BlockMode) (G : Graph) (y : Node) : Prop :=
  ∃ z, z <+: y ∧ z ≠ y ∧ G.Repeats bm z

def Clash (G : Graph) : Prop :=
  ∃ x ∈ G.nodes,
    (∃ c, (⟨c, false⟩ : SC) ∈ G.label x ∧ (⟨c, true⟩ : SC) ∈ G.label x) ∨
    (⟨.bottom, false⟩ : SC) ∈ G.label x ∨ (⟨.top, true⟩ : SC) ∈ G.label x

def addLabel (G : Graph) (x : Node) (s : SC) : Graph :=
  { G with label := Function.update G.label x (insert s (G.label x)) }

def newChild (G : Graph) (x : Node) (k : Nat) (r : Role) (f : SC) : Graph where
  nodes := insert (x ++ [k]) G.nodes
  label := Function.update G.label (x ++ [k]) {f}
  edge := Function.update G.edge (x ++ [k]) {r}

end Graph

/-! ## Blocking status -/

/-- A blocking status: which nodes are blocked (no generating rule) and which
are indirectly blocked (no rule at all).  The rule relation is parametric in
it, so that the ancestor blocking of the termination proof, the liberal
status of the soundness proof (nothing blocked) and the port's own blocking
status (optimized subset blocking with anywhere blocker search) are all
instances. -/
structure Blocking where
  blk : Graph → Node → Prop
  ind : Graph → Node → Prop

/-- Ancestor blocking in mode `bm`. -/
def Blocking.anc (bm : BlockMode) : Blocking := ⟨fun G => G.Blocked bm, fun G => G.IndBlocked bm⟩

/-- Nothing is blocked: the liberal rule relation. -/
def Blocking.none : Blocking := ⟨fun _ _ => False, fun _ _ => False⟩

/-! ## The rule relation -/

inductive Step (bk : Blocking) (T : Terminology) (cl : List SC) (G : Graph) :
    List Graph → Prop
  /-- NOT rule: follow a negated operand link. -/
  | not {x : Node} {s p : SC} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.notPart = some p →
      p ∉ G.label x → Step bk T cl G [G.addLabel x p]
  /-- AND rule: add the first missing conjunct. -/
  | and {x : Node} {s p q : SC} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.andParts = some (p, q) →
      p ∉ G.label x → Step bk T cl G [G.addLabel x p]
  | and₂ {x : Node} {s p q : SC} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.andParts = some (p, q) →
      q ∉ G.label x → Step bk T cl G [G.addLabel x q]
  /-- OR rule: branch on the two disjuncts. -/
  | or {x : Node} {s p q : SC} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.orParts = some (p, q) →
      p ∉ G.label x → q ∉ G.label x → Step bk T cl G [G.addLabel x p, G.addLabel x q]
  /-- SOME rule: create a fresh successor for an unsatisfied existential. -/
  | some {x : Node} {s f : SC} {r : Role} :
      x ∈ G.nodes → ¬ bk.blk G x → s ∈ G.label x → s.exFiller = some (r, f) →
      (¬ ∃ y, G.Nbr T.rias x r y ∧ f ∈ G.label y) →
      x ++ [cl.idxOf s] ∉ G.nodes →
      Step bk T cl G [G.newChild x (cl.idxOf s) r f]
  /-- ALL rule: propagate a universal filler to a neighbour. -/
  | all {x y : Node} {s f : SC} {r : Role} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.allFiller = some (r, f) →
      G.Nbr T.rias x r y → f ∉ G.label y → Step bk T cl G [G.addLabel y f]
  /-- Transitivity rule (`∀+`): over a transitive subrole `R` of `S`,
  propagate `∀R.C` from a node with `∀S.C`.  Konclude realises this with its
  role automata (`CCAQALL`); for transitivity the automaton transitions are
  exactly these propagations. -/
  | allTrans {x y : Node} {s f : SC} {S R : Role} :
      x ∈ G.nodes → ¬ bk.ind G x → s ∈ G.label x → s.allFiller = some (S, f) →
      R.name ∈ T.trans → SubRole T.rias R S → G.Nbr T.rias x R y →
      s.retarget R ∉ G.label y → Step bk T cl G [G.addLabel y (s.retarget R)]
  /-- Terminology rule: lazy unfolding, implication triggers, TOP unfolding. -/
  | rule {x : Node} {ρ : LRule} :
      x ∈ G.nodes → ¬ bk.ind G x → ρ ∈ T.rules → (∀ t ∈ ρ.trig, t ∈ G.label x) →
      ρ.cons ∉ G.label x → Step bk T cl G [G.addLabel x ρ.cons]
  /-- Domain rule: a node with a `δ.role`-neighbour gets the domain concept. -/
  | domain {x y : Node} {δ : DomainRule} :
      x ∈ G.nodes → ¬ bk.ind G x → δ ∈ T.domains → G.Nbr T.rias x δ.role y →
      δ.cons ∉ G.label x → Step bk T cl G [G.addLabel x δ.cons]

/-- One alternative of one rule application. -/
def Next (bk : Blocking) (T : Terminology) (cl : List SC) (G G' : Graph) : Prop :=
  ∃ Gs, Step bk T cl G Gs ∧ G' ∈ Gs

/-- A graph is complete when no rule is applicable. -/
def Complete (bk : Blocking) (T : Terminology) (cl : List SC) (G : Graph) : Prop :=
  ¬ ∃ Gs, Step bk T cl G Gs

/-- The exhaustive search closes `G`: a clash, or some rule application all
of whose alternatives close.  This is what a refutation by the port's
depth-first search with backtracking establishes. -/
inductive Closes (bk : Blocking) (T : Terminology) (cl : List SC) : Graph → Prop
  | clash {G : Graph} : G.Clash → Closes bk T cl G
  | step {G : Graph} {Gs : List Graph} :
      Step bk T cl G Gs → (∀ G' ∈ Gs, Closes bk T cl G') → Closes bk T cl G

/-- A complete clash-free graph is reachable from `G`. -/
def Opens (bk : Blocking) (T : Terminology) (cl : List SC) (G : Graph) : Prop :=
  ∃ G', Relation.ReflTransGen (Next bk T cl) G G' ∧ Complete bk T cl G' ∧ ¬ G'.Clash

/-! ## Basic graph lemmas -/

namespace Graph

@[simp] theorem addLabel_nodes (G : Graph) (x : Node) (s : SC) :
    (G.addLabel x s).nodes = G.nodes := rfl
@[simp] theorem addLabel_edge (G : Graph) (x : Node) (s : SC) :
    (G.addLabel x s).edge = G.edge := rfl

theorem addLabel_label (G : Graph) (x : Node) (s : SC) (y : Node) :
    (G.addLabel x s).label y = if y = x then insert s (G.label x) else G.label y := by
  by_cases h : y = x
  · subst h; simp [addLabel]
  · simp [addLabel, h]

theorem label_subset_addLabel (G : Graph) (x : Node) (s : SC) (y : Node) :
    G.label y ⊆ (G.addLabel x s).label y := by
  rw [addLabel_label]
  split_ifs with h
  · subst h; exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem mem_addLabel_self (G : Graph) (x : Node) (s : SC) : s ∈ (G.addLabel x s).label x := by
  rw [addLabel_label]; simp

/-- `Tree`: the root is a node and the node set is closed under parents. -/
def Tree (G : Graph) : Prop :=
  [] ∈ G.nodes ∧ ∀ x k, x ++ [k] ∈ G.nodes → x ∈ G.nodes

theorem Tree.prefix {G : Graph} (h : G.Tree) {x : Node} (hx : x ∈ G.nodes) :
    ∀ {a : Node}, a <+: x → a ∈ G.nodes := by
  induction x using List.reverseRecOn with
  | nil =>
      intro a ha
      rw [List.prefix_nil] at ha; subst ha; exact hx
  | append_singleton x k ih =>
      intro a ha
      rcases (List.prefix_concat_iff).1 ha with ha | ha
      · subst ha; exact hx
      · exact ih (h.2 x k hx) ha

theorem init_tree (S : Finset SC) : (init S).Tree := by
  refine ⟨by simp [init], ?_⟩
  intro x k hx
  simp [init] at hx

theorem blocked_of_prefix {bm : BlockMode} {G : Graph} {x y : Node} (hxy : x <+: y)
    (hx : G.Blocked bm x) : G.Blocked bm y := by
  rcases hx with ⟨z, hz, hr⟩
  exact ⟨z, hz.trans hxy, hr⟩

theorem not_indBlocked_of_not_blocked {bm : BlockMode} {G : Graph} {x : Node}
    (h : ¬ G.Blocked bm x) : ¬ G.IndBlocked bm x := by
  rintro ⟨z, hz, _, hr⟩
  exact h ⟨z, hz, hr⟩

/-- A child of an unblocked node is blocked exactly when it repeats. -/
theorem blocked_child_iff {bm : BlockMode} {G : Graph} {x : Node} {k : Nat}
    (hx : ¬ G.Blocked bm x) : G.Blocked bm (x ++ [k]) ↔ G.Repeats bm (x ++ [k]) := by
  constructor
  · rintro ⟨z, hz, hr⟩
    rcases (List.prefix_concat_iff).1 hz with hz | hz
    · subst hz; exact hr
    · exact absurd ⟨z, hz, hr⟩ hx
  · intro h; exact ⟨_, List.prefix_refl _, h⟩

/-- A child of an unblocked node is never indirectly blocked. -/
theorem not_indBlocked_child {bm : BlockMode} {G : Graph} {x : Node} {k : Nat}
    (hx : ¬ G.Blocked bm x) : ¬ G.IndBlocked bm (x ++ [k]) := by
  rintro ⟨z, hz, hne, hr⟩
  rcases (List.prefix_concat_iff).1 hz with hz | hz
  · exact hne hz
  · exact hx ⟨z, hz, hr⟩

end Graph

/-- The structural invariant of every graph any run reaches (under any
blocking status) from an initial graph whose label lies in the closure
`cl`. -/
structure InvBase (cl : List SC) (G : Graph) : Prop where
  tree : G.Tree
  labels : ∀ x ∈ G.nodes, ∀ s ∈ G.label x, s ∈ cl
  empty : ∀ x, x ∉ G.nodes → G.label x = ∅
  gen : ∀ x k, x ++ [k] ∈ G.nodes → ∃ s r f, cl[k]? = some s ∧ s.exFiller = some (r, f) ∧
    f ∈ G.label (x ++ [k]) ∧ G.edge (x ++ [k]) = {r}

/-- The invariant plus the depth bound that blocking guarantees. -/
structure Inv (cl : List SC) (G : Graph) : Prop extends InvBase cl G where
  depth : ∀ x ∈ G.nodes, x.length ≤ 2 ^ cl.length

end ContextCalculus.KoncludeHT
