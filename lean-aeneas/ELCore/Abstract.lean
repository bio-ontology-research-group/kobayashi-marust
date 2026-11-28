import ContextCalculus.ELCompletionRelativeRefinement

/-!
# The step invariant of the ELC rule loop, over an abstract store

`elcore.rs` applies every conclusion to the store as soon as it is found.
This file states what one processed item must achieve (`Fires`, `Grow`) and
proves that the loop invariant `Inv` (soundness plus closure modulo the
queue) survives such a step (`step_inv`), and that an invariant store with an
empty queue is exact (`final_exact`, through `entails_iff_materialized_on`).

The store is abstract: `sub`, `edge`, `prop` are the relations the Rust
tables represent (`sub_super`, `edges` with `in_by_role`/`in_roles`, `prop`),
`queue` the multiset of queued items. `Spec.lean` connects these to the
Aeneas translation through the trait contracts.
-/

namespace ELCore

open ContextCalculus.ELCompletion

/-- A queued item or a stored fact. -/
inductive Item where
  | sub (c d : Nat)
  | edge (c r d : Nat)
deriving DecidableEq

/-- The abstract store. -/
structure St where
  sub : Nat → Nat → Prop
  edge : Nat → Nat → Nat → Prop
  prop : Nat → Nat → Nat → Prop
  queue : List Item

def St.stored (σ : St) : Item → Prop
  | .sub a b => σ.sub a b
  | .edge a r b => σ.edge a r b

/-- Stored and no longer queued. -/
def Done (σ : St) (x : Item) : Prop := σ.stored x ∧ x ∉ σ.queue

/-- Every id of an item is below `W` (the table width of the Rust stores). -/
def ItemLt (W : Nat) : Item → Prop
  | .sub a b => a < W ∧ b < W
  | .edge a r b => a < W ∧ r < W ∧ b < W

/-- Every concept and role id of a clause is below `W`. -/
def ClauseLt (W : Nat) : Clause Nat Nat → Prop
  | .nf1 a b => a < W ∧ b < W
  | .nf2 a b c => a < W ∧ b < W ∧ c < W
  | .nf3 a r b => a < W ∧ r < W ∧ b < W
  | .nf4 r a b => r < W ∧ a < W ∧ b < W
  | .nf5 a => a < W
  | .nf6 r s => r < W ∧ s < W
  | .nf7 r s t => r < W ∧ s < W ∧ t < W
  | .reflexive r => r < W

/-- Every id of the normal forms is below `W`. -/
def OntLt (W : Nat) (O : Ontology Nat Nat) : Prop := ∀ c ∈ O, ClauseLt W c

section

variable (W top bottom : Nat) (O : Ontology Nat Nat)

def Derivable : Item → Prop
  | .sub a b => Sub top bottom O a b
  | .edge a r b => Edge top bottom O a r b

/-- Soundness, queue discipline, and ids below the width `W`. -/
structure Good (σ : St) : Prop where
  sound : ∀ x, σ.stored x → Derivable top bottom O x
  propSound : ∀ {c r e}, σ.prop c r e → ∃ x, Sub top bottom O c x ∧ Clause.nf4 r x e ∈ O
  queued : ∀ x ∈ σ.queue, σ.stored x
  /-- every stored fact has its ids below `W` -/
  bnd : ∀ x, σ.stored x → ItemLt W x
  /-- the normal forms, `⊤` and `⊥` have their ids below `W` -/
  ont : OntLt W O
  topLt : top < W
  botLt : bottom < W

/-- Closure modulo the queue (as `ELWorklist.ClosedMod`). -/
structure ClosedMod (σ : St) : Prop where
  nf1 : ∀ {a s t}, Done σ (.sub a s) → Clause.nf1 s t ∈ O → σ.sub a t
  nf2 : ∀ {a l r t}, Done σ (.sub a l) → Done σ (.sub a r) → Clause.nf2 l r t ∈ O → σ.sub a t
  nf5 : ∀ {a s}, Done σ (.sub a s) → Clause.nf5 s ∈ O → σ.sub a bottom
  nf4 : ∀ {a r t f s}, Done σ (.edge a r t) → Done σ (.sub t f) → Clause.nf4 r f s ∈ O →
    σ.sub a s
  bot : ∀ {a r t}, Done σ (.edge a r t) → Done σ (.sub t bottom) → σ.sub a bottom
  nf3 : ∀ {a s r f}, Done σ (.sub a s) → Clause.nf3 s r f ∈ O → σ.edge a r f
  nf6 : ∀ {a r t s}, Done σ (.edge a r t) → Clause.nf6 r s ∈ O → σ.edge a s t
  nf7 : ∀ {a r m r₂ t s}, Done σ (.edge a r m) → Done σ (.edge m r₂ t) →
    Clause.nf7 r r₂ s ∈ O → σ.edge a s t
  prop : ∀ {c x r e}, Done σ (.sub c x) → Clause.nf4 r x e ∈ O → σ.prop c r e

structure Inv (σ : St) : Prop where
  good : Good W top bottom O σ
  closed : ClosedMod bottom O σ

/-- What processing the popped item `i` achieved: `σ0` is the store right
after the pop, `σ1` the store after the item's rules ran. -/
structure Fires (σ0 : St) (i : Item) (σ1 : St) : Prop where
  nf1 : ∀ {a s t}, i = .sub a s → Clause.nf1 s t ∈ O → σ1.sub a t
  nf2l : ∀ {a l r t}, i = .sub a l → σ0.sub a r → Clause.nf2 l r t ∈ O → σ1.sub a t
  nf2r : ∀ {a l r t}, i = .sub a r → σ0.sub a l → Clause.nf2 l r t ∈ O → σ1.sub a t
  nf5 : ∀ {a s}, i = .sub a s → Clause.nf5 s ∈ O → σ1.sub a bottom
  nf4e : ∀ {a r t s}, i = .edge a r t → σ0.prop t r s → σ1.sub a s
  nf4s : ∀ {a r t f s}, i = .sub t f → σ0.edge a r t → Clause.nf4 r f s ∈ O → σ1.sub a s
  bote : ∀ {a r t}, i = .edge a r t → σ0.sub t bottom → σ1.sub a bottom
  bots : ∀ {a r t}, i = .sub t bottom → σ0.edge a r t → σ1.sub a bottom
  nf3 : ∀ {a s r f}, i = .sub a s → Clause.nf3 s r f ∈ O → σ1.edge a r f
  nf6 : ∀ {a r t s}, i = .edge a r t → Clause.nf6 r s ∈ O → σ1.edge a s t
  nf7a : ∀ {a r m r₂ t s}, i = .edge a r m → σ0.edge m r₂ t → Clause.nf7 r r₂ s ∈ O →
    σ1.edge a s t
  nf7b : ∀ {a r m r₂ t s}, i = .edge m r₂ t → σ0.edge a r m → Clause.nf7 r r₂ s ∈ O →
    σ1.edge a s t
  reg : ∀ {c x r e}, i = .sub c x → Clause.nf4 r x e ∈ O → σ1.prop c r e

end

/-- `σ'` extends `σ`: facts and propagations grow, and the queue of `σ'` is
the queue of `σ` plus exactly the new facts, each once (`acct`; this is what
the termination measure counts). -/
structure Grow (σ σ' : St) : Prop where
  stored : ∀ {x}, σ.stored x → σ'.stored x
  prop : ∀ {c r e}, σ.prop c r e → σ'.prop c r e
  acct : ∃ new : List Item, new.Nodup ∧ (∀ x, x ∈ new ↔ σ'.stored x ∧ ¬ σ.stored x) ∧
    σ'.queue.Perm (new ++ σ.queue)

theorem Grow.queue {σ σ' : St} (h : Grow σ σ') {x : Item} (hx : x ∈ σ.queue) : x ∈ σ'.queue := by
  obtain ⟨new, -, -, hp⟩ := h.acct
  exact hp.mem_iff.mpr (List.mem_append_right _ hx)

theorem Grow.fresh {σ σ' : St} (h : Grow σ σ') {x : Item} (hx : σ'.stored x) (hn : ¬ σ.stored x) :
    x ∈ σ'.queue := by
  obtain ⟨new, -, hnew, hp⟩ := h.acct
  exact hp.mem_iff.mpr (List.mem_append_left _ ((hnew x).mpr ⟨hx, hn⟩))

theorem Grow.refl (σ : St) : Grow σ σ :=
  ⟨id, id, ⟨[], List.nodup_nil, fun x => by simp, by simp⟩⟩

theorem Grow.trans {σ σ' σ'' : St} (h₁ : Grow σ σ') (h₂ : Grow σ' σ'') : Grow σ σ'' where
  stored h := h₂.stored (h₁.stored h)
  prop h := h₂.prop (h₁.prop h)
  acct := by
    obtain ⟨n₁, hd₁, hn₁, hp₁⟩ := h₁.acct
    obtain ⟨n₂, hd₂, hn₂, hp₂⟩ := h₂.acct
    refine ⟨n₂ ++ n₁, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hd₂, hd₁, ?_⟩
      intro a ha b hb hab
      subst hab
      exact ((hn₂ a).mp ha).2 ((hn₁ a).mp hb).1
    · intro x
      rw [List.mem_append, hn₂, hn₁]
      constructor
      · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
        · exact ⟨h, fun h0 => hn (h₁.stored h0)⟩
        · exact ⟨h₂.stored h, hn⟩
      · rintro ⟨h, hn⟩
        by_cases h' : σ'.stored x
        · exact Or.inr ⟨h', hn⟩
        · exact Or.inl ⟨h, h'⟩
    · exact hp₂.trans ((List.Perm.append_left n₂ hp₁).trans (by rw [List.append_assoc]))

theorem Grow.sub {σ σ' : St} (h : Grow σ σ') {a b : Nat} (hs : σ.sub a b) : σ'.sub a b :=
  h.stored (x := .sub a b) hs

theorem Grow.edge {σ σ' : St} (h : Grow σ σ') {a r b : Nat} (hs : σ.edge a r b) :
    σ'.edge a r b :=
  h.stored (x := .edge a r b) hs

section Step

variable {W top bottom : Nat} {O : Ontology Nat Nat}

/-- **Step lemma.** Pop `i` from an invariant store (`σ.queue` is `i :: σ0.queue`
up to order, nothing else changes), then run rules that keep the store good,
only extend it, and fire every rule instance with `i` as a premise: the
invariant holds again. -/
theorem step_inv {σ σ0 σ1 : St} {i : Item}
    (hinv : Inv W top bottom O σ)
    (hpop : σ.queue.Perm (i :: σ0.queue))
    (hsub : σ0.sub = σ.sub) (hedge : σ0.edge = σ.edge) (hprop : σ0.prop = σ.prop)
    (hgood : Good W top bottom O σ1) (hgrow : Grow σ0 σ1) (hfire : Fires bottom O σ0 i σ1) :
    Inv W top bottom O σ1 := by
  have hst : ∀ {x}, σ0.stored x ↔ σ.stored x := by
    intro x; cases x <;> simp [St.stored, hsub, hedge]
  have hq : ∀ {x}, x ∈ σ.queue ↔ x = i ∨ x ∈ σ0.queue := by
    intro x; rw [hpop.mem_iff]; simp
  -- a fact done after the step was stored before it and is not in `σ0.queue`
  have hdone : ∀ {x}, Done σ1 x → σ.stored x ∧ x ∉ σ0.queue := by
    intro x ⟨hx, hnq⟩
    have hold : σ0.stored x :=
      Classical.byContradiction fun hn => hnq (hgrow.fresh hx hn)
    exact ⟨hst.mp hold, fun hr => hnq (hgrow.queue hr)⟩
  have hdoneOld : ∀ {x}, Done σ1 x → x ≠ i → Done σ x := by
    intro x hx hne
    obtain ⟨hf, hr⟩ := hdone hx
    refine ⟨hf, fun hm => ?_⟩
    rcases hq.mp hm with h | h
    · exact hne h
    · exact hr h
  have hfacts : ∀ {x}, Done σ1 x → σ0.stored x := fun h => hst.mpr (hdone h).1
  have hsub0 : ∀ {a b}, Done σ1 (.sub a b) → σ0.sub a b := fun h => hfacts h
  have hedge0 : ∀ {a r b}, Done σ1 (.edge a r b) → σ0.edge a r b := fun h => hfacts h
  have hliftS : ∀ {a b}, σ.sub a b → σ1.sub a b := fun h => hgrow.sub (by rw [hsub]; exact h)
  have hliftE : ∀ {a r b}, σ.edge a r b → σ1.edge a r b :=
    fun h => hgrow.edge (by rw [hedge]; exact h)
  have hcl := hinv.closed
  refine ⟨hgood, ?_⟩
  refine {
    nf1 := ?_, nf2 := ?_, nf5 := ?_, nf4 := ?_, bot := ?_, nf3 := ?_,
    nf6 := ?_, nf7 := ?_, prop := ?_ }
  · intro a s t h hc
    by_cases hi : Item.sub a s = i
    · exact hfire.nf1 hi.symm hc
    · exact hliftS (hcl.nf1 (hdoneOld h hi) hc)
  · intro a l r t hl hr hc
    by_cases hi : Item.sub a l = i
    · exact hfire.nf2l hi.symm (hsub0 hr) hc
    · by_cases hi' : Item.sub a r = i
      · exact hfire.nf2r hi'.symm (hsub0 hl) hc
      · exact hliftS (hcl.nf2 (hdoneOld hl hi) (hdoneOld hr hi') hc)
  · intro a s h hc
    by_cases hi : Item.sub a s = i
    · exact hfire.nf5 hi.symm hc
    · exact hliftS (hcl.nf5 (hdoneOld h hi) hc)
  · intro a r t f s he hs hc
    by_cases hi : Item.edge a r t = i
    · have hs' : Done σ (.sub t f) := hdoneOld hs (by rw [← hi]; exact Item.noConfusion)
      have hp : σ.prop t r s := hcl.prop hs' hc
      exact hfire.nf4e hi.symm (by rw [hprop]; exact hp)
    · by_cases hi' : Item.sub t f = i
      · exact hfire.nf4s hi'.symm (hedge0 he) hc
      · exact hliftS (hcl.nf4 (hdoneOld he hi) (hdoneOld hs hi') hc)
  · intro a r t he hs
    by_cases hi : Item.edge a r t = i
    · exact hfire.bote hi.symm (hsub0 hs)
    · by_cases hi' : Item.sub t bottom = i
      · exact hfire.bots hi'.symm (hedge0 he)
      · exact hliftS (hcl.bot (hdoneOld he hi) (hdoneOld hs hi'))
  · intro a s r f h hc
    by_cases hi : Item.sub a s = i
    · exact hfire.nf3 hi.symm hc
    · exact hliftE (hcl.nf3 (hdoneOld h hi) hc)
  · intro a r t s h hc
    by_cases hi : Item.edge a r t = i
    · exact hfire.nf6 hi.symm hc
    · exact hliftE (hcl.nf6 (hdoneOld h hi) hc)
  · intro a r m r₂ t s h₁ h₂ hc
    by_cases hi : Item.edge a r m = i
    · exact hfire.nf7a hi.symm (hedge0 h₂) hc
    · by_cases hi' : Item.edge m r₂ t = i
      · exact hfire.nf7b hi'.symm (hedge0 h₁) hc
      · exact hliftE (hcl.nf7 (hdoneOld h₁ hi) (hdoneOld h₂ hi') hc)
  · intro c x r e h hc
    by_cases hi : Item.sub c x = i
    · exact hfire.reg hi.symm hc
    · exact hgrow.prop (by rw [hprop]; exact hcl.prop (hdoneOld h hi) hc)

/-- A store in which every fact is still queued (the state Rust's
`init_state` and `seed_reflexive_edges` build) is invariant once it is good. -/
theorem inv_of_all_queued {σ : St} (hgood : Good W top bottom O σ)
    (hall : ∀ x, σ.stored x → x ∈ σ.queue) : Inv W top bottom O σ :=
  ⟨hgood, {
    nf1 := fun h _ => absurd (hall _ h.1) h.2
    nf2 := fun h _ _ => absurd (hall _ h.1) h.2
    nf5 := fun h _ => absurd (hall _ h.1) h.2
    nf4 := fun h _ _ => absurd (hall _ h.1) h.2
    bot := fun h _ => absurd (hall _ h.1) h.2
    nf3 := fun h _ => absurd (hall _ h.1) h.2
    nf6 := fun h _ => absurd (hall _ h.1) h.2
    nf7 := fun h _ _ => absurd (hall _ h.1) h.2
    prop := fun h _ => absurd (hall _ h.1) h.2 }⟩

/-- The final store as a materialisation. -/
def St.toMat (σ : St) : ContextCalculus.ELCompletion.Materialization Nat Nat :=
  ⟨σ.sub, σ.edge⟩

/-- **Exactness of the final store.** An invariant store with an empty
queue, seeded on the contexts `U` (which contain every NF3 filler), gives
for every context `a ∈ U` exactly the entailed subsumers (modulo `⊥`), and
the inconsistency flag. -/
theorem final_exact {σ : St} {U : Nat → Prop}
    (hinv : Inv W top bottom O σ) (hempty : σ.queue = [])
    (hfill : ∀ {s r f}, Clause.nf3 s r f ∈ O → U f)
    (hrefl : ∀ a, U a → σ.sub a a) (htop : ∀ a, U a → σ.sub a top)
    (hreflexive : ∀ a, U a → ∀ {r}, Clause.reflexive r ∈ O → σ.edge a r a) :
    (∀ {a b}, U a →
      (EntailsSub (top := top) (bottom := bottom) O a b ↔ σ.sub a bottom ∨ σ.sub a b)) ∧
    (U top → (Unsatisfiable (top := top) (bottom := bottom) O ↔ σ.sub top bottom)) := by
  have hd : ∀ {x}, σ.stored x → Done σ x := fun h => ⟨h, by simp [hempty]⟩
  have cl := hinv.closed
  have closed : ContextCalculus.ELCompletion.ClosedStateOn U σ.toMat top bottom O := {
    fillerIn := hfill
    initRefl := hrefl
    initTop := htop
    closeNf1 := fun _ h hc => cl.nf1 (hd (x := .sub _ _) h) hc
    closeNf2 := fun _ h₁ h₂ hc => cl.nf2 (hd (x := .sub _ _) h₁) (hd (x := .sub _ _) h₂) hc
    closeNf5 := fun _ h hc => cl.nf5 (hd (x := .sub _ _) h) hc
    closeNf4 := fun _ _ he hs hc => cl.nf4 (hd (x := .edge _ _ _) he) (hd (x := .sub _ _) hs) hc
    closeBottomEdge := fun _ _ he hs => cl.bot (hd (x := .edge _ _ _) he) (hd (x := .sub _ _) hs)
    closeNf3 := fun _ h hc => cl.nf3 (hd (x := .sub _ _) h) hc
    closeNf6 := fun _ h hc => cl.nf6 (hd (x := .edge _ _ _) h) hc
    closeNf7 := fun _ _ h₁ h₂ hc =>
      cl.nf7 (hd (x := .edge _ _ _) h₁) (hd (x := .edge _ _ _) h₂) hc
    closeReflexive := fun a {_} ha hr => hreflexive a ha hr }
  have sound : ContextCalculus.ELCompletion.SoundState σ.toMat top bottom O := {
    subSound := fun h => hinv.good.sound (.sub _ _) h
    edgeSound := fun h => hinv.good.sound (.edge _ _ _) h }
  exact ⟨fun ha => ContextCalculus.ELCompletion.entails_iff_materialized_on closed sound ha,
    fun ht => ContextCalculus.ELCompletion.unsat_iff_materialized_on closed sound ht⟩

end Step

section Bounds

variable {W top bottom : Nat} {O : Ontology Nat Nat}

/-- **Derivations stay below the width.** With every id of the normal forms,
`⊤` and `⊥` below `W`, a derivable label or edge of a context below `W` has
all its ids below `W`. -/
theorem der_lt (htop : top < W) (hbot : bottom < W) (hO : OntLt W O) :
    (∀ {a b}, Sub top bottom O a b → a < W → b < W) ∧
    (∀ {a r b}, Edge top bottom O a r b → a < W → r < W ∧ b < W) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact ContextCalculus.ELCompletion.Sub.rec (motive_1 := fun a b _ => a < W → b < W)
      (motive_2 := fun a r b _ => a < W → r < W ∧ b < W)
      (fun _ ha => ha) (fun _ _ => htop)
      (fun _ hcl _ _ => (hO _ hcl).2)
      (fun _ _ hcl _ _ _ => (hO _ hcl).2.2)
      (fun _ _ _ _ => hbot)
      (fun _ _ hcl _ _ _ => (hO _ hcl).2.2)
      (fun _ _ _ _ _ => hbot)
      (fun _ hcl _ _ => ⟨(hO _ hcl).2.1, (hO _ hcl).2.2⟩)
      (fun _ hcl ih ha => ⟨(hO _ hcl).2, (ih ha).2⟩)
      (fun _ _ hcl ih₁ ih₂ ha => ⟨(hO _ hcl).2.2, (ih₂ (ih₁ ha).2).2⟩)
      (fun _ _ hcl ha => ⟨hO _ hcl, ha⟩) h
  · exact ContextCalculus.ELCompletion.Edge.rec (motive_1 := fun a b _ => a < W → b < W)
      (motive_2 := fun a r b _ => a < W → r < W ∧ b < W)
      (fun _ ha => ha) (fun _ _ => htop)
      (fun _ hcl _ _ => (hO _ hcl).2)
      (fun _ _ hcl _ _ _ => (hO _ hcl).2.2)
      (fun _ _ _ _ => hbot)
      (fun _ _ hcl _ _ _ => (hO _ hcl).2.2)
      (fun _ _ _ _ _ => hbot)
      (fun _ hcl _ _ => ⟨(hO _ hcl).2.1, (hO _ hcl).2.2⟩)
      (fun _ hcl ih ha => ⟨(hO _ hcl).2, (ih ha).2⟩)
      (fun _ _ hcl ih₁ ih₂ ha => ⟨(hO _ hcl).2.2, (ih₂ (ih₁ ha).2).2⟩)
      (fun _ _ hcl ha => ⟨hO _ hcl, ha⟩) h

theorem Good.sub_lt {σ : St} (hg : Good W top bottom O σ) {a b : Nat} (h : σ.sub a b) :
    a < W ∧ b < W := hg.bnd (.sub a b) h

theorem Good.edge_lt {σ : St} (hg : Good W top bottom O σ) {a r b : Nat} (h : σ.edge a r b) :
    a < W ∧ r < W ∧ b < W := hg.bnd (.edge a r b) h

theorem Good.der_sub_lt {σ : St} (hg : Good W top bottom O σ) {a b : Nat}
    (h : Sub top bottom O a b) (ha : a < W) : b < W :=
  (der_lt hg.topLt hg.botLt hg.ont).1 h ha

theorem Good.der_edge_lt {σ : St} (hg : Good W top bottom O σ) {a r b : Nat}
    (h : Edge top bottom O a r b) (ha : a < W) : r < W ∧ b < W :=
  (der_lt hg.topLt hg.botLt hg.ont).2 h ha

end Bounds

end ELCore
