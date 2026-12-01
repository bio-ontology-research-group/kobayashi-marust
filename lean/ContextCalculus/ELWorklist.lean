import ContextCalculus.ELReferenceSaturation

/-!
# A Rust-shaped ELC worklist, proved terminating and exact

`ELCompletion` defines the completion closure `Sub`/`Edge` of NF1–NF7 and
reflexive roles.  `ELReferenceSaturation.closure` computes it by running an
indexed worklist, *checking* the result for closure, and falling back to a
naive round-based saturation if the check declines.  This module removes the
check-and-fallback: it gives a worklist procedure with the same rule-firing
discipline as `run_inner` in `engine/src/elcomplete.rs` and proves, with no
runtime check,

* termination within an explicit number of iterations (`saturate_queue_nil`),
* that every stored fact is derivable (soundness),
* that the final store is closed under every rule on the context universe
  (completeness), hence
* the exact semantic taxonomy and inconsistency flag (`saturate_entails_iff`,
  `saturate_unsat_iff`), and
* exactness of the Rust-style published rows (`publishedSub_iff`).

## Correspondence with `run_inner`

| Rust (`elcomplete.rs`) | Lean (this file) |
|---|---|
| `Item::Sub(c,d)`, `Item::Edge(c,r,d)` | `Item.sub c d`, `Item.edge c r d` |
| `sub_super[c]`, `edges[c]` (sets) | `WS.facts` (one duplicate-free list) |
| `in_by_role[(d,r)]`, `in_roles[d]` | `parents`, `inEdges` (filters of `facts`) |
| `prop[(c,R)]` (ELK propagations) | `WS.prop` |
| `worklist` | `WS.queue` |
| `add_sub` / `add_edge` (insert, push if new) | `WS.add` |
| `Idx::rules_of(d)` (`nf1_sups`, `nf2_cand`, `bottom`, `nf3_edges`, `nf4_axioms`) | `nf1Sups`, `nf2Cands`, `Clause.nf5 d ∈ O`, `nf3Edges`, `nf4Axioms` |
| `nf7_by_pair`, `role_supers` | `nf7Sups`, `nf6Sups` |
| `init_state` + `seed_reflexive_edges` | `init` |
| Sub arm: NF1, NF2, NF5, NF3, ⊥ back-propagation, NF4 registration + join | `subConcls` and the `prop` registration in `process` |
| Edge arm: NF4 `prop` join, ⊥ check, NF7 both positions, role lift | `edgeConcls` |

Deliberate differences, each a data-refinement obligation for the later Rust
proof rather than a change of the computed fixpoint:

1. Rust closes the role hierarchy once (`role_sub`, `reflexive_closed`) and
   lifts an edge to every super-role at once; the model lifts one NF6 step per
   processed edge, so the closure arises through the queue.
2. Rust applies each conclusion to the store immediately while scanning; the
   model computes the conclusions of one item from the store as it was when
   the item was popped, then adds them.  Both add only derivable facts and at
   least the snapshot conclusions, which is all the invariant needs.
3. Rust does not seed the `⊥` context (`init_state` skips `BOTTOM`); the model
   seeds every context of the universe.  The two agree whenever no NF3 filler
   is `⊥`, which holds for every clause set the Rust frontend produces (an
   existential with filler `owl:Nothing` gets a definer with an empty head).
4. Sets are lists here; hash-set membership is list membership.
-/

namespace ContextCalculus.ELWorklist

open ContextCalculus.ELCompletion
open ContextCalculus.ELReference (clauseConcepts clauseRoles contextUniverse roleUniverse)

abbrev Ontology := ELCompletion.Ontology Nat Nat

/-- A worklist item and stored fact: a label fact `d ∈ L(c)` or an edge. -/
inductive Item where
  | sub (c d : Nat)
  | edge (c r d : Nat)
deriving DecidableEq, Repr

/-! ## Rule index (Rust `Idx`) -/

def nf1Sups (O : Ontology) (d : Nat) : List Nat :=
  O.filterMap fun
    | .nf1 a b => if a = d then some b else none
    | _ => none

def nf2Cands (O : Ontology) (d : Nat) : List (Nat × Nat) :=
  O.flatMap fun
    | .nf2 l r s => (if l = d then [(r, s)] else []) ++ (if r = d then [(l, s)] else [])
    | _ => []

def nf3Edges (O : Ontology) (d : Nat) : List (Nat × Nat) :=
  O.filterMap fun
    | .nf3 a r f => if a = d then some (r, f) else none
    | _ => none

def nf4Axioms (O : Ontology) (d : Nat) : List (Nat × Nat) :=
  O.filterMap fun
    | .nf4 r f s => if f = d then some (r, s) else none
    | _ => none

def nf6Sups (O : Ontology) (r : Nat) : List Nat :=
  O.filterMap fun
    | .nf6 a b => if a = r then some b else none
    | _ => none

def nf7Sups (O : Ontology) (r₁ r₂ : Nat) : List Nat :=
  O.filterMap fun
    | .nf7 a b c => if a = r₁ ∧ b = r₂ then some c else none
    | _ => none

def reflexiveRoles (O : Ontology) : List Nat :=
  O.filterMap fun
    | .reflexive r => some r
    | _ => none

theorem mem_nf1Sups {O : Ontology} {d b : Nat} :
    b ∈ nf1Sups O d ↔ Clause.nf1 d b ∈ O := by
  simp only [nf1Sups, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_nf2Cands {O : Ontology} {d o s : Nat} :
    (o, s) ∈ nf2Cands O d ↔ Clause.nf2 d o s ∈ O ∨ Clause.nf2 o d s ∈ O := by
  simp only [nf2Cands, List.mem_flatMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl hcl
    · exact Or.inr hcl
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

theorem mem_nf3Edges {O : Ontology} {d r f : Nat} :
    (r, f) ∈ nf3Edges O d ↔ Clause.nf3 d r f ∈ O := by
  simp only [nf3Edges, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_nf4Axioms {O : Ontology} {d r s : Nat} :
    (r, s) ∈ nf4Axioms O d ↔ Clause.nf4 r d s ∈ O := by
  simp only [nf4Axioms, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_nf6Sups {O : Ontology} {r s : Nat} :
    s ∈ nf6Sups O r ↔ Clause.nf6 r s ∈ O := by
  simp only [nf6Sups, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_nf7Sups {O : Ontology} {r₁ r₂ t : Nat} :
    t ∈ nf7Sups O r₁ r₂ ↔ Clause.nf7 r₁ r₂ t ∈ O := by
  simp only [nf7Sups, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_reflexiveRoles {O : Ontology} {r : Nat} :
    r ∈ reflexiveRoles O ↔ Clause.reflexive r ∈ O := by
  simp only [reflexiveRoles, List.mem_filterMap]
  constructor
  · rintro ⟨cl, hcl, h⟩
    cases cl <;> simp at h
    subst h
    exact hcl
  · intro h
    exact ⟨_, h, by simp⟩

/-! ## Store lookups (Rust `in_by_role`, `in_roles`, `edges[d]`, `prop`) -/

/-- Predecessors `p` with a stored edge `(p, s, c)` (Rust `in_by_role[(c,s)]`). -/
def parents (facts : List Item) (c s : Nat) : List Nat :=
  facts.filterMap fun
    | .edge p r t => if r = s ∧ t = c then some p else none
    | _ => none

/-- Stored edges into `c`, as `(source, role)` (Rust `in_roles` + `in_by_role`). -/
def inEdges (facts : List Item) (c : Nat) : List (Nat × Nat) :=
  facts.filterMap fun
    | .edge p r t => if t = c then some (p, r) else none
    | _ => none

/-- Stored edges out of `d`, as `(role, target)` (Rust `edges[d]`). -/
def outEdges (facts : List Item) (d : Nat) : List (Nat × Nat) :=
  facts.filterMap fun
    | .edge a r t => if a = d then some (r, t) else none
    | _ => none

/-- Registered propagations `prop[(d,r)]`. -/
def propOf (prop : List (Nat × Nat × Nat)) (d r : Nat) : List Nat :=
  prop.filterMap fun e => if e.1 = d ∧ e.2.1 = r then some e.2.2 else none

theorem mem_parents {facts : List Item} {c s p : Nat} :
    p ∈ parents facts c s ↔ Item.edge p s c ∈ facts := by
  simp only [parents, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_inEdges {facts : List Item} {c p r : Nat} :
    (p, r) ∈ inEdges facts c ↔ Item.edge p r c ∈ facts := by
  simp only [inEdges, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_outEdges {facts : List Item} {d r t : Nat} :
    (r, t) ∈ outEdges facts d ↔ Item.edge d r t ∈ facts := by
  simp only [outEdges, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_propOf {prop : List (Nat × Nat × Nat)} {d r e : Nat} :
    e ∈ propOf prop d r ↔ (d, r, e) ∈ prop := by
  simp only [propOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, c⟩, hx, h⟩
    simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, by simp⟩

/-! ## The worklist state and one step -/

structure WS where
  facts : List Item
  prop : List (Nat × Nat × Nat)
  queue : List Item

/-- Rust `add_sub` / `add_edge`: insert, and queue the item only if it is new. -/
def WS.add (ws : WS) (x : Item) : WS :=
  if x ∈ ws.facts then ws else { ws with facts := x :: ws.facts, queue := x :: ws.queue }

def WS.addAll (ws : WS) (xs : List Item) : WS := xs.foldl WS.add ws

/-- Conclusions of a popped `Sub(c,d)` item (Rust Sub arm, without the
propagation registration). -/
def subConcls (bottom : Nat) (O : Ontology) (facts : List Item) (c d : Nat) : List Item :=
  (nf1Sups O d).map (Item.sub c) ++
  ((nf2Cands O d).filter fun p => decide (Item.sub c p.1 ∈ facts)).map
    (fun p => Item.sub c p.2) ++
  (if Clause.nf5 d ∈ O then [Item.sub c bottom] else []) ++
  (nf3Edges O d).map (fun p => Item.edge c p.1 p.2) ++
  (if d = bottom then (inEdges facts c).map (fun p => Item.sub p.1 bottom) else []) ++
  (nf4Axioms O d).flatMap (fun p => (parents facts c p.1).map (fun q => Item.sub q p.2))

/-- Conclusions of a popped `Edge(c,r,d)` item (Rust Edge arm). -/
def edgeConcls (bottom : Nat) (O : Ontology) (facts : List Item)
    (prop : List (Nat × Nat × Nat)) (c r d : Nat) : List Item :=
  (propOf prop d r).map (Item.sub c) ++
  (if Item.sub d bottom ∈ facts then [Item.sub c bottom] else []) ++
  (outEdges facts d).flatMap (fun p => (nf7Sups O r p.1).map (fun t => Item.edge c t p.2)) ++
  (inEdges facts c).flatMap (fun p => (nf7Sups O p.2 r).map (fun t => Item.edge p.1 t d)) ++
  (nf6Sups O r).map (fun s => Item.edge c s d)

/-- Process one popped item. -/
def process (bottom : Nat) (O : Ontology) (ws : WS) : Item → WS
  | .sub c d =>
      let concls := subConcls bottom O ws.facts c d
      let ws := { ws with prop := (nf4Axioms O d).map (fun (p : Nat × Nat) => (c, p.1, p.2)) ++ ws.prop }
      ws.addAll concls
  | .edge c r d => ws.addAll (edgeConcls bottom O ws.facts ws.prop c r d)

/-- The main loop with an explicit iteration budget. -/
def loop (bottom : Nat) (O : Ontology) : Nat → WS → WS
  | 0, ws => ws
  | n + 1, ws =>
      match ws.queue with
      | [] => ws
      | i :: rest => loop bottom O n (process bottom O { ws with queue := rest } i)

/-- Rust `init_state` and `seed_reflexive_edges`, over every context of `U`. -/
def initItems (top : Nat) (O : Ontology) (U : List Nat) : List Item :=
  U.flatMap fun a =>
    Item.sub a a :: Item.sub a top :: (reflexiveRoles O).map (fun r => Item.edge a r a)

def init (top : Nat) (O : Ontology) (U : List Nat) : WS :=
  WS.addAll ⟨[], [], []⟩ (initItems top O U)

/-- Every fact the procedure can store over contexts `U` and roles `R`. -/
def univ (U R : List Nat) : List Item :=
  U.flatMap (fun a => U.map (Item.sub a)) ++
  U.flatMap (fun a => R.flatMap (fun r => U.map (Item.edge a r)))

/-- The iteration bound: number of possible facts. -/
def bound (U R : List Nat) : Nat := U.length * U.length + U.length * (R.length * U.length)

/-- The saturation: run the loop for `2 * bound + 1` iterations, which
`saturate_queue_nil` proves is enough to empty the queue. -/
def saturate (top bottom : Nat) (O : Ontology) (U : List Nat) : WS :=
  loop bottom O (2 * bound U (roleUniverse O) + 1) (init top O U)

/-! ## `add` / `addAll` bookkeeping -/

section AddLemmas

theorem add_facts_mono {ws : WS} {x y : Item} (h : y ∈ ws.facts) : y ∈ (ws.add x).facts := by
  unfold WS.add; split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem add_queue_mono {ws : WS} {x y : Item} (h : y ∈ ws.queue) : y ∈ (ws.add x).queue := by
  unfold WS.add; split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem add_mem_self (ws : WS) (x : Item) : x ∈ (ws.add x).facts := by
  unfold WS.add; split
  · assumption
  · exact List.mem_cons_self

theorem add_prop (ws : WS) (x : Item) : (ws.add x).prop = ws.prop := by
  unfold WS.add; split <;> rfl

theorem add_facts_cases {ws : WS} {x y : Item} (h : y ∈ (ws.add x).facts) :
    y ∈ ws.facts ∨ y = x := by
  unfold WS.add at h; split at h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem add_queue_cases {ws : WS} {x y : Item} (h : y ∈ (ws.add x).queue) :
    y ∈ ws.queue ∨ y = x := by
  unfold WS.add at h; split at h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem add_new_queued {ws : WS} {x y : Item} (h : y ∈ (ws.add x).facts) (hn : y ∉ ws.facts) :
    y ∈ (ws.add x).queue := by
  unfold WS.add at h ⊢; split at h
  · exact absurd h hn
  · rename_i hx
    simp only [if_neg hx]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact List.mem_cons_self
    · exact absurd h hn

theorem add_nodup {ws : WS} (x : Item) (h : ws.facts.Nodup) : (ws.add x).facts.Nodup := by
  unfold WS.add; split
  · exact h
  · rename_i hx
    exact List.nodup_cons.mpr ⟨hx, h⟩

theorem add_length (ws : WS) (x : Item) :
    (ws.add x).facts.length + ws.queue.length = ws.facts.length + (ws.add x).queue.length := by
  unfold WS.add; split
  · rfl
  · simp only [List.length_cons]; omega

theorem addAll_facts_mono {ws : WS} {xs : List Item} {y : Item} (h : y ∈ ws.facts) :
    y ∈ (ws.addAll xs).facts := by
  induction xs generalizing ws with
  | nil => exact h
  | cons x xs ih => exact ih (add_facts_mono h)

theorem addAll_queue_mono {ws : WS} {xs : List Item} {y : Item} (h : y ∈ ws.queue) :
    y ∈ (ws.addAll xs).queue := by
  induction xs generalizing ws with
  | nil => exact h
  | cons x xs ih => exact ih (add_queue_mono h)

theorem addAll_mem {ws : WS} {xs : List Item} {y : Item} (h : y ∈ xs) :
    y ∈ (ws.addAll xs).facts := by
  induction xs generalizing ws with
  | nil => cases h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with h | h
      · subst h
        show y ∈ ((ws.add y).addAll xs).facts
        exact addAll_facts_mono (add_mem_self ws y)
      · exact ih h

theorem addAll_prop (ws : WS) (xs : List Item) : (ws.addAll xs).prop = ws.prop := by
  induction xs generalizing ws with
  | nil => rfl
  | cons x xs ih => exact (ih (ws.add x)).trans (add_prop ws x)

theorem addAll_facts_cases {ws : WS} {xs : List Item} {y : Item}
    (h : y ∈ (ws.addAll xs).facts) : y ∈ ws.facts ∨ y ∈ xs := by
  induction xs generalizing ws with
  | nil => exact Or.inl h
  | cons x xs ih =>
      rcases ih h with h | h
      · rcases add_facts_cases h with h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem addAll_queue_cases {ws : WS} {xs : List Item} {y : Item}
    (h : y ∈ (ws.addAll xs).queue) : y ∈ ws.queue ∨ y ∈ xs := by
  induction xs generalizing ws with
  | nil => exact Or.inl h
  | cons x xs ih =>
      rcases ih h with h | h
      · rcases add_queue_cases h with h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem addAll_new_queued {ws : WS} {xs : List Item} {y : Item}
    (h : y ∈ (ws.addAll xs).facts) (hn : y ∉ ws.facts) : y ∈ (ws.addAll xs).queue := by
  induction xs generalizing ws with
  | nil => exact absurd h hn
  | cons x xs ih =>
      by_cases hy : y ∈ (ws.add x).facts
      · show y ∈ ((ws.add x).addAll xs).queue
        exact addAll_queue_mono (add_new_queued hy hn)
      · exact ih h hy

theorem addAll_nodup {ws : WS} {xs : List Item} (h : ws.facts.Nodup) :
    (ws.addAll xs).facts.Nodup := by
  induction xs generalizing ws with
  | nil => exact h
  | cons x xs ih => exact ih (add_nodup x h)

theorem addAll_length (ws : WS) (xs : List Item) :
    (ws.addAll xs).facts.length + ws.queue.length =
      ws.facts.length + (ws.addAll xs).queue.length := by
  induction xs generalizing ws with
  | nil => rfl
  | cons x xs ih =>
      have h1 := ih (ws.add x)
      have h2 := add_length ws x
      simp only [WS.addAll, List.foldl_cons] at h1 ⊢
      omega

end AddLemmas

/-! ## Invariants -/

section Invariants

variable (top bottom : Nat) (O : Ontology)

/-- The fact holds in the inductive completion closure. -/
def Derivable : Item → Prop
  | .sub a b => Sub top bottom O a b
  | .edge a r b => Edge top bottom O a r b

/-- The fact is over the context universe `U` and role universe `R`. -/
def InScope (U R : List Nat) : Item → Prop
  | .sub a b => a ∈ U ∧ b ∈ U
  | .edge a r b => a ∈ U ∧ r ∈ R ∧ b ∈ U

/-- A stored fact that has already been processed. -/
def Done (ws : WS) (x : Item) : Prop := x ∈ ws.facts ∧ x ∉ ws.queue

/-- Closure modulo the queue: every rule instance whose premises are all
processed has its conclusion stored, and every processed label fact has
registered its NF4 propagations. -/
structure ClosedMod (ws : WS) : Prop where
  nf1 : ∀ {a s t}, Done ws (.sub a s) → Clause.nf1 s t ∈ O → Item.sub a t ∈ ws.facts
  nf2 : ∀ {a l r t}, Done ws (.sub a l) → Done ws (.sub a r) → Clause.nf2 l r t ∈ O →
    Item.sub a t ∈ ws.facts
  nf5 : ∀ {a s}, Done ws (.sub a s) → Clause.nf5 s ∈ O → Item.sub a bottom ∈ ws.facts
  nf4 : ∀ {a r t f s}, Done ws (.edge a r t) → Done ws (.sub t f) → Clause.nf4 r f s ∈ O →
    Item.sub a s ∈ ws.facts
  bot : ∀ {a r t}, Done ws (.edge a r t) → Done ws (.sub t bottom) →
    Item.sub a bottom ∈ ws.facts
  nf3 : ∀ {a s r f}, Done ws (.sub a s) → Clause.nf3 s r f ∈ O → Item.edge a r f ∈ ws.facts
  nf6 : ∀ {a r t s}, Done ws (.edge a r t) → Clause.nf6 r s ∈ O → Item.edge a s t ∈ ws.facts
  nf7 : ∀ {a r m r₂ t s}, Done ws (.edge a r m) → Done ws (.edge m r₂ t) →
    Clause.nf7 r r₂ s ∈ O → Item.edge a s t ∈ ws.facts
  prop : ∀ {c x r e}, Done ws (.sub c x) → Clause.nf4 r x e ∈ O → (c, r, e) ∈ ws.prop

/-- The loop invariant. -/
structure Inv (U R : List Nat) (ws : WS) : Prop where
  nodup : ws.facts.Nodup
  queue_sub : ∀ x ∈ ws.queue, x ∈ ws.facts
  scope : ∀ x ∈ ws.facts, InScope U R x
  sound : ∀ x ∈ ws.facts, Derivable top bottom O x
  propSound : ∀ {c r e}, (c, r, e) ∈ ws.prop →
    ∃ x, Sub top bottom O c x ∧ Clause.nf4 r x e ∈ O
  seeded : ∀ a ∈ U, Item.sub a a ∈ ws.facts ∧ Item.sub a top ∈ ws.facts ∧
    ∀ r, Clause.reflexive r ∈ O → Item.edge a r a ∈ ws.facts
  closed : ClosedMod bottom O ws

/-- Requirements on the universes: they contain `top`, `bottom` and every
concept and role of the ontology. -/
structure Universe (U R : List Nat) : Prop where
  top : top ∈ U
  bottom : bottom ∈ U
  concepts : ∀ cl ∈ O, ∀ x ∈ clauseConcepts cl, x ∈ U
  roles : ∀ cl ∈ O, ∀ r ∈ clauseRoles cl, r ∈ R

/-- What processing the popped item `i` must achieve, stated against the store
`facts` at pop time: every rule instance with `i` as a premise and its other
premises stored (processed, for the NF4 propagation join) has its conclusion
in `C`. -/
structure Fires (ws : WS) (i : Item) (C : List Item) : Prop where
  nf1 : ∀ {a s t}, i = .sub a s → Clause.nf1 s t ∈ O → Item.sub a t ∈ C
  nf2l : ∀ {a l r t}, i = .sub a l → Item.sub a r ∈ ws.facts → Clause.nf2 l r t ∈ O →
    Item.sub a t ∈ C
  nf2r : ∀ {a l r t}, i = .sub a r → Item.sub a l ∈ ws.facts → Clause.nf2 l r t ∈ O →
    Item.sub a t ∈ C
  nf5 : ∀ {a s}, i = .sub a s → Clause.nf5 s ∈ O → Item.sub a bottom ∈ C
  nf4e : ∀ {a r t f s}, i = .edge a r t → Done ws (.sub t f) → Clause.nf4 r f s ∈ O →
    Item.sub a s ∈ C
  nf4s : ∀ {a r t f s}, i = .sub t f → Item.edge a r t ∈ ws.facts → Clause.nf4 r f s ∈ O →
    Item.sub a s ∈ C
  bote : ∀ {a r t}, i = .edge a r t → Item.sub t bottom ∈ ws.facts → Item.sub a bottom ∈ C
  bots : ∀ {a r t}, i = .sub t bottom → Item.edge a r t ∈ ws.facts → Item.sub a bottom ∈ C
  nf3 : ∀ {a s r f}, i = .sub a s → Clause.nf3 s r f ∈ O → Item.edge a r f ∈ C
  nf6 : ∀ {a r t s}, i = .edge a r t → Clause.nf6 r s ∈ O → Item.edge a s t ∈ C
  nf7a : ∀ {a r m r₂ t s}, i = .edge a r m → Item.edge m r₂ t ∈ ws.facts →
    Clause.nf7 r r₂ s ∈ O → Item.edge a s t ∈ C
  nf7b : ∀ {a r m r₂ t s}, i = .edge m r₂ t → Item.edge a r m ∈ ws.facts →
    Clause.nf7 r r₂ s ∈ O → Item.edge a s t ∈ C

end Invariants

section Step

variable {top bottom : Nat} {O : Ontology} {U R : List Nat}

/-- Generic step lemma: popping `i`, extending the propagations to `P` and
adding conclusions `C` that satisfy `Fires` preserves the invariant. -/
theorem step_inv {ws : WS} {i : Item} {rest : List Item}
    (hinv : Inv top bottom O U R ws) (hq : ws.queue = i :: rest)
    (P : List (Nat × Nat × Nat)) (C : List Item)
    (hPmono : ∀ e ∈ ws.prop, e ∈ P)
    (hPreg : ∀ {c x r e}, i = .sub c x → Clause.nf4 r x e ∈ O → (c, r, e) ∈ P)
    (hPsound : ∀ {c r e}, (c, r, e) ∈ P → ∃ x, Sub top bottom O c x ∧ Clause.nf4 r x e ∈ O)
    (hCsound : ∀ y ∈ C, Derivable top bottom O y)
    (hCscope : ∀ y ∈ C, InScope U R y)
    (hfire : Fires bottom O ws i C) :
    Inv top bottom O U R (WS.addAll { ws with queue := rest, prop := P } C) := by
  set ws1 : WS := { ws with queue := rest, prop := P } with hws1
  set ws' := ws1.addAll C with hws'
  have hfacts1 : ws1.facts = ws.facts := rfl
  have hqueue1 : ws1.queue = rest := rfl
  have hprop' : ws'.prop = P := addAll_prop ws1 C
  -- A fact processed after the step was stored before it and is not in `rest`.
  have hdone : ∀ {x}, Done ws' x → x ∈ ws.facts ∧ x ∉ rest := by
    intro x ⟨hx, hnq⟩
    have hold : x ∈ ws.facts := by
      by_contra hn
      exact hnq (addAll_new_queued hx (by simpa [hfacts1] using hn))
    exact ⟨hold, fun hr => hnq (addAll_queue_mono (by simpa [hqueue1] using hr))⟩
  have hdoneOld : ∀ {x}, Done ws' x → x ≠ i → Done ws x := by
    intro x hx hne
    obtain ⟨hf, hr⟩ := hdone hx
    refine ⟨hf, ?_⟩
    rw [hq]
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact hne h
    · exact hr h
  have hlift : ∀ {x}, x ∈ ws.facts → x ∈ ws'.facts := fun h => addAll_facts_mono h
  have hC : ∀ {x}, x ∈ C → x ∈ ws'.facts := fun h => addAll_mem h
  have hfacts : ∀ {x}, Done ws' x → x ∈ ws.facts := fun h => (hdone h).1
  have hcl := hinv.closed
  refine {
    nodup := addAll_nodup hinv.nodup
    queue_sub := ?_
    scope := ?_
    sound := ?_
    propSound := ?_
    seeded := ?_
    closed := ?_ }
  · intro x hx
    rcases addAll_queue_cases hx with h | h
    · exact hlift (hinv.queue_sub x (by rw [hq]; exact List.mem_cons_of_mem _ h))
    · exact hC h
  · intro x hx
    rcases addAll_facts_cases hx with h | h
    · exact hinv.scope x h
    · exact hCscope x h
  · intro x hx
    rcases addAll_facts_cases hx with h | h
    · exact hinv.sound x h
    · exact hCsound x h
  · intro c r e h
    rw [hprop'] at h
    exact hPsound h
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hinv.seeded a ha
    exact ⟨hlift h1, hlift h2, fun r hr => hlift (h3 r hr)⟩
  · refine {
      nf1 := ?_, nf2 := ?_, nf5 := ?_, nf4 := ?_, bot := ?_, nf3 := ?_,
      nf6 := ?_, nf7 := ?_, prop := ?_ }
    · intro a s t h hcl'
      by_cases hi : Item.sub a s = i
      · exact hC (hfire.nf1 hi.symm hcl')
      · exact hlift (hcl.nf1 (hdoneOld h hi) hcl')
    · intro a l r t hl hr hcl'
      by_cases hi : Item.sub a l = i
      · exact hC (hfire.nf2l hi.symm (hfacts hr) hcl')
      · by_cases hi' : Item.sub a r = i
        · exact hC (hfire.nf2r hi'.symm (hfacts hl) hcl')
        · exact hlift (hcl.nf2 (hdoneOld hl hi) (hdoneOld hr hi') hcl')
    · intro a s h hcl'
      by_cases hi : Item.sub a s = i
      · exact hC (hfire.nf5 hi.symm hcl')
      · exact hlift (hcl.nf5 (hdoneOld h hi) hcl')
    · intro a r t f s he hs hcl'
      by_cases hi : Item.edge a r t = i
      · have hs' : Done ws (.sub t f) := hdoneOld hs (by rw [← hi]; exact Item.noConfusion)
        exact hC (hfire.nf4e hi.symm hs' hcl')
      · by_cases hi' : Item.sub t f = i
        · exact hC (hfire.nf4s hi'.symm (hfacts he) hcl')
        · exact hlift (hcl.nf4 (hdoneOld he hi) (hdoneOld hs hi') hcl')
    · intro a r t he hs
      by_cases hi : Item.edge a r t = i
      · exact hC (hfire.bote hi.symm (hfacts hs))
      · by_cases hi' : Item.sub t bottom = i
        · exact hC (hfire.bots hi'.symm (hfacts he))
        · exact hlift (hcl.bot (hdoneOld he hi) (hdoneOld hs hi'))
    · intro a s r f h hcl'
      by_cases hi : Item.sub a s = i
      · exact hC (hfire.nf3 hi.symm hcl')
      · exact hlift (hcl.nf3 (hdoneOld h hi) hcl')
    · intro a r t s h hcl'
      by_cases hi : Item.edge a r t = i
      · exact hC (hfire.nf6 hi.symm hcl')
      · exact hlift (hcl.nf6 (hdoneOld h hi) hcl')
    · intro a r m r₂ t s h₁ h₂ hcl'
      by_cases hi : Item.edge a r m = i
      · exact hC (hfire.nf7a hi.symm (hfacts h₂) hcl')
      · by_cases hi' : Item.edge m r₂ t = i
        · exact hC (hfire.nf7b hi'.symm (hfacts h₁) hcl')
        · exact hlift (hcl.nf7 (hdoneOld h₁ hi) (hdoneOld h₂ hi') hcl')
    · intro c x r e h hcl'
      rw [hprop']
      by_cases hi : Item.sub c x = i
      · exact hPreg hi.symm hcl'
      · exact hPmono _ (hcl.prop (hdoneOld h hi) hcl')

/-- The conclusions of a label item are derivable and in scope. -/
theorem subConcls_good {ws : WS} {c d : Nat}
    (hinv : Inv top bottom O U R ws) (huniv : Universe top bottom O U R)
    (hcd : Sub top bottom O c d) (hc : c ∈ U) :
    ∀ y ∈ subConcls bottom O ws.facts c d,
      Derivable top bottom O y ∧ InScope U R y := by
  intro y hy
  simp only [subConcls, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_flatMap] at hy
  rcases hy with ((((h | h) | h) | h) | h) | h
  · obtain ⟨t, ht, rfl⟩ := h
    have hcl := mem_nf1Sups.mp ht
    exact ⟨Sub.nf1 hcd hcl, hc, huniv.concepts _ hcl t (by simp [clauseConcepts])⟩
  · obtain ⟨⟨o, t⟩, ⟨hm, hf⟩, rfl⟩ := h
    have hf' : Item.sub c o ∈ ws.facts := of_decide_eq_true hf
    have hco : Sub top bottom O c o := hinv.sound _ hf'
    rcases mem_nf2Cands.mp hm with hcl | hcl
    · exact ⟨Sub.nf2 hcd hco hcl, hc, huniv.concepts _ hcl t (by simp [clauseConcepts])⟩
    · exact ⟨Sub.nf2 hco hcd hcl, hc, huniv.concepts _ hcl t (by simp [clauseConcepts])⟩
  · by_cases h5 : Clause.nf5 d ∈ O
    · simp only [h5, if_true, List.mem_singleton] at h
      subst h
      exact ⟨Sub.nf5 hcd h5, hc, huniv.bottom⟩
    · simp [h5] at h
  · obtain ⟨⟨r, f⟩, hm, rfl⟩ := h
    have hcl := mem_nf3Edges.mp hm
    exact ⟨Edge.nf3 hcd hcl, hc, huniv.roles _ hcl r (by simp [clauseRoles]),
      huniv.concepts _ hcl f (by simp [clauseConcepts])⟩
  · by_cases hd : d = bottom
    · subst hd
      simp only [if_true, List.mem_map] at h
      obtain ⟨⟨p, r⟩, hm, rfl⟩ := h
      have he := mem_inEdges.mp hm
      have hder : Edge top d O p r c := hinv.sound _ he
      exact ⟨Sub.bottomEdge hder hcd, (hinv.scope _ he).1, huniv.bottom⟩
    · simp [hd] at h
  · obtain ⟨⟨r, s⟩, hm, hy⟩ := h
    obtain ⟨q, hq, rfl⟩ := hy
    have hcl := mem_nf4Axioms.mp hm
    have he := mem_parents.mp hq
    have hder : Edge top bottom O q r c := hinv.sound _ he
    exact ⟨Sub.nf4 hder hcd hcl, (hinv.scope _ he).1,
      huniv.concepts _ hcl s (by simp [clauseConcepts])⟩

theorem subConcls_fires {ws : WS} {c d : Nat} :
    Fires bottom O ws (.sub c d) (subConcls bottom O ws.facts c d) := by
  refine {
    nf1 := ?_, nf2l := ?_, nf2r := ?_, nf5 := ?_, nf4e := ?_, nf4s := ?_,
    bote := ?_, bots := ?_, nf3 := ?_, nf6 := ?_, nf7a := ?_, nf7b := ?_ }
  all_goals intros
  all_goals first
    | (rename_i h _; cases h; done)
    | (rename_i h _ _; cases h; done)
    | (rename_i h _ _ _; cases h; done)
    | skip
  · rename_i a s t h hcl
    cases h
    simp [subConcls, mem_nf1Sups, hcl]
  · rename_i a l r t h hf hcl
    cases h
    simp only [subConcls, List.mem_append, List.mem_map, List.mem_filter]
    left; left; left; left; right
    exact ⟨(r, t), ⟨mem_nf2Cands.mpr (Or.inl hcl), decide_eq_true hf⟩, rfl⟩
  · rename_i a l r t h hf hcl
    cases h
    simp only [subConcls, List.mem_append, List.mem_map, List.mem_filter]
    left; left; left; left; right
    exact ⟨(l, t), ⟨mem_nf2Cands.mpr (Or.inr hcl), decide_eq_true hf⟩, rfl⟩
  · rename_i a s h hcl
    cases h
    simp [subConcls, hcl]
  · rename_i a r t f s h he hcl
    cases h
    simp only [subConcls, List.mem_append, List.mem_flatMap, List.mem_map]
    right
    exact ⟨(r, s), mem_nf4Axioms.mpr hcl, a, mem_parents.mpr he, rfl⟩
  · rename_i a r t h he
    cases h
    simp only [subConcls, List.mem_append, if_true, List.mem_map]
    left; right
    exact ⟨(a, r), mem_inEdges.mpr he, rfl⟩
  · rename_i a s r f h hcl
    cases h
    simp only [subConcls, List.mem_append, List.mem_map]
    left; left; right
    exact ⟨(r, f), mem_nf3Edges.mpr hcl, rfl⟩

/-- The conclusions of an edge item are derivable and in scope. -/
theorem edgeConcls_good {ws : WS} {c r d : Nat}
    (hinv : Inv top bottom O U R ws) (huniv : Universe top bottom O U R)
    (hcrd : Edge top bottom O c r d) (hc : c ∈ U) (hd : d ∈ U) :
    ∀ y ∈ edgeConcls bottom O ws.facts ws.prop c r d,
      Derivable top bottom O y ∧ InScope U R y := by
  intro y hy
  simp only [edgeConcls, List.mem_append, List.mem_map, List.mem_flatMap] at hy
  rcases hy with (((h | h) | h) | h) | h
  · obtain ⟨e, he, rfl⟩ := h
    obtain ⟨x, hdx, hcl⟩ := hinv.propSound (mem_propOf.mp he)
    exact ⟨Sub.nf4 hcrd hdx hcl, hc, huniv.concepts _ hcl e (by simp [clauseConcepts])⟩
  · by_cases hb : Item.sub d bottom ∈ ws.facts
    · simp only [hb, if_true, List.mem_singleton] at h
      subst h
      exact ⟨Sub.bottomEdge hcrd (hinv.sound _ hb), hc, huniv.bottom⟩
    · simp [hb] at h
  · obtain ⟨⟨r₂, t⟩, hm, hy⟩ := h
    obtain ⟨s, hs, rfl⟩ := hy
    have he := mem_outEdges.mp hm
    have hcl := mem_nf7Sups.mp hs
    have hder : Edge top bottom O d r₂ t := hinv.sound _ he
    exact ⟨Edge.nf7 hcrd hder hcl, hc, huniv.roles _ hcl s (by simp [clauseRoles]),
      (hinv.scope _ he).2.2⟩
  · obtain ⟨⟨p, r₀⟩, hm, hy⟩ := h
    obtain ⟨s, hs, rfl⟩ := hy
    have he := mem_inEdges.mp hm
    have hcl := mem_nf7Sups.mp hs
    have hder : Edge top bottom O p r₀ c := hinv.sound _ he
    exact ⟨Edge.nf7 hder hcrd hcl, (hinv.scope _ he).1,
      huniv.roles _ hcl s (by simp [clauseRoles]), hd⟩
  · obtain ⟨s, hs, rfl⟩ := h
    have hcl := mem_nf6Sups.mp hs
    exact ⟨Edge.nf6 hcrd hcl, hc, huniv.roles _ hcl s (by simp [clauseRoles]), hd⟩

theorem edgeConcls_fires {ws : WS} {c r d : Nat}
    (hinv : Inv top bottom O U R ws) :
    Fires bottom O ws (.edge c r d) (edgeConcls bottom O ws.facts ws.prop c r d) := by
  refine {
    nf1 := ?_, nf2l := ?_, nf2r := ?_, nf5 := ?_, nf4e := ?_, nf4s := ?_,
    bote := ?_, bots := ?_, nf3 := ?_, nf6 := ?_, nf7a := ?_, nf7b := ?_ }
  all_goals intros
  all_goals first
    | (rename_i h _; cases h; done)
    | (rename_i h _ _; cases h; done)
    | (rename_i h _ _ _; cases h; done)
    | skip
  · rename_i a r' t f s h hdone hcl
    cases h
    have hp := hinv.closed.prop hdone hcl
    simp only [edgeConcls, List.mem_append, List.mem_map]
    left; left; left; left
    exact ⟨s, mem_propOf.mpr hp, rfl⟩
  · rename_i a r' t h hb
    cases h
    simp [edgeConcls, hb]
  · rename_i a r' t s h hcl
    cases h
    simp only [edgeConcls, List.mem_append, List.mem_map]
    right
    exact ⟨s, mem_nf6Sups.mpr hcl, rfl⟩
  · rename_i a r' m r₂ t s h he hcl
    cases h
    simp only [edgeConcls, List.mem_append, List.mem_flatMap, List.mem_map]
    left; left; right
    exact ⟨(r₂, t), mem_outEdges.mpr he, s, mem_nf7Sups.mpr hcl, rfl⟩
  · rename_i a r' m r₂ t s h he hcl
    cases h
    simp only [edgeConcls, List.mem_append, List.mem_flatMap, List.mem_map]
    left; right
    exact ⟨(a, r'), mem_inEdges.mpr he, s, mem_nf7Sups.mpr hcl, rfl⟩

/-- One iteration of the loop preserves the invariant. -/
theorem process_inv {ws : WS} {i : Item} {rest : List Item}
    (hinv : Inv top bottom O U R ws) (huniv : Universe top bottom O U R)
    (hq : ws.queue = i :: rest) :
    Inv top bottom O U R (process bottom O { ws with queue := rest } i) := by
  have hi : i ∈ ws.facts := hinv.queue_sub i (by rw [hq]; exact List.mem_cons_self)
  have hder := hinv.sound i hi
  have hsc := hinv.scope i hi
  cases i with
  | sub c d =>
      simp only [process]
      refine step_inv hinv hq _ _ (fun e he => List.mem_append_right _ he) ?_ ?_
        (fun y hy => (subConcls_good hinv huniv hder hsc.1 y hy).1)
        (fun y hy => (subConcls_good hinv huniv hder hsc.1 y hy).2)
        subConcls_fires
      · intro c' x r e h hcl
        cases h
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(r, e), mem_nf4Axioms.mpr hcl, rfl⟩)
      · intro c' r e h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨⟨r', e'⟩, hm, heq⟩ := List.mem_map.mp h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          exact ⟨d, hder, mem_nf4Axioms.mp hm⟩
        · exact hinv.propSound h
  | edge c r d =>
      simp only [process]
      exact step_inv hinv hq ws.prop _ (fun e he => he) (fun h => by cases h)
        hinv.propSound
        (fun y hy => (edgeConcls_good hinv huniv hder hsc.1 hsc.2.2 y hy).1)
        (fun y hy => (edgeConcls_good hinv huniv hder hsc.1 hsc.2.2 y hy).2)
        (edgeConcls_fires hinv)

theorem add_queue_length_ge (ws : WS) (x : Item) :
    ws.queue.length ≤ (ws.add x).queue.length := by
  unfold WS.add; split
  · exact Nat.le_refl _
  · simp only [List.length_cons]; omega

theorem addAll_queue_length_ge (ws : WS) (xs : List Item) :
    ws.queue.length ≤ (ws.addAll xs).queue.length := by
  induction xs generalizing ws with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (add_queue_length_ge ws x) (ih (ws.add x))

theorem process_queue_length_ge (ws : WS) (i : Item) :
    ws.queue.length ≤ (process bottom O ws i).queue.length := by
  cases i with
  | sub c d =>
      exact addAll_queue_length_ge
        { ws with prop := (nf4Axioms O d).map (fun (p : Nat × Nat) => (c, p.1, p.2)) ++ ws.prop } _
  | edge c r d => exact addAll_queue_length_ge _ _

theorem process_length (ws : WS) (i : Item) :
    (process bottom O ws i).facts.length + ws.queue.length =
      ws.facts.length + (process bottom O ws i).queue.length := by
  cases i with
  | sub c d => exact addAll_length _ _
  | edge c r d => exact addAll_length _ _

end Step

/-! ## Termination -/

section Termination

variable {top bottom : Nat} {O : Ontology} {U R : List Nat}

theorem length_flatMap_const {α β : Type} {f : α → List β} {k : Nat}
    (hf : ∀ a, (f a).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const hf l,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_univ (U R : List Nat) : (univ U R).length = bound U R := by
  unfold univ bound
  rw [List.length_append, length_flatMap_const (k := U.length) (fun _ => List.length_map ..),
    length_flatMap_const (k := R.length * U.length)]
  intro a
  exact length_flatMap_const (k := U.length) (fun _ => List.length_map ..) R

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, u, hl, hsub => by
      rcases List.nodup_cons.mp hl with ⟨ha_not_mem, has_nodup⟩
      have ha_u : a ∈ u := hsub a List.mem_cons_self
      have hsub_erase : ∀ x ∈ as, x ∈ u.erase a := by
        intro x hx
        have hne : x ≠ a := fun hEq => ha_not_mem (hEq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset has_nodup hsub_erase
      have hlen_erase := List.length_erase_of_mem ha_u
      have hpos := List.length_pos_of_mem ha_u
      simp only [List.length_cons]
      omega

theorem mem_univ {x : Item} : x ∈ univ U R ↔ InScope U R x := by
  cases x <;> simp [univ, InScope]

/-- Pigeonhole: a duplicate-free store over the universes has at most
`bound U R` facts. -/
theorem facts_length_le {ws : WS} (hinv : Inv top bottom O U R ws) :
    ws.facts.length ≤ bound U R := by
  rw [← length_univ]
  exact nodup_length_le_of_subset hinv.nodup fun x hx => mem_univ.mpr (hinv.scope x hx)

/-- The termination measure: twice the number of facts not yet stored plus
the queue length. -/
def measure (U R : List Nat) (ws : WS) : Nat :=
  2 * (bound U R - ws.facts.length) + ws.queue.length

theorem measure_process_lt {ws : WS} {i : Item} {rest : List Item}
    (hinv : Inv top bottom O U R ws) (huniv : Universe top bottom O U R)
    (hq : ws.queue = i :: rest) :
    measure U R (process bottom O { ws with queue := rest } i) < measure U R ws := by
  set ws' := process bottom O { ws with queue := rest } i with hws'
  have hlen : ws'.facts.length + rest.length = ws.facts.length + ws'.queue.length :=
    process_length (bottom := bottom) (O := O) { ws with queue := rest } i
  have hle : ws'.facts.length ≤ bound U R := facts_length_le (process_inv hinv huniv hq)
  have hq' : ws.queue.length = rest.length + 1 := by rw [hq]; rfl
  have hmono : rest.length ≤ ws'.queue.length :=
    process_queue_length_ge (bottom := bottom) (O := O) { ws with queue := rest } i
  clear_value ws'
  unfold measure
  omega

/-- With budget above the measure, the loop ends with an empty queue and the
invariant. -/
theorem loop_spec (huniv : Universe top bottom O U R) :
    ∀ (n : Nat) (ws : WS), Inv top bottom O U R ws → measure U R ws < n →
      Inv top bottom O U R (loop bottom O n ws) ∧ (loop bottom O n ws).queue = []
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, ws, hinv, hlt => by
      unfold loop
      split
      · rename_i hq
        exact ⟨hinv, hq⟩
      · rename_i i rest hq
        exact loop_spec huniv n _ (process_inv hinv huniv hq)
          (Nat.lt_of_lt_of_le (measure_process_lt hinv huniv hq) (Nat.le_of_lt_succ hlt))

theorem init_inv (huniv : Universe top bottom O U R) :
    Inv top bottom O U R (init top O U) := by
  have hnew : ∀ {x}, ¬ Done (init top O U) x := by
    intro x ⟨hx, hnq⟩
    exact hnq (addAll_new_queued hx (List.not_mem_nil))
  have hmem : ∀ {x}, x ∈ initItems top O U → x ∈ (init top O U).facts :=
    fun h => addAll_mem h
  have hitems : ∀ x ∈ initItems top O U,
      Derivable top bottom O x ∧ InScope U R x := by
    intro x hx
    simp only [initItems, List.mem_flatMap, List.mem_cons, List.mem_map] at hx
    obtain ⟨a, ha, hx⟩ := hx
    rcases hx with rfl | rfl | ⟨r, hr, rfl⟩
    · exact ⟨Sub.refl a, ha, ha⟩
    · exact ⟨Sub.top a, ha, huniv.top⟩
    · have hcl := mem_reflexiveRoles.mp hr
      exact ⟨Edge.reflexive a hcl, ha, huniv.roles _ hcl r (by simp [clauseRoles]), ha⟩
  refine {
    nodup := addAll_nodup List.nodup_nil
    queue_sub := ?_
    scope := ?_
    sound := ?_
    propSound := ?_
    seeded := ?_
    closed := ?_ }
  · intro x hx
    rcases addAll_queue_cases hx with h | h
    · cases h
    · exact hmem h
  · intro x hx
    rcases addAll_facts_cases hx with h | h
    · cases h
    · exact (hitems x h).2
  · intro x hx
    rcases addAll_facts_cases hx with h | h
    · cases h
    · exact (hitems x h).1
  · intro c r e h
    rw [init, addAll_prop] at h
    cases h
  · intro a ha
    refine ⟨hmem ?_, hmem ?_, fun r hr => hmem ?_⟩
    · simp only [initItems, List.mem_flatMap]
      exact ⟨a, ha, List.mem_cons_self⟩
    · simp only [initItems, List.mem_flatMap]
      exact ⟨a, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · simp only [initItems, List.mem_flatMap]
      exact ⟨a, ha, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨r, mem_reflexiveRoles.mpr hr, rfl⟩))⟩
  · exact {
      nf1 := fun h => absurd h hnew, nf2 := fun h => absurd h hnew,
      nf5 := fun h => absurd h hnew, nf4 := fun h => absurd h hnew,
      bot := fun h => absurd h hnew, nf3 := fun h => absurd h hnew,
      nf6 := fun h => absurd h hnew, nf7 := fun h => absurd h hnew,
      prop := fun h => absurd h hnew }

theorem init_measure_lt (huniv : Universe top bottom O U R) :
    measure U R (init top O U) < 2 * bound U R + 1 := by
  have hlen := addAll_length ⟨[], [], []⟩ (initItems top O U)
  have hle := facts_length_le (init_inv huniv)
  simp only [List.length_nil] at hlen
  unfold measure init at *
  omega

end Termination

/-! ## Exactness -/

section Exact

variable {top bottom : Nat} {O : Ontology} {U : List Nat}

theorem mem_roleUniverse {O : Ontology} {cl : Clause Nat Nat} {r : Nat}
    (hcl : cl ∈ O) (hr : r ∈ clauseRoles cl) : r ∈ roleUniverse O :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨cl, hcl, hr⟩)

/-- The universe hypotheses for the role universe of the ontology. -/
def UniverseOK (top bottom : Nat) (O : Ontology) (U : List Nat) : Prop :=
  top ∈ U ∧ bottom ∈ U ∧ ∀ cl ∈ O, ∀ x ∈ clauseConcepts cl, x ∈ U

theorem UniverseOK.universe (h : UniverseOK top bottom O U) :
    Universe top bottom O U (roleUniverse O) :=
  ⟨h.1, h.2.1, h.2.2, fun _ hcl _ hr => mem_roleUniverse hcl hr⟩

/-- **Termination.** The loop empties the queue within `2 * bound + 1`
iterations, and the invariant holds at the end. -/
theorem saturate_spec (h : UniverseOK top bottom O U) :
    Inv top bottom O U (roleUniverse O) (saturate top bottom O U) ∧
      (saturate top bottom O U).queue = [] :=
  loop_spec h.universe _ _ (init_inv h.universe) (init_measure_lt h.universe)

theorem saturate_queue_nil (h : UniverseOK top bottom O U) :
    (saturate top bottom O U).queue = [] :=
  (saturate_spec h).2

/-- The abstract view of the final store. -/
def WS.toMat (ws : WS) : Materialization Nat Nat where
  sub a b := Item.sub a b ∈ ws.facts
  edge a r b := Item.edge a r b ∈ ws.facts

/-- **Completeness of the worklist.** The final store is closed under every
completion rule on the context universe. -/
theorem saturate_closedOn (h : UniverseOK top bottom O U) :
    ClosedStateOn (fun a => a ∈ U) (saturate top bottom O U).toMat top bottom O := by
  obtain ⟨hinv, hnil⟩ := saturate_spec h
  set ws := saturate top bottom O U
  have hd : ∀ {x}, x ∈ ws.facts → Done ws x := fun hx => ⟨hx, by rw [hnil]; exact List.not_mem_nil⟩
  have hc := hinv.closed
  exact {
    fillerIn := fun hcl => h.2.2 _ hcl _ (by simp [clauseConcepts])
    initRefl := fun a ha => (hinv.seeded a ha).1
    initTop := fun a ha => (hinv.seeded a ha).2.1
    closeNf1 := fun _ h₁ hcl => hc.nf1 (hd h₁) hcl
    closeNf2 := fun _ h₁ h₂ hcl => hc.nf2 (hd h₁) (hd h₂) hcl
    closeNf5 := fun _ h₁ hcl => hc.nf5 (hd h₁) hcl
    closeNf4 := fun _ _ h₁ h₂ hcl => hc.nf4 (hd h₁) (hd h₂) hcl
    closeBottomEdge := fun _ _ h₁ h₂ => hc.bot (hd h₁) (hd h₂)
    closeNf3 := fun _ h₁ hcl => hc.nf3 (hd h₁) hcl
    closeNf6 := fun _ h₁ hcl => hc.nf6 (hd h₁) hcl
    closeNf7 := fun _ _ h₁ h₂ hcl => hc.nf7 (hd h₁) (hd h₂) hcl
    closeReflexive := fun a {_} ha hcl => (hinv.seeded a ha).2.2 _ hcl }

/-- **Soundness of the worklist.** Every stored fact is derivable. -/
theorem saturate_sound (h : UniverseOK top bottom O U) :
    SoundState (saturate top bottom O U).toMat top bottom O := by
  obtain ⟨hinv, _⟩ := saturate_spec h
  exact ⟨fun hm => hinv.sound _ hm, fun hm => hinv.sound _ hm⟩

/-- The stored label of a context is exactly its derivable label. -/
theorem saturate_sub_iff (h : UniverseOK top bottom O U) {a b : Nat} (ha : a ∈ U) :
    Item.sub a b ∈ (saturate top bottom O U).facts ↔ Sub top bottom O a b :=
  sub_iff_of_exact_on (saturate_closedOn h) (saturate_sound h) ha

/-- The stored edges of a context are exactly its derivable edges. -/
theorem saturate_edge_iff (h : UniverseOK top bottom O U) {a r b : Nat} (ha : a ∈ U) :
    Item.edge a r b ∈ (saturate top bottom O U).facts ↔ Edge top bottom O a r b :=
  ⟨fun hm => (saturate_sound h).edgeSound hm,
    fun hd => ((saturate_closedOn h).edge_complete hd ha).1⟩

/-- **Exact taxonomy.** For every context of the universe, `a ⊑ b` is entailed
iff the final store labels `a` with `bottom` or with `b`. -/
theorem saturate_entails_iff (h : UniverseOK top bottom O U) {a : Nat} (ha : a ∈ U) (b : Nat) :
    EntailsSub (top := top) (bottom := bottom) O a b ↔
      Item.sub a bottom ∈ (saturate top bottom O U).facts ∨
        Item.sub a b ∈ (saturate top bottom O U).facts :=
  entails_iff_materialized_on (saturate_closedOn h) (saturate_sound h) ha

/-- **Exact inconsistency flag.** -/
theorem saturate_unsat_iff (h : UniverseOK top bottom O U) :
    Unsatisfiable (top := top) (bottom := bottom) O ↔
      Item.sub top bottom ∈ (saturate top bottom O U).facts :=
  unsat_iff_materialized_on (saturate_closedOn h) (saturate_sound h) h.1

end Exact

/-! ## Classification readout (Rust `classify_inner` output)

Rust publishes, for every context `c` other than `TOP` and `BOTTOM`, the row
`sub_super[c]` without `c` itself and `TOP`, printing `BOTTOM` as
`owl:Nothing`; the consumer reads `owl:Nothing` in the row of `c` as "`c` is
unsatisfiable, hence below every class".  The flag `inconsistent` is
`BOTTOM ∈ sub_super[TOP]`. -/

section Readout

/-- Rust `sub_super[c]`. -/
def labelOf (facts : List Item) (c : Nat) : List Nat :=
  facts.filterMap fun
    | .sub a d => if a = c then some d else none
    | _ => none

/-- The published row of `c`: its label without `c` and `top`. -/
def row (top : Nat) (facts : List Item) (c : Nat) : List Nat :=
  (labelOf facts c).filter fun d => decide (d ≠ c) && decide (d ≠ top)

/-- How a consumer reads `c ⊑ d` off the published inconsistency flag and the
published row `out` of `c`: an inconsistent ontology entails everything, a
class whose row holds `owl:Nothing` is below every class, and `c ⊑ c`,
`c ⊑ owl:Thing` are implicit.  The disjunct `c = bottom` only matters for a
requested class that the normalization identified with `bottom` (Rust prints
no row for it). -/
def readSub (flag : Bool) (top bottom : Nat) (out : List Nat) (c d : Nat) : Bool :=
  flag || decide (c = bottom) || decide (d = c) || decide (d = top) ||
    decide (bottom ∈ out) || decide (d ∈ out)

/-- The whole procedure on one normalized ontology: saturate over the context
universe of the requested names and the ontology. -/
def classify (top bottom : Nat) (named : List Nat) (O : Ontology) : WS :=
  saturate top bottom O (contextUniverse top bottom named O)

/-- Published rows, as Rust prints them (no row for `top` or `bottom`). -/
def rows (top bottom : Nat) (named : List Nat) (O : Ontology) : List (Nat × List Nat) :=
  let ws := classify top bottom named O
  ((contextUniverse top bottom named O).filter fun c => decide (c ≠ top) && decide (c ≠ bottom)).map
    fun c => (c, row top ws.facts c)

/-- Published inconsistency flag. -/
def inconsistent (top bottom : Nat) (named : List Nat) (O : Ontology) : Bool :=
  decide (Item.sub top bottom ∈ (classify top bottom named O).facts)

theorem mem_labelOf {facts : List Item} {c d : Nat} :
    d ∈ labelOf facts c ↔ Item.sub c d ∈ facts := by
  simp only [labelOf, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mem_row {top : Nat} {facts : List Item} {c d : Nat} :
    d ∈ row top facts c ↔ Item.sub c d ∈ facts ∧ d ≠ c ∧ d ≠ top := by
  simp [row, mem_labelOf]

theorem universeOK_contextUniverse (top bottom : Nat) (named : List Nat) (O : Ontology) :
    UniverseOK top bottom O (contextUniverse top bottom named O) :=
  ⟨ELReference.top_mem_contextUniverse top bottom named O,
    ELReference.bottom_mem_contextUniverse top bottom named O,
    fun _ hcl _ hx => ELReference.mem_universe_of_concept hcl hx⟩

variable {top bottom : Nat} {named : List Nat} {O : Ontology}

/-- **Inconsistency flag.** -/
theorem inconsistent_iff :
    inconsistent top bottom named O = true ↔
      Unsatisfiable (top := top) (bottom := bottom) O := by
  rw [saturate_unsat_iff (universeOK_contextUniverse top bottom named O)]
  simp [inconsistent, classify]

theorem entailsSub_of_unsat {top bottom : Nat} {O : Ontology}
    (h : Unsatisfiable (top := top) (bottom := bottom) O) (c d : Nat) :
    EntailsSub (top := top) (bottom := bottom) O c d := by
  intro Domain I hI x _
  exact (@h Domain ⟨x⟩ I hI).elim

theorem entailsSub_bottom {top bottom : Nat} {O : Ontology} (d : Nat) :
    EntailsSub (top := top) (bottom := bottom) O bottom d :=
  fun I _ x hx => absurd hx (I.bottom_false x)

/-- **Readout exactness.**  For every context `c` of the universe (in
particular every requested name), the consumer's reading of the published
flag and row is exactly semantic subsumption. -/
theorem readSub_iff {c : Nat} (hc : c ∈ contextUniverse top bottom named O) (d : Nat) :
    readSub (inconsistent top bottom named O) top bottom
        (row top (classify top bottom named O).facts c) c d = true ↔
      EntailsSub (top := top) (bottom := bottom) O c d := by
  have h := universeOK_contextUniverse top bottom named O
  have hinv := (saturate_spec h).1
  have hflag := (inconsistent_iff (top := top) (bottom := bottom) (named := named) (O := O))
  rw [saturate_entails_iff h hc d]
  have hsound : Item.sub c bottom ∈ (classify top bottom named O).facts ∨
      Item.sub c d ∈ (classify top bottom named O).facts →
      EntailsSub (top := top) (bottom := bottom) O c d :=
    (saturate_entails_iff h hc d).mpr
  simp only [classify] at hsound hflag ⊢
  set facts := (saturate top bottom O (contextUniverse top bottom named O)).facts
  have hrefl : Item.sub c c ∈ facts := (hinv.seeded c hc).1
  have htop : Item.sub c top ∈ facts := (hinv.seeded c hc).2.1
  have hcomp := (saturate_entails_iff h hc d).mp
  simp only [readSub, Bool.or_eq_true, decide_eq_true_eq, mem_row]
  constructor
  · rintro (((((hf | hcb) | rfl) | rfl) | ⟨hb, _⟩) | ⟨hd, _⟩)
    · exact hcomp (entailsSub_of_unsat (hflag.mp hf) c d)
    · subst hcb; exact hcomp (entailsSub_bottom d)
    · exact Or.inr hrefl
    · exact Or.inr htop
    · exact Or.inl hb
    · exact Or.inr hd
  · rintro (hb | hd)
    · by_cases hcb : c = bottom
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcb))))
      · by_cases htb : top = bottom
        · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))
          rw [inconsistent, decide_eq_true_eq]
          simp only [classify]
          have e := (hinv.seeded top h.1).1
          have heq : Item.sub top top = Item.sub top bottom := by rw [htb]
          exact heq ▸ e
        · exact Or.inl (Or.inr ⟨hb, Ne.symm hcb, Ne.symm htb⟩)
    · by_cases h1 : d = c
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      · by_cases h2 : d = top
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inr ⟨hd, h1, h2⟩

/-- **Unsatisfiable classes.** `owl:Nothing` appears in the row of `c` iff `c`
is semantically unsatisfiable. -/
theorem bottom_mem_row_iff (htb : top ≠ bottom) {c : Nat}
    (hc : c ∈ contextUniverse top bottom named O) (hcb : c ≠ bottom) :
    bottom ∈ row top (classify top bottom named O).facts c ↔
      EntailsSub (top := top) (bottom := bottom) O c bottom := by
  have h := universeOK_contextUniverse top bottom named O
  rw [saturate_entails_iff h hc bottom, mem_row, or_self]
  exact ⟨fun h => h.1, fun hb => ⟨hb, Ne.symm hcb, Ne.symm htb⟩⟩

/-- **Every published row is exact.** -/
theorem rows_exact {c : Nat} {out : List Nat}
    (hrow : (c, out) ∈ rows top bottom named O) (d : Nat) :
    readSub (inconsistent top bottom named O) top bottom out c d = true ↔
      EntailsSub (top := top) (bottom := bottom) O c d := by
  simp only [rows, List.mem_map, List.mem_filter, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at hrow
  obtain ⟨c', ⟨hc, _, hcb⟩, rfl, rfl⟩ := hrow
  exact readSub_iff hc d

/-- **Every requested class other than `top`/`bottom` has a published row.** -/
theorem rows_cover {c : Nat} (hc : c ∈ named) (hct : c ≠ top) (hcb : c ≠ bottom) :
    (c, row top (classify top bottom named O).facts c) ∈ rows top bottom named O := by
  simp only [rows, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨c, ⟨ELReference.mem_universe_of_named hc, hct, hcb⟩, rfl⟩

/-- **Equivalences.** Two classes are published as equivalent iff they are
semantically equivalent. -/
theorem readSub_equiv_iff {c d : Nat}
    (hc : c ∈ contextUniverse top bottom named O) (hd : d ∈ contextUniverse top bottom named O) :
    (readSub (inconsistent top bottom named O) top bottom
        (row top (classify top bottom named O).facts c) c d = true ∧
      readSub (inconsistent top bottom named O) top bottom
        (row top (classify top bottom named O).facts d) d c = true) ↔
      (EntailsSub (top := top) (bottom := bottom) O c d ∧
        EntailsSub (top := top) (bottom := bottom) O d c) := by
  rw [readSub_iff hc, readSub_iff hd]

end Readout

#print axioms saturate_queue_nil
#print axioms saturate_closedOn
#print axioms saturate_sound
#print axioms saturate_entails_iff
#print axioms saturate_unsat_iff
#print axioms readSub_iff
#print axioms rows_exact
#print axioms inconsistent_iff

end ContextCalculus.ELWorklist
