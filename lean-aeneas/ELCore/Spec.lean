import ELCore.Abstract
import ELCore.Measure
import ELCore.Gen.Elcore

/-!
# Trait contracts and the main loop

The Aeneas translation `ELCore.Gen.Elcore` of `engine/src/elcore.rs` is
generic in three trait instances. This file states, as Lean propositions, the
contracts written on the Rust traits (`RulesOK`, `LabelsOK`, `LinksOK`); they
are the trusted interface to the hash-set implementations in
`elcomplete.rs`. Every contract is a total-correctness `spec` (the wrapper
returns and does not panic), relative to abstraction functions: the label
relation `sub`, the queue `queue`, the edge relation `edge`, the
propagation relation `prop`.

The main theorem of this file, `saturate_loop_inv`, is the loop rule: from an
invariant store, the translated `core_saturate` loop either runs forever or
returns an invariant store with an empty queue (partial correctness,
`dspec`), given that the two arms preserve goodness, only extend the store
and fire their rules (`ArmsOK`, proved in `Arms.lean`).
-/

namespace ELCore

open Aeneas Aeneas.Std Result ControlFlow
open elcore
open ContextCalculus.ELCompletion

/-- The concept id of `⊤` (`elcomplete::TOP`) and `⊥` (`CORE_BOTTOM`). -/
abbrev TOP : Nat := 0
abbrev BOT : Nat := 1

def toItem : elcore.CoreItem → Item
  | .Sub c d => .sub c.val d.val
  | .Edge c r d => .edge c.val r.val d.val

/-- The two components of an `[u32; 2]`. -/
def fst2 (x : Array U32 2#usize) : Nat := (x.val.getD 0 0#u32).val
def snd2 (x : Array U32 2#usize) : Nat := (x.val.getD 1 0#u32).val

/-- `s` lists exactly the naturals satisfying `P`. -/
def Lists (s : List U32) (P : Nat → Prop) : Prop := ∀ n, (∃ x ∈ s, x.val = n) ↔ P n

/-- `s` lists exactly the pairs satisfying `P`. -/
def Lists2 (s : List (Array U32 2#usize)) (P : Nat → Nat → Prop) : Prop :=
  ∀ a b, (∃ x ∈ s, fst2 x = a ∧ snd2 x = b) ↔ P a b

variable {R L K : Type} {W : Nat}

/-- Contract of `CoreRules` against the normal forms `O`. -/
structure RulesOK (I : elcore.CoreRules R) (rules : R) (O : Ontology Nat Nat) : Prop where
  nf1 : ∀ d, WP.spec (I.nf1_sups rules d) fun s => Lists s.val (fun e => Clause.nf1 d.val e ∈ O)
  nf2 : ∀ d, WP.spec (I.nf2_cands rules d) fun s =>
    Lists2 s.val (fun x e => Clause.nf2 d.val x e ∈ O ∨ Clause.nf2 x d.val e ∈ O) ∧
    (s.val.map fst2).Pairwise (· ≤ ·)
  nf5 : ∀ d, WP.spec (I.nf5 rules d) fun b => (b = true ↔ Clause.nf5 d.val ∈ O)
  nf3 : ∀ d, WP.spec (I.nf3_edges rules d) fun s =>
    Lists2 s.val (fun r f => Clause.nf3 d.val r f ∈ O)
  nf4 : ∀ d, WP.spec (I.nf4_axioms rules d) fun s =>
    Lists2 s.val (fun r e => Clause.nf4 r d.val e ∈ O)
  has_nf4 : WP.spec (I.has_nf4 rules) fun b => b = false → ∀ r f e, Clause.nf4 r f e ∉ O
  has_nf7 : WP.spec (I.has_nf7 rules) fun b => b = false → ∀ r s t, Clause.nf7 r s t ∉ O
  nf7 : ∀ r₁ r₂, WP.spec (I.nf7_sups rules r₁ r₂) fun s =>
    Lists s.val (fun t => Clause.nf7 r₁.val r₂.val t ∈ O)
  /-- `role_supers r` lies above `r`, contains every direct NF6 super-role,
  and contains `r` itself when `r` is the conclusion of a chain. -/
  roles : ∀ r, WP.spec (I.role_supers rules r) fun s =>
    (∀ x ∈ s.val, ∀ {a t}, Edge TOP BOT O a r.val t → Edge TOP BOT O a x.val t) ∧
    (∀ t, Clause.nf6 r.val t ∈ O → ∃ x ∈ s.val, x.val = t) ∧
    ((∃ r₁ r₂, Clause.nf7 r₁ r₂ r.val ∈ O) → ∃ x ∈ s.val, x.val = r.val)

/-- Contract of `CoreLabels`, for contexts below the table width `W` (the
Rust tables are vectors of length `W` indexed by the context; the worklist
is scheduled per context). -/
structure LabelsOK (W : Nat) (I : elcore.CoreLabels L) (sub : L → Nat → Nat → Prop)
    (queue : L → List Item) : Prop where
  pop : ∀ l, WP.spec (I.pop l) fun p =>
    sub p.2 = sub l ∧
    match p.1 with
    | none => queue l = [] ∧ queue p.2 = []
    | some it => (queue l).Perm (toItem it :: queue p.2)
  has_sub : ∀ l c d, c.val < W → WP.spec (I.has_sub l c d) fun b => (b = true ↔ sub l c.val d.val)
  add_sub : ∀ l c d, c.val < W → WP.spec (I.add_sub l c d) fun l' =>
    (∀ a b, sub l' a b ↔ sub l a b ∨ (a = c.val ∧ b = d.val)) ∧
    (sub l c.val d.val → queue l' = queue l) ∧
    (¬ sub l c.val d.val → queue l' = .sub c.val d.val :: queue l)
  push_edge_item : ∀ l c r d, c.val < W → WP.spec (I.push_edge_item l c r d) fun l' =>
    sub l' = sub l ∧ queue l' = .edge c.val r.val d.val :: queue l
  label_len : ∀ l c, c.val < W → WP.spec (I.label_len l c) fun _ => True
  label : ∀ l c, c.val < W → WP.spec (I.label l c) fun v => Lists v.val (sub l c.val)

/-- Contract of `CoreLinks`, for contexts below the table width `W` (the
edge table and the in-role lists are vectors indexed by the context; the
backward links and propagations are maps, defined everywhere). -/
structure LinksOK (W : Nat) (I : elcore.CoreLinks K) (edge : K → Nat → Nat → Nat → Prop)
    (prop : K → Nat → Nat → Nat → Prop) : Prop where
  insert_edge : ∀ k c r d, c.val < W → d.val < W → WP.spec (I.insert_edge k c r d) fun p =>
    (∀ a s t, edge p.2 a s t ↔ edge k a s t ∨ (a = c.val ∧ s = r.val ∧ t = d.val)) ∧
    prop p.2 = prop k ∧ (p.1 = true ↔ ¬ edge k c.val r.val d.val)
  parents : ∀ k c r, WP.spec (I.parents k c r) fun s =>
    Lists s.val (fun p => edge k p r.val c.val)
  in_roles : ∀ k c, c.val < W → WP.spec (I.in_roles k c) fun s =>
    ∀ p r, edge k p r c.val → ∃ x ∈ s.val, x.val = r
  out_edges : ∀ k d, d.val < W → WP.spec (I.out_edges k d) fun v => Lists2 v.val (edge k d.val)
  in_roles_vec : ∀ k c, c.val < W → WP.spec (I.in_roles_vec k c) fun v =>
    ∀ p r, edge k p r c.val → ∃ x ∈ v.val, x.val = r
  parents_vec : ∀ k c r, WP.spec (I.parents_vec k c r) fun v =>
    Lists v.val (fun p => edge k p r.val c.val)
  propagations : ∀ k d r, WP.spec (I.prop k d r) fun s => Lists s.val (prop k d.val r.val)
  push_prop : ∀ k c r e, WP.spec (I.push_prop k c r e) fun k' =>
    edge k' = edge k ∧
    (∀ a s x, prop k' a s x ↔ prop k a s x ∨ (a = c.val ∧ s = r.val ∧ x = e.val))

/-- The abstract store of a pair of Rust stores. -/
def stOf (sub : L → Nat → Nat → Prop) (queue : L → List Item)
    (edge : K → Nat → Nat → Nat → Prop) (prop : K → Nat → Nat → Nat → Prop)
    (l : L) (k : K) : St :=
  ⟨sub l, edge k, prop k, queue l⟩

section Main

variable {IR : elcore.CoreRules R} {IL : elcore.CoreLabels L} {IK : elcore.CoreLinks K}
  {rules : R} {O : Ontology Nat Nat}
  {sub : L → Nat → Nat → Prop} {queue : L → List Item}
  {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop}

/-- What each arm must do: from a good store in which the popped item is
stored, return a good extension that fires the item's rules. -/
def ArmOK (W : Nat) (O : Ontology Nat Nat) (sub : L → Nat → Nat → Prop) (queue : L → List Item)
    (edge : K → Nat → Nat → Nat → Prop) (prop : K → Nat → Nat → Nat → Prop)
    (i : Item) (l : L) (k : K) (m : Result (L × K)) : Prop :=
  Good W TOP BOT O (stOf sub queue edge prop l k) → (stOf sub queue edge prop l k).stored i →
  WP.spec m fun p =>
    Good W TOP BOT O (stOf sub queue edge prop p.1 p.2) ∧
    Grow (stOf sub queue edge prop l k) (stOf sub queue edge prop p.1 p.2) ∧
    Fires BOT O (stOf sub queue edge prop l k) i (stOf sub queue edge prop p.1 p.2)

structure ArmsOK (W : Nat) (IR : elcore.CoreRules R) (IL : elcore.CoreLabels L) (IK : elcore.CoreLinks K)
    (rules : R) (O : Ontology Nat Nat) (sub : L → Nat → Nat → Prop) (queue : L → List Item)
    (edge : K → Nat → Nat → Nat → Prop) (prop : K → Nat → Nat → Nat → Prop) : Prop where
  subArm : ∀ l k c d, ArmOK W O sub queue edge prop (.sub c.val d.val) l k
    (elcore.core_process_sub IR IL IK rules l k c d)
  edgeArm : ∀ l k c r d, ArmOK W O sub queue edge prop (.edge c.val r.val d.val) l k
    (elcore.core_process_edge IR IL IK rules l k c r d)

/-- Partial-correctness loop rule for Aeneas's `loop`. -/
theorem loop_dspec {α β : Type} (body : α → Result (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop)
    (hbody : ∀ x, inv x → WP.dspec (body x) fun r =>
      match r with
      | .done y => post y
      | .cont x' => inv x')
    (x : α) (hx : inv x) : WP.dspec (loop body x) post := by
  revert x
  refine loop.fixpoint_induct body (fun f => ∀ x, inv x → WP.dspec (f x) post) ?_ ?_
  · apply Lean.Order.admissible_pi; intro x
    apply Lean.Order.admissible_pi; intro _
    exact WP.dspec_func_admissible x post
  · intro f ih x hx
    simp only
    apply WP.dspec_bind (hbody x hx)
    intro r hr
    cases r with
    | cont x' => exact ih x' hr
    | done y => simpa using hr

/-- **The main loop, total.** From an invariant store, `core_saturate`
returns an invariant store with an empty queue. It terminates: every round
pops one item and the arm only adds facts below the width `W`, each queued
once, so `meas W` (unstored facts below `W` plus queue length) drops by one
per round. -/
theorem saturate_loop_inv (hL : LabelsOK W IL sub queue) (harms : ArmsOK W IR IL IK rules O sub queue edge prop)
    (l : L) (k : K) (hinv : Inv W TOP BOT O (stOf sub queue edge prop l k))
    (σI : St) (hσI : ∀ x, σI.stored x → (stOf sub queue edge prop l k).stored x) :
    WP.spec (elcore.core_saturate IR IL IK rules l k) fun p =>
      Inv W TOP BOT O (stOf sub queue edge prop p.1 p.2) ∧ queue p.1 = [] ∧
      ∀ x, σI.stored x → (stOf sub queue edge prop p.1 p.2).stored x := by
  unfold elcore.core_saturate elcore.core_saturate_loop
  refine loop.spec_decr_nat (fun p => meas W (stOf sub queue edge prop p.1 p.2))
    (fun p => Inv W TOP BOT O (stOf sub queue edge prop p.1 p.2) ∧
    ∀ x, σI.stored x → (stOf sub queue edge prop p.1 p.2).stored x) _ _ (l, k) ?_ ⟨hinv, hσI⟩
  rintro ⟨l, k⟩ ⟨hinv, hmono⟩
  unfold elcore.core_saturate_loop.body
  apply WP.spec_bind (hL.pop l)
  rintro ⟨o, l1⟩ ⟨hsub, hq⟩
  simp only at hsub hq ⊢
  have hst : ∀ x, (stOf sub queue edge prop l1 k).stored x ↔ (stOf sub queue edge prop l k).stored x := by
    intro x; cases x <;> simp [St.stored, stOf, hsub]
  -- the store right after the pop
  have hgood0 : Good W TOP BOT O (stOf sub queue edge prop l1 k) := by
    have hg := hinv.good
    refine ⟨?_, hg.propSound, ?_, fun x hx => hg.bnd x ((hst x).mp hx), hg.ont, hg.topLt, hg.botLt⟩
    · intro x hx; exact hg.sound x ((hst x).mp hx)
    · intro x hx
      cases o with
      | none => simp [stOf, hq.2] at hx
      | some it =>
        have hx' : x ∈ queue l := hq.mem_iff.mpr (List.mem_cons_of_mem _ hx)
        exact (hst x).mpr (hg.queued x hx')
  cases o with
  | none =>
    show WP.spec (ok (done (l1, k))) _
    rw [WP.spec_ok]
    have : stOf sub queue edge prop l1 k = stOf sub queue edge prop l k := by
      simp [stOf, hsub, hq.1, hq.2]
    show Inv W TOP BOT O (stOf sub queue edge prop l1 k) ∧ queue l1 = [] ∧
      ∀ x, σI.stored x → (stOf sub queue edge prop l1 k).stored x
    rw [this]; exact ⟨hinv, hq.2, hmono⟩
  | some it =>
    have hstored : (stOf sub queue edge prop l1 k).stored (toItem it) :=
      (hst _).mpr (hinv.good.queued _ (hq.mem_iff.mpr (List.mem_cons_self ..)))
    have hpop : meas W (stOf sub queue edge prop l1 k) + 1 = meas W (stOf sub queue edge prop l k) :=
      meas_pop (σ := stOf sub queue edge prop l k) hq hst
    have hpost : ∀ l2 k2, Good W TOP BOT O (stOf sub queue edge prop l2 k2) →
        Grow (stOf sub queue edge prop l1 k) (stOf sub queue edge prop l2 k2) →
        Fires BOT O (stOf sub queue edge prop l1 k) (toItem it) (stOf sub queue edge prop l2 k2) →
        (Inv W TOP BOT O (stOf sub queue edge prop l2 k2) ∧
        ∀ x, σI.stored x → (stOf sub queue edge prop l2 k2).stored x) ∧
        meas W (stOf sub queue edge prop l2 k2) < meas W (stOf sub queue edge prop l k) :=
      fun l2 k2 hg2 hgrow hfire =>
      ⟨⟨step_inv (σ0 := stOf sub queue edge prop l1 k) hinv hq (by simp [stOf, hsub]) rfl rfl
        hg2 hgrow hfire, fun x hx => hgrow.stored ((hst x).mpr (hmono x hx))⟩,
        by rw [meas_grow hgrow hg2.bnd]; omega⟩
    cases it with
    | Sub c d =>
      show WP.spec (do let (a, b) ← elcore.core_process_sub IR IL IK rules l1 k c d
                       ok (cont (a, b))) _
      apply WP.spec_bind (harms.subArm l1 k c d hgood0 hstored)
      rintro ⟨l2, k2⟩ ⟨hg2, hgrow, hfire⟩
      show WP.spec (ok (cont (l2, k2))) _
      rw [WP.spec_ok]
      exact hpost l2 k2 hg2 hgrow hfire
    | Edge c r d =>
      show WP.spec (do let (a, b) ← elcore.core_process_edge IR IL IK rules l1 k c r d
                       ok (cont (a, b))) _
      apply WP.spec_bind (harms.edgeArm l1 k c r d hgood0 hstored)
      rintro ⟨l2, k2⟩ ⟨hg2, hgrow, hfire⟩
      show WP.spec (ok (cont (l2, k2))) _
      rw [WP.spec_ok]
      exact hpost l2 k2 hg2 hgrow hfire

end Main

end ELCore
