import FlatCore.SparseSeed
import ContextCalculus.ELSparseHorn

/-!
# The existential test of `sparsecore.rs` against `ELSparseHorn.hasTarget`

`has_target_spec`: `sh_has_target` marks exactly the classes `x < n` with
`hasTarget sh E role filler x` of the Lean model `ELSparseHorn` (an
existential edge `s ⊑ ∃role.f` with `x ⊑* s` — through chains of such edges
for a transitive role — and `f ⊑* filler`), where `E` is the edge list the
reversed graph `P` represents (`PredOK`).
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {F : Type}

/-- The reversed graph `P` lists, on `0..n`, exactly the edges `E`. -/
structure PredOK (n : Nat) (E : List (Nat × Nat)) (P : Nat → List Nat) : Prop where
  pred : ∀ v, v < n → ∀ u, u ∈ P v ↔ (u, v) ∈ E
  bnd : ∀ e ∈ E, e.1 < n ∧ e.2 < n

theorem PredOK.pbnd {n : Nat} {E : List (Nat × Nat)} {P : Nat → List Nat} (hP : PredOK n E P) :
    ∀ v, v < n → ∀ w ∈ P v, w < n :=
  fun v hv w hw => (hP.bnd _ ((hP.pred v hv w).mp hw)).1

theorem flat_reach0 {n : Nat} {E : List (Nat × Nat)} {P : Nat → List Nat} (hP : PredOK n E P)
    {x t : Nat} (h : FlatReach E x t) : t < n → Reach0 P t x := by
  induction h with
  | refl => exact fun _ => Or.inl rfl
  | step hr he ih =>
      intro ht
      have hm := (hP.bnd _ he).1
      have hstep : Reach P _ _ := Relation.TransGen.single ((hP.pred _ ht _).mpr he)
      rcases ih hm with h | h
      · rw [h]; exact Or.inr hstep
      · exact Or.inr (Relation.TransGen.trans hstep h)

theorem reach0_flat {n : Nat} {E : List (Nat × Nat)} {P : Nat → List Nat} (hP : PredOK n E P)
    {s x : Nat} (hs : s < n) : Reach0 P s x ↔ FlatReach E x s := by
  refine ⟨?_, fun h => flat_reach0 hP h hs⟩
  rintro (rfl | h)
  · exact .refl _
  · induction h with
    | single hw => exact .step (.refl _) ((hP.pred _ hs _).mp hw)
    | tail hm hw ih =>
        have hmn := reach_lt hP.pbnd hs hm
        exact FlatReach.trans' (.step (.refl _) ((hP.pred _ hmn _).mp hw)) ih

/-! ## The model's data, read from the Rust slices -/

def exL (l : List sparsecore.SparseExistential) : List (Nat × Nat × Nat) :=
  l.map fun e => (e.sub.val, e.role.val, e.filler.val)

theorem hasTarget_iff (sh : SH) (G : List (Nat × Nat)) (ρ f x : Nat) :
    hasTarget sh G ρ f x = true ↔
      ∃ e ∈ sh.ex, e.2.1 = ρ ∧ FlatReach (chainGraph sh G ρ) x e.1 ∧ FlatReach G e.2.2 f := by
  simp only [hasTarget, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, reachB_iff]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩, h3⟩; exact ⟨e, he, h1, h2, h3⟩
  · rintro ⟨e, he, h1, h2, h3⟩; exact ⟨e, he, ⟨h1, h2⟩, h3⟩

theorem mem_chain (sh : SH) (G : List (Nat × Nat)) (ρ : Nat) (a b : Nat) :
    (a, b) ∈ chainGraph sh G ρ ↔
      (a, b) ∈ G ∨ (ρ ∈ sh.trans ∧ ∃ e ∈ sh.ex, e.2.1 = ρ ∧ e.1 = a ∧ e.2.2 = b) := by
  unfold chainGraph
  rw [List.mem_append]
  split
  · rename_i h
    simp only [List.mem_filterMap]
    constructor
    · rintro (h1 | ⟨e, he, h2⟩)
      · exact Or.inl h1
      · split at h2
        · simp only [Option.some.injEq, Prod.mk.injEq] at h2
          exact Or.inr ⟨h, e, he, by assumption, h2.1, h2.2⟩
        · cases h2
    · rintro (h1 | ⟨-, e, he, h2, h3, h4⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨e, he, by simp [h2, h3, h4]⟩
  · rename_i h
    simp only [List.not_mem_nil, or_false]
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨h2, -⟩)
      · exact h1
      · exact absurd h2 h

/-- Unmarked classes below `n`. -/
noncomputable def unm (n : Nat) (t : Slice Bool) : Nat :=
  ((Finset.range n).filter fun x => ¬ bm t x).card

theorem unm_lt {n : Nat} {t t' : Slice Bool} (hmono : ∀ x, bm t x → bm t' x) {w : Nat}
    (hw : w < n) (h1 : ¬ bm t w) (h2 : bm t' w) : unm n t' < unm n t := by
  unfold unm
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hmono x h)⟩
  · have : w ∈ (Finset.range n).filter fun x => ¬ bm t' x :=
      hsub (by simp [hw, h1])
    simp [h2] at this

section HT

variable {IG : flatcore.FlatGraph F} {g : F} {n : Nat} {P : Nat → List Nat}
  {E : List (Nat × Nat)} (sh : SH) (ex : Slice sparsecore.SparseExistential)
  (role filler : U32)

/-- The model's existential test, unfolded on the Rust edges. -/
def HT (x : Nat) : Prop :=
  ∃ e ∈ ex.val, e.role.val = role.val ∧
    FlatReach (chainGraph sh E role.val) x e.sub.val ∧ FlatReach E e.filler.val filler.val

/-- The classes below a seed: one existential edge, no chain. -/
def BaseT (x : Nat) : Prop :=
  ∃ e ∈ ex.val, e.role.val = role.val ∧ FlatReach E e.filler.val filler.val ∧
    FlatReach E x e.sub.val

def ChainClosed (t : Slice Bool) : Prop :=
  ∀ e ∈ ex.val, e.role.val = role.val → bm t e.filler.val → bm t e.sub.val

structure HInv (t : Slice Bool) (more : Bool) : Prop where
  len : t.length = n
  cl : Closed P n t
  sound : ∀ x, bm t x → HT (E := E) sh ex role filler x
  base : ∀ x, BaseT (E := E) ex role filler x → bm t x
  fix : more = false → ChainClosed ex role t

theorem flat_mono_chain (G : List (Nat × Nat)) (ρ : Nat) {x y : Nat} (h : FlatReach G x y) :
    FlatReach (chainGraph sh G ρ) x y :=
  FlatReach.mono (fun e he => by
    rcases e with ⟨a, b⟩; exact (mem_chain sh G ρ a b).mpr (Or.inl he)) h

theorem has_target_loop_spec (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (hex : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n)
    (hsx : sh.ex = exL ex.val) (htr : role.val ∈ sh.trans)
    (t : Slice Bool) (stack : alloc.vec.Vec U32) (more : Bool)
    (hI : HInv (P := P) (E := E) (n := n) sh ex role filler t more) :
    WP.spec (sparsecore.sh_has_target_loop IG g ex role t stack more) fun r =>
      HInv (P := P) (E := E) (n := n) sh ex role filler r.1 false := by
  unfold sparsecore.sh_has_target_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × alloc.vec.Vec U32 × Bool => 2 * unm n p.1 + (if p.2.2 then 1 else 0))
    (fun p => HInv (P := P) (E := E) (n := n) sh ex role filler p.1 p.2.2)
  · rintro ⟨t, stack, more⟩ hI
    simp only at hI ⊢
    unfold sparsecore.sh_has_target_loop.body
    cases more with
    | false => simp only [Bool.false_eq_true, if_false, WP.spec_ok]; exact hI
    | true =>
      simp only [if_true]
      apply WP.spec_bind (seed_spec ex role t t true stack (fun e he => by
        rw [hI.len]; exact ⟨(hex e he).2, (hex e he).1⟩))
      rintro ⟨sp, stack1⟩ ⟨hsp1, hsp2, hseed⟩
      simp only at hsp1 hsp2 hseed
      show WP.spec (if sp = 0#usize then ok (cont (t, stack1, false)) else _) _
      by_cases hsp0 : sp = 0#usize
      · subst hsp0
        rw [if_pos rfl, WP.spec_ok]
        refine ⟨⟨hI.len, hI.cl, hI.sound, hI.base, fun _ e he hr hf => ?_⟩, by simp⟩
        by_contra hs
        have := (hseed e.sub.val).mpr ⟨e, he, ⟨hr, hf, fun h => hs h.2⟩, rfl⟩
        simp at this
      · rw [if_neg hsp0]
        have hspv : sp.val ≠ 0 := fun h => hsp0 (UScalar.eq_of_val_eq (by simp [h]))
        apply WP.spec_bind (close_spec hG t hI.len hI.cl stack1 sp hsp1 (fun w hw => by
          obtain ⟨e, he, -, rfl⟩ := (hseed w).mp hw; exact (hex e he).1) (by
            have : ex.length = ex.val.length := rfl; omega))
        rintro ⟨t', stack2⟩ ⟨hl', hcl', hmk'⟩
        simp only at hl' hcl' hmk'
        show WP.spec (ok (cont (t', stack2, true))) _
        rw [WP.spec_ok]
        simp only
        -- a seed exists
        have hne : vals (stack1.val.take sp.val) ≠ [] := by
          intro h
          have : (vals (stack1.val.take sp.val)).length = sp.val := by
            simp [vals]; have : alloc.vec.Vec.length stack1 = stack1.val.length := rfl; omega
          rw [h] at this; simp at this; omega
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨e0, he0, ⟨-, -, hnot⟩, hw0⟩ := (hseed w).mp hw
        have hwn : ¬ bm t w := fun h => hnot ⟨rfl, hw0 ▸ h⟩
        have hw' : bm t' w := (hmk' w).mpr (Or.inr ⟨w, hw, Or.inl rfl⟩)
        refine ⟨⟨hl', hcl', ?_, fun x hx => (hmk' x).mpr (Or.inl (hI.base x hx)),
          fun h => by cases h⟩, ?_⟩
        · intro x hx
          rcases (hmk' x).mp hx with hx | ⟨s, hs, hr⟩
          · exact hI.sound x hx
          · obtain ⟨e, he, ⟨hro, hfi, -⟩, rfl⟩ := (hseed s).mp hs
            obtain ⟨e1, he1, hro1, hc1, hf1⟩ := hI.sound _ hfi
            have hxs : FlatReach E x e.sub.val := (reach0_flat hP (hex e he).1).mp hr
            refine ⟨e1, he1, hro1, ?_, hf1⟩
            have hedge : (e.sub.val, e.filler.val) ∈ chainGraph sh E role.val := by
              rw [mem_chain]
              refine Or.inr ⟨htr, (e.sub.val, e.role.val, e.filler.val), ?_, hro, rfl, rfl⟩
              rw [hsx]; exact List.mem_map.mpr ⟨e, he, rfl⟩
            exact FlatReach.trans' (flat_mono_chain sh E role.val hxs)
              (FlatReach.trans' (.step (.refl _) hedge) hc1)
        · have := unm_lt (fun x hx => (hmk' x).mpr (Or.inl hx))
            (by rw [← hw0]; exact (hex e0 he0).1) hwn hw'
          simp only [if_true]; omega
  · exact hI

/-- **The existential test.** -/
theorem has_target_spec (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (hex : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n)
    (hsx : sh.ex = exL ex.val) (trans : Slice U32) (hst : sh.trans = vals trans.val)
    (hf : filler.val < n) (t ft : Slice Bool) (ht : t.length = n) (hft : ft.length = n)
    (stack : alloc.vec.Vec U32) :
    WP.spec (sparsecore.sh_has_target IG g ex trans role filler t ft stack) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧
      ∀ x, bm r.1 x ↔ x < n ∧ hasTarget sh E role.val filler.val x = true := by
  unfold sparsecore.sh_has_target
  apply WP.spec_bind (reach_to_spec hG filler hf ft hft stack (by omega))
  rintro ⟨ft1, stack1⟩ ⟨hl1, -, hm1⟩
  simp only at hl1 hm1
  apply WP.spec_bind (fill_false_spec t)
  rintro t1 ⟨hlt1, hf1⟩
  apply WP.spec_bind (seed_spec ex role ft1 t1 false stack1 (fun e he => by
    rw [hl1, hlt1, ht]; exact ⟨(hex e he).2, (hex e he).1⟩))
  rintro ⟨sp, stack2⟩ ⟨hsp1, hsp2, hseed⟩
  simp only at hsp1 hsp2 hseed
  apply WP.spec_bind (close_spec hG t1 (by rw [hlt1, ht]) (fun u _ hu => absurd hu (hf1 u))
    stack2 sp hsp1 (fun w hw => by
      obtain ⟨e, he, -, rfl⟩ := (hseed w).mp hw; exact (hex e he).1) (by
        have : ex.length = ex.val.length := rfl; omega))
  rintro ⟨t2, stack3⟩ ⟨hl2, hcl2, hm2⟩
  simp only at hl2 hcl2 hm2
  -- the base set
  have hbase : ∀ x, bm t2 x ↔ BaseT (E := E) ex role filler x := by
    intro x
    rw [hm2]
    simp only [hf1, false_or, FromL]
    constructor
    · rintro ⟨s, hs, hr⟩
      obtain ⟨e, he, ⟨hro, hfi, -⟩, rfl⟩ := (hseed s).mp hs
      exact ⟨e, he, hro, (reach0_flat hP hf).mp ((hm1 _).mp hfi),
        (reach0_flat hP (hex e he).1).mp hr⟩
    · rintro ⟨e, he, hro, hfi, hxs⟩
      exact ⟨e.sub.val, (hseed _).mpr ⟨e, he, ⟨hro, (hm1 _).mpr ((reach0_flat hP hf).mpr hfi),
        by simp⟩, rfl⟩, (reach0_flat hP (hex e he).1).mpr hxs⟩
  have hHT : ∀ x, x < n → (hasTarget sh E role.val filler.val x = true ↔
      HT (E := E) sh ex role filler x) := by
    intro x _
    rw [hasTarget_iff, hsx]
    constructor
    · rintro ⟨e, he, h1, h2, h3⟩
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨e', he', h1, h2, h3⟩
    · rintro ⟨e, he, h1, h2, h3⟩
      exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, h1, h2, h3⟩
  apply WP.spec_bind (mem_spec trans role)
  rintro b hb
  -- completeness at a chain-closed, closed table containing the base
  have hcomp : ∀ t : Slice Bool, Closed P n t → ChainClosed ex role t →
      (∀ x, BaseT (E := E) ex role filler x → bm t x) →
      ∀ x, HT (E := E) sh ex role filler x → bm t x := by
    intro t hcl hcc hb x ⟨e, he, hro, hc, hfi⟩
    have hsub : bm t e.sub.val := hb _ ⟨e, he, hro, hfi, .refl _⟩
    have key : ∀ {a c : Nat}, FlatReach (chainGraph sh E role.val) a c → bm t c → bm t a := by
      intro a c h
      induction h with
      | refl => exact id
      | @step m y _ hedge ih =>
          intro hy
          apply ih
          rcases (mem_chain sh E role.val m y).mp hedge with h | ⟨-, e', he', h1, h2, h3⟩
          · have hy' : y < n := (hP.bnd _ h).2
            exact hcl y hy' hy m ((hP.pred y hy' m).mpr h)
          · rw [hsx] at he'
            obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
            simp only at h1 h2 h3
            rw [← h2]
            exact hcc e'' he'' (UScalar.eq_of_val_eq h1 ▸ rfl) (h3 ▸ hy)
    exact key hc hsub
  by_cases hbt : b = true
  · rw [if_pos hbt]
    have htr : role.val ∈ sh.trans := by rw [hst]; exact hb.mp hbt
    have hI0 : HInv (P := P) (E := E) (n := n) sh ex role filler t2 true := by
      refine ⟨hl2, hcl2, fun x hx => ?_, fun x hx => (hbase x).mpr hx, fun h => by cases h⟩
      obtain ⟨e, he, hro, hfi, hxs⟩ := (hbase x).mp hx
      exact ⟨e, he, hro, flat_mono_chain sh E role.val hxs, hfi⟩
    apply WP.spec_bind (has_target_loop_spec sh ex role filler hG hP hE hex hsx htr t2 stack3 true hI0)
    rintro ⟨t3, stack4⟩ hJ
    simp only at hJ
    show WP.spec (ok (t3, ft1, stack4)) _
    rw [WP.spec_ok]
    refine ⟨hJ.len, hl1, fun x => ⟨fun hx => ?_, fun ⟨hxn, hx⟩ => ?_⟩⟩
    · have hxn : x < n := hJ.len ▸ bm_lt hx
      exact ⟨hxn, (hHT x hxn).mpr (hJ.sound x hx)⟩
    · exact hcomp t3 hJ.cl (hJ.fix rfl) hJ.base x ((hHT x hxn).mp hx)
  · rw [if_neg hbt, WP.spec_ok]
    have hntr : role.val ∉ sh.trans := by
      rw [hst]; intro h; exact hbt (hb.mpr h)
    have hch : ∀ {a c : Nat}, FlatReach (chainGraph sh E role.val) a c ↔ FlatReach E a c := by
      intro a c
      constructor
      · intro h
        exact FlatReach.mono (fun e he => by
          rcases e with ⟨p, q⟩
          rcases (mem_chain sh E role.val p q).mp he with h | ⟨h, -⟩
          · exact h
          · exact absurd h hntr) h
      · exact flat_mono_chain sh E role.val
    refine ⟨hl2, hl1, fun x => ?_⟩
    rw [hbase]
    constructor
    · intro hx
      have hxn : x < n := hl2 ▸ bm_lt ((hbase x).mpr hx)
      refine ⟨hxn, (hHT x hxn).mpr ?_⟩
      obtain ⟨e, he, hro, hfi, hxs⟩ := hx
      exact ⟨e, he, hro, hch.mpr hxs, hfi⟩
    · rintro ⟨hxn, hx⟩
      obtain ⟨e, he, hro, hc, hfi⟩ := (hHT x hxn).mp hx
      exact ⟨e, he, hro, hfi, hch.mp hc⟩

end HT

end FlatCore
