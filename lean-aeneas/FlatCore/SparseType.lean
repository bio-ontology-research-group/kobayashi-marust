import FlatCore.SparseUnion
import ContextCalculus.ELSparseHornABox

/-!
# ABox typing of the sparse-Horn reader (`sparsecore::sh_type`)

`type_spec` (total correctness; since the sixth session): from a table without marks and the
asserted classes `stack[..sp]`, if `sh_type` returns `true`, the returned
table's marks contain every asserted class, are closed under the (forward)
graph, under every conjunctive rule with a head and every mixed rule without
existential operands, and no headless rule has its body marked. That is the
hypothesis on the individuals' types of `ELSparseHorn.aboxModel_sat`
(`TyClosed` plus no clash), joined in `type_tyClosed`.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {F : Type}

/-- A conjunctive rule is satisfied by the marks of `t`. -/
def HornSat (t : Slice Bool) (r : sparsecore.SparseHornRule) : Prop :=
  ∀ hd : U32, r.head = some hd → (∀ b ∈ vals r.body.val, bm t b) → bm t hd.val

/-- A mixed rule without existential operands is satisfied by the marks of `t`. -/
def MixSat (t : Slice Bool) (r : sparsecore.SparseMixedRule) : Prop :=
  r.existential.val = [] → (∀ b ∈ vals r.named.val, bm t b) → bm t r.head.val

/-- The typing rules have their classes below `n`. -/
structure TRulesOK (n : Nat) (horn : Slice sparsecore.SparseHornRule)
    (mixed : Slice sparsecore.SparseMixedRule) : Prop where
  hornb : ∀ r ∈ horn.val, (∀ b ∈ vals r.body.val, b < n) ∧ ∀ hd : U32, r.head = some hd → hd.val < n
  mixedb : ∀ r ∈ mixed.val, (∀ b ∈ vals r.named.val, b < n) ∧ r.head.val < n

theorem mem_vals_iff {l : List U32} {x : Nat} : x ∈ vals l ↔ ∃ j, ∃ h : j < l.length, (l[j]).val = x := by
  unfold vals
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩

theorem all_marked_loop_spec (t : Slice Bool) (l : Slice U32) (hl : ∀ x ∈ vals l.val, x < t.length)
    (i : Usize) (hi : i.val ≤ l.length)
    (hpre : ∀ j, ∀ h : j < l.val.length, j < i.val → bm t (l.val[j]).val) :
    WP.spec (sparsecore.sh_all_marked_loop t l i) fun r => (r = true ↔ ∀ x ∈ vals l.val, bm t x) := by
  unfold sparsecore.sh_all_marked_loop
  apply loop.spec_decr_nat (fun j : Usize => l.length - j.val)
    (fun j => j.val ≤ l.length ∧ ∀ k, ∀ h : k < l.val.length, k < j.val → bm t (l.val[k]).val)
  · rintro j ⟨hj, hlo⟩
    unfold sparsecore.sh_all_marked_loop.body
    by_cases hlt : j < Slice.len l
    · have hlt' : j.val < l.length := by
        have : j.val < (Slice.len l).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec l j hlt')
      rintro y hy
      have hylt : y.val < t.length := hl _ (mem_vals_iff.mpr ⟨j.val, hlt', by rw [hy]⟩)
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize y (idx_max t hylt))
      rintro v hv
      have hvlen : v.val < t.length := by rw [hv]; exact hylt
      apply WP.spec_bind (Slice.index_usize_spec t v hvlen)
      rintro b hb
      by_cases hbt : b = true
      · have hm : bm t y.val := by
          rw [← hv]; exact (bm_iff_get t v.val hvlen).mpr (hb ▸ hbt)
        simp only [hbt, if_true]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
          have := Slice.length_ineq l; simp [Slice.length] at hlt' ⊢; scalar_tac))
        rintro j' hj'
        replace hj' : j'.val = j.val + 1 := by simpa using hj'
        rw [WP.spec_ok]; try dsimp only
        refine ⟨⟨by omega, fun k h hk => ?_⟩, by omega⟩
        by_cases hkj : k = j.val
        · subst hkj; rw [← hy]; exact hm
        · exact hlo k h (by omega)
      · have hnm : ¬ bm t y.val := by
          rw [← hv, bm_iff_get t v.val hvlen]; rw [← hb]; exact hbt
        simp only [hbt, Bool.false_eq_true, if_false, WP.spec_ok, false_iff]
        intro hall
        exact hnm (hall _ (mem_vals_iff.mpr ⟨j.val, hlt', by rw [hy]⟩))
    · have hge : ¬ j.val < l.length := by
        intro h; apply hlt
        show j.val < (Slice.len l).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]; try dsimp only
      simp only [true_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_vals_iff.mp hx
      exact hlo k hk (by simp [Slice.length] at hge; omega)
  · exact ⟨hi, hpre⟩

theorem all_marked_spec (t : Slice Bool) (l : Slice U32) (hl : ∀ x ∈ vals l.val, x < t.length) :
    WP.spec (sparsecore.sh_all_marked t l) fun r => (r = true ↔ ∀ x ∈ vals l.val, bm t x) := by
  unfold sparsecore.sh_all_marked
  exact all_marked_loop_spec t l hl 0#usize (by simp) (fun j _ hj => by simp at hj)

/-- What a scan step keeps of the stack: depth within the buffer, entries
below `n`. -/
def StkOK (n : Nat) (stack : alloc.vec.Vec U32) (k : Nat) : Prop :=
  k ≤ stack.length ∧ ∀ w ∈ vals (stack.val.take k), w < n

/-- The stack entries `stack[..k]` are unmarked in `t` (every head the scan
pushes is new; this gives the termination of `sh_type`). -/
def Fresh (t : Slice Bool) (stack : alloc.vec.Vec U32) (k : Nat) : Prop :=
  ∀ w ∈ vals (stack.val.take k), ¬ bm t w

theorem type_push_spec (t : Slice Bool) (n : Nat) (htn : t.length = n) (body : Slice U32)
    (hb : ∀ x ∈ vals body.val, x < n) (head : U32) (hh : head.val < n)
    (stack : alloc.vec.Vec U32) (k : Usize) (hk : StkOK n stack k.val) (hkmax : k.val < Usize.max)
    (hf : Fresh t stack k.val) :
    WP.spec (sparsecore.sh_type_push t body head stack k) fun r =>
      StkOK n r.2 r.1.val ∧ k.val ≤ r.1.val ∧ r.1.val ≤ k.val + 1 ∧
      (r.1.val = k.val → (bm t head.val ∨ ¬ ∀ x ∈ vals body.val, bm t x)) ∧
      Fresh t r.2 r.1.val := by
  unfold sparsecore.sh_type_push
  have hlen : head.val < t.length := by rw [htn]; exact hh
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize head (idx_max t hlen))
  rintro v hv
  have hvlen : v.val < t.length := by rw [hv]; exact hlen
  apply WP.spec_bind (Slice.index_usize_spec t v hvlen)
  rintro b hbv
  by_cases hbt : b = true
  · have hm : bm t head.val := by
      rw [← hv]; exact (bm_iff_get t v.val hvlen).mpr (hbv ▸ hbt)
    simp only [hbt, if_true, WP.spec_ok]
    exact ⟨hk, le_refl _, by omega, fun _ => Or.inl hm, hf⟩
  · simp only [hbt, Bool.false_eq_true, if_false]
    apply WP.spec_bind (all_marked_spec t body (fun x hx => by rw [htn]; exact hb x hx))
    rintro a ha
    by_cases hat : a = true
    · simp only [hat, if_true]
      apply WP.spec_bind (buf_put_spec stack k head hk.1 hkmax)
      rintro st1 ⟨htake, hl1, -⟩
      apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
      rintro k1 hk1
      replace hk1 : k1.val = k.val + 1 := by simpa using hk1
      rw [WP.spec_ok]; try dsimp only
      refine ⟨⟨by rw [hk1]; exact hl1, fun w hw => ?_⟩, by omega, by omega, fun h => by omega,
        fun w hw => ?_⟩
      rotate_left
      · rw [hk1, htake] at hw
        simp only [vals, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hf w hw
        · intro hm
          rw [← hv] at hm
          apply hbt
          rw [hbv]; exact (bm_iff_get t v.val hvlen).mp hm
      rw [hk1, htake] at hw
      simp only [vals, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hk.2 w hw
      · exact hh
    · simp only [hat, Bool.false_eq_true, if_false, WP.spec_ok]
      refine ⟨hk, le_refl _, by omega, fun _ => Or.inr fun hall => hat (ha.mpr hall), hf⟩

theorem type_horn_spec (t : Slice Bool) (n : Nat) (htn : t.length = n) (r : sparsecore.SparseHornRule)
    (hr : (∀ b ∈ vals r.body.val, b < n) ∧ ∀ hd : U32, r.head = some hd → hd.val < n)
    (stack : alloc.vec.Vec U32) (k : Usize) (hk : StkOK n stack k.val) (hkmax : k.val < Usize.max)
    (hf : Fresh t stack k.val) :
    WP.spec (sparsecore.sh_type_horn t r stack k) fun p =>
      StkOK n p.2 p.1.val ∧ k.val ≤ p.1.val ∧ p.1.val ≤ k.val + 1 ∧ (p.1.val = k.val → HornSat t r) ∧
      Fresh t p.2 p.1.val := by
  unfold sparsecore.sh_type_horn
  rcases hhd : r.head with _ | hd
  · simp only [WP.spec_ok]
    exact ⟨hk, le_refl _, by omega, (fun _ hd' h => by rw [hhd] at h; cases h), hf⟩
  · simp only
    apply WP.spec_mono (type_push_spec t n htn (alloc.vec.Vec.deref r.body)
      (by rw [deref_val]; exact hr.1) hd (hr.2 hd hhd) stack k hk hkmax hf)
    rintro ⟨k1, st1⟩ ⟨h1, h1', h2, h3, h4⟩
    refine ⟨h1, h1', h2, fun he hd' hsome hbody => ?_, h4⟩
    rw [hhd] at hsome; cases hsome
    rcases h3 he with h | h
    · exact h
    · exact absurd (by rw [deref_val]; exact hbody) h

theorem type_mixed_spec (t : Slice Bool) (n : Nat) (htn : t.length = n) (r : sparsecore.SparseMixedRule)
    (hr : (∀ b ∈ vals r.named.val, b < n) ∧ r.head.val < n)
    (stack : alloc.vec.Vec U32) (k : Usize) (hk : StkOK n stack k.val) (hkmax : k.val < Usize.max)
    (hf : Fresh t stack k.val) :
    WP.spec (sparsecore.sh_type_mixed t r stack k) fun p =>
      StkOK n p.2 p.1.val ∧ k.val ≤ p.1.val ∧ p.1.val ≤ k.val + 1 ∧ (p.1.val = k.val → MixSat t r) ∧
      Fresh t p.2 p.1.val := by
  unfold sparsecore.sh_type_mixed
  by_cases h0 : alloc.vec.Vec.len r.existential = 0#usize
  · rw [if_pos h0]
    apply WP.spec_mono (type_push_spec t n htn (alloc.vec.Vec.deref r.named)
      (by rw [deref_val]; exact hr.1) r.head hr.2 stack k hk hkmax hf)
    rintro ⟨k1, st1⟩ ⟨h1, h1', h2, h3, h4⟩
    refine ⟨h1, h1', h2, fun he _ hbody => ?_, h4⟩
    rcases h3 he with h | h
    · exact h
    · exact absurd (by rw [deref_val]; exact hbody) h
  · rw [if_neg h0, WP.spec_ok]; try dsimp only
    refine ⟨hk, le_refl _, by omega, fun _ hnil _ => ?_, hf⟩
    apply absurd _ h0
    apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val]; simp [hnil]

theorem type_heads_spec (t : Slice Bool) (n : Nat) (htn : t.length = n)
    (horn : Slice sparsecore.SparseHornRule) (mixed : Slice sparsecore.SparseMixedRule)
    (hR : TRulesOK n horn mixed) (hcap : horn.length + mixed.length < Usize.max)
    (stack : alloc.vec.Vec U32) :
    WP.spec (sparsecore.sh_type_heads t horn mixed stack) fun p =>
      StkOK n p.2 p.1.val ∧ p.1.val ≤ horn.length + mixed.length ∧
      (p.1.val = 0 → (∀ r ∈ horn.val, HornSat t r) ∧ ∀ r ∈ mixed.val, MixSat t r) ∧
      Fresh t p.2 p.1.val := by
  unfold sparsecore.sh_type_heads
  -- the conjunctive rules
  have h0 : WP.spec (sparsecore.sh_type_heads_loop0 t horn stack 0#usize 0#usize) fun p =>
      StkOK n p.1 p.2.val ∧ p.2.val ≤ horn.length ∧
      (p.2.val = 0 → ∀ r ∈ horn.val, HornSat t r) ∧ Fresh t p.1 p.2.val := by
    unfold sparsecore.sh_type_heads_loop0
    apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize × Usize => horn.length - p.2.2.val)
      (fun p => StkOK n p.1 p.2.1.val ∧ p.2.1.val ≤ p.2.2.val ∧ p.2.2.val ≤ horn.length ∧
        (p.2.1.val = 0 → ∀ j, ∀ h : j < horn.val.length, j < p.2.2.val → HornSat t horn.val[j]) ∧
        Fresh t p.1 p.2.1.val)
    · rintro ⟨st, k, i⟩ ⟨hst, hki, hi, hsat, hfr⟩
      simp only at hst hki hi hsat ⊢
      unfold sparsecore.sh_type_heads_loop0.body
      by_cases hlt : i < Slice.len horn
      · have hlt' : i.val < horn.length := by
          have : i.val < (Slice.len horn).val := hlt
          rwa [Slice.len_val] at this
        rw [if_pos hlt]
        apply WP.spec_bind (Slice.index_usize_spec horn i hlt')
        rintro rule hrule
        have hrmem : rule ∈ horn.val := by rw [hrule]; exact List.getElem_mem _
        apply WP.spec_bind (type_horn_spec t n htn rule (hR.hornb rule hrmem) st k hst (by omega) hfr)
        rintro ⟨k1, st1⟩ ⟨hst1, hk1', hk1, hs1, hf1⟩
        simp only at hst1 hk1' hk1 hs1
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        rintro i' hi'
        replace hi' : i'.val = i.val + 1 := by simpa using hi'
        rw [WP.spec_ok]; try dsimp only
        refine ⟨⟨hst1, by omega, by omega, fun hz j h hj => ?_, hf1⟩, by omega⟩
        have hk0 : k.val = 0 := by omega
        by_cases hji : j = i.val
        · subst hji; rw [← hrule]; exact hs1 (by omega)
        · exact hsat hk0 j h (by omega)
      · have hge : ¬ i.val < horn.length := by
          intro h; apply hlt
          show i.val < (Slice.len horn).val; rw [Slice.len_val]; exact h
        rw [if_neg hlt, WP.spec_ok]; try dsimp only
        refine ⟨hst, by omega, fun hz r hr => ?_, hfr⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        exact hsat hz j hj (by simp [Slice.length] at hge; omega)
    · exact ⟨⟨by simp, by simp [vals]⟩, by simp, by simp, fun _ j _ hj => by simp at hj,
        fun w hw => by simp [vals] at hw⟩
  apply WP.spec_bind h0
  rintro ⟨st0, k0⟩ ⟨hst0, hk0, hs0, hf0⟩
  simp only at hst0 hk0 hs0
  unfold sparsecore.sh_type_heads_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize × Usize => mixed.length - p.2.2.val)
    (fun p => StkOK n p.1 p.2.1.val ∧ p.2.1.val ≤ k0.val + p.2.2.val ∧ p.2.2.val ≤ mixed.length ∧
      (p.2.1.val = 0 → k0.val = 0 ∧
        ∀ j, ∀ h : j < mixed.val.length, j < p.2.2.val → MixSat t mixed.val[j]) ∧
      Fresh t p.1 p.2.1.val)
  · rintro ⟨st, k, i⟩ ⟨hst, hki, hi, hsat, hfr⟩
    simp only at hst hki hi hsat ⊢
    unfold sparsecore.sh_type_heads_loop1.body
    by_cases hlt : i < Slice.len mixed
    · have hlt' : i.val < mixed.length := by
        have : i.val < (Slice.len mixed).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec mixed i hlt')
      rintro rule hrule
      have hrmem : rule ∈ mixed.val := by rw [hrule]; exact List.getElem_mem _
      apply WP.spec_bind (type_mixed_spec t n htn rule (hR.mixedb rule hrmem) st k hst (by omega) hfr)
      rintro ⟨k1, st1⟩ ⟨hst1, hk1', hk1, hs1, hf1⟩
      simp only at hst1 hk1' hk1 hs1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]; try dsimp only
      refine ⟨⟨hst1, by omega, by omega, fun hz => ?_, hf1⟩, by omega⟩
      have hk0' : k.val = 0 := by omega
      refine ⟨(hsat hk0').1, fun j h hj => ?_⟩
      by_cases hji : j = i.val
      · subst hji; rw [← hrule]; exact hs1 (by omega)
      · exact (hsat hk0').2 j h (by omega)
    · have hge : ¬ i.val < mixed.length := by
        intro h; apply hlt
        show i.val < (Slice.len mixed).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]; try dsimp only
      refine ⟨hst, by omega, fun hz => ⟨hs0 (hsat hz).1, fun r hr => ?_⟩, hfr⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact (hsat hz).2 j hj (by simp [Slice.length] at hge; omega)
  · exact ⟨hst0, by simp, by simp, fun hz => ⟨hz, fun j _ hj => by simp at hj⟩, hf0⟩

theorem type_clash_spec (t : Slice Bool) (n : Nat) (htn : t.length = n)
    (horn : Slice sparsecore.SparseHornRule)
    (hb : ∀ r ∈ horn.val, ∀ b ∈ vals r.body.val, b < n) :
    WP.spec (sparsecore.sh_type_clash t horn) fun c =>
      (c = false → ∀ r ∈ horn.val, r.head = none → ¬ ∀ b ∈ vals r.body.val, bm t b) := by
  unfold sparsecore.sh_type_clash sparsecore.sh_type_clash_loop
  apply loop.spec_decr_nat (fun i : Usize => horn.length - i.val)
    (fun i => i.val ≤ horn.length ∧ ∀ j, ∀ h : j < horn.val.length, j < i.val →
      horn.val[j].head = none → ¬ ∀ b ∈ vals horn.val[j].body.val, bm t b)
  · rintro i ⟨hi, hlo⟩
    unfold sparsecore.sh_type_clash_loop.body
    by_cases hlt : i < Slice.len horn
    · have hlt' : i.val < horn.length := by
        have : i.val < (Slice.len horn).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec horn i hlt')
      rintro rule hrule
      have hrmem : rule ∈ horn.val := by rw [hrule]; exact List.getElem_mem _
      have hstep : ∀ i' : Usize, i'.val = i.val + 1 → (rule.head = none →
          ¬ ∀ b ∈ vals rule.body.val, bm t b) →
          (i'.val ≤ horn.length ∧ ∀ j, ∀ h : j < horn.val.length, j < i'.val →
            horn.val[j].head = none → ¬ ∀ b ∈ vals horn.val[j].body.val, bm t b) := by
        intro i' hi' hr
        refine ⟨by omega, fun j h hj => ?_⟩
        by_cases hji : j = i.val
        · subst hji; rw [← hrule]; exact hr
        · exact hlo j h (by omega)
      rcases hhd : rule.head with _ | hd
      · simp only
        apply WP.spec_bind (all_marked_spec t (alloc.vec.Vec.deref rule.body)
          (by rw [deref_val, htn]; exact hb rule hrmem))
        rintro a ha
        rw [deref_val] at ha
        by_cases hat : a = true
        · simp only [hat, if_true, WP.spec_ok]
          intro h; cases h
        · simp only [hat, Bool.false_eq_true, if_false]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
          have := Slice.length_ineq horn; simp [Slice.length] at hlt' ⊢; scalar_tac))
          rintro i' hi'
          replace hi' : i'.val = i.val + 1 := by simpa using hi'
          rw [WP.spec_ok]
          exact ⟨hstep i' hi' (fun _ hall => hat (ha.mpr hall)), by omega⟩
      · simp only
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
          have := Slice.length_ineq horn; simp [Slice.length] at hlt' ⊢; scalar_tac))
        rintro i' hi'
        replace hi' : i'.val = i.val + 1 := by simpa using hi'
        rw [WP.spec_ok]
        exact ⟨hstep i' hi' (fun h => by rw [hhd] at h; cases h), by omega⟩
    · have hge : ¬ i.val < horn.length := by
        intro h; apply hlt
        show i.val < (Slice.len horn).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      intro _ r hr hnone
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact hlo j hj (by simp [Slice.length] at hge; omega) hnone
  · exact ⟨by simp, fun j _ hj => by simp at hj⟩

/-- The postcondition of `sh_type` answering `true`. -/
structure TypePost (S : Nat → List Nat) (n : Nat) (l0 : List Nat)
    (horn : Slice sparsecore.SparseHornRule) (mixed : Slice sparsecore.SparseMixedRule)
    (t : Slice Bool) : Prop where
  len : t.length = n
  asserted : ∀ x ∈ l0, bm t x
  closed : Closed S n t
  hornSat : ∀ r ∈ horn.val, HornSat t r
  mixedSat : ∀ r ∈ mixed.val, MixSat t r
  noclash : ∀ r ∈ horn.val, r.head = none → ¬ ∀ b ∈ vals r.body.val, bm t b

/-- Unmarked classes below `n` (the measure of `sh_type`'s outer loop). -/
noncomputable def unmT (n : Nat) (t : Slice Bool) : Nat :=
  ((Finset.range n).filter fun x => ¬ bm t x).card

theorem unmT_lt {n : Nat} {t t' : Slice Bool} (hmono : ∀ x, bm t x → bm t' x) {w : Nat}
    (hw : w < n) (h0 : ¬ bm t w) (h1 : bm t' w) : unmT n t' < unmT n t := by
  unfold unmT
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hmono x h)⟩
  · have : w ∈ (Finset.range n).filter fun x => ¬ bm t' x :=
      hs (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hw, h0⟩)
    simp only [Finset.mem_filter] at this
    exact this.2 h1

/-- **ABox typing of one individual** (total correctness): `sh_type`
returns (its outer loop terminates: every round pushes only unmarked heads,
which the next closure marks, so the number of unmarked classes drops), and
if it answers `true` the returned table is a `TypePost` type. -/
theorem type_spec {IG : flatcore.FlatGraph F} {g : F} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (horn : Slice sparsecore.SparseHornRule)
    (mixed : Slice sparsecore.SparseMixedRule) (hR : TRulesOK n horn mixed)
    (t : Slice Bool) (ht : t.length = n) (h0 : ∀ x, ¬ bm t x)
    (stack : alloc.vec.Vec U32) (sp : Usize) (hsp : StkOK n stack sp.val)
    (hE : sp.val + horn.length + mixed.length + edges S n + n < Usize.max) :
    WP.spec (sparsecore.sh_type IG g horn mixed t stack sp) fun r =>
      r.1 = true → TypePost S n (vals (stack.val.take sp.val)) horn mixed r.2.1 := by
  unfold sparsecore.sh_type
  apply WP.spec_bind (close_spec hG t ht (fun u _ hu => absurd hu (h0 u))
    stack sp hsp.1 hsp.2 (by omega))
  rintro ⟨t1, st1⟩ ⟨hl1, hc1, hm1⟩
  simp only at hl1 hc1 hm1
  have has1 : ∀ x ∈ vals (stack.val.take sp.val), bm t1 x :=
    fun x hx => (hm1 x).mpr (Or.inr ⟨x, hx, Or.inl rfl⟩)
  apply WP.spec_bind (type_heads_spec t1 n hl1 horn mixed hR (by omega) st1)
  rintro ⟨k, st2⟩ ⟨hst2, hk2, hz2, hf2⟩
  simp only at hst2 hk2 hz2 hf2
  -- the loop: marks grow, stay closed; on exit every rule is satisfied
  apply WP.spec_bind (Pₘ := fun p : Slice Bool × alloc.vec.Vec U32 =>
    p.1.length = n ∧ (∀ x ∈ vals (stack.val.take sp.val), bm p.1 x) ∧ Closed S n p.1 ∧
      (∀ r ∈ horn.val, HornSat p.1 r) ∧ ∀ r ∈ mixed.val, MixSat p.1 r)
  · unfold sparsecore.sh_type_loop
    apply loop.spec_decr_nat (fun p : Slice Bool × alloc.vec.Vec U32 × Usize => unmT n p.1)
      (fun p : Slice Bool × alloc.vec.Vec U32 × Usize =>
      p.1.length = n ∧ (∀ x ∈ vals (stack.val.take sp.val), bm p.1 x) ∧ Closed S n p.1 ∧
        StkOK n p.2.1 p.2.2.val ∧ p.2.2.val ≤ horn.length + mixed.length ∧
        (p.2.2.val = 0 → (∀ r ∈ horn.val, HornSat p.1 r) ∧ ∀ r ∈ mixed.val, MixSat p.1 r) ∧
        Fresh p.1 p.2.1 p.2.2.val)
    · rintro ⟨tc, stc, kc⟩ ⟨hlc, hac, hcc, hstc, hkc, hzc, hfc⟩
      simp only at hlc hac hcc hstc hkc hzc hfc
      unfold sparsecore.sh_type_loop.body
      dsimp only
      by_cases hpos : kc > 0#usize
      · rw [if_pos hpos]
        have hkpos : 0 < kc.val := hpos
        apply WP.spec_bind (close_spec hG tc hlc hcc stc kc hstc.1 hstc.2 (by omega))
        rintro ⟨t3, st3⟩ ⟨hl3, hc3, hm3⟩
        simp only at hl3 hc3 hm3
        apply WP.spec_bind (type_heads_spec t3 n hl3 horn mixed hR (by omega) st3)
        rintro ⟨k4, st4⟩ ⟨hst4, hk4, hz4, hf4⟩
        simp only at hst4 hk4 hz4 hf4
        show WP.spec (ok (cont (t3, st4, k4))) _
        rw [WP.spec_ok]
        refine ⟨⟨hl3, fun x hx => (hm3 x).mpr (Or.inl (hac x hx)), hc3, hst4, hk4, hz4, hf4⟩, ?_⟩
        -- a pushed head was unmarked and is marked now
        have hne : vals (stc.val.take kc.val) ≠ [] := by
          intro h
          have h' : (stc.val.take kc.val).length = 0 := by
            simpa [vals] using congrArg List.length h
          rw [List.length_take] at h'
          have := hstc.1
          simp [alloc.vec.Vec.length] at this
          omega
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        exact unmT_lt (fun x hx => (hm3 x).mpr (Or.inl hx)) (hstc.2 w hw) (hfc w hw)
          ((hm3 w).mpr (Or.inr ⟨w, hw, Or.inl rfl⟩))
      · rw [if_neg hpos, WP.spec_ok]
        have hk0 : kc.val = 0 := by
          by_contra hne; apply hpos
          show (0#usize).val < kc.val; simp; omega
        exact ⟨hlc, hac, hcc, (hzc hk0).1, (hzc hk0).2⟩
    · exact ⟨hl1, has1, hc1, hst2, hk2, hz2, hf2⟩
  rintro ⟨t2, st3⟩ ⟨hl2, ha2, hc2, hh2, hmx2⟩
  simp only at hl2 ha2 hc2 hh2 hmx2
  apply WP.spec_bind (type_clash_spec t2 n hl2 horn (fun r hr => (hR.hornb r hr).1))
  rintro c hc
  rw [WP.spec_ok]
  intro hr
  have hcf : c = false := by simpa using hr
  exact ⟨hl2, ha2, hc2, hh2, hmx2, hc hcf⟩


/-! ## Joined to `ELSparseHornABox` -/

/-- The types `sh_type` returns are closed in the sense of the model. -/
theorem type_tyClosed {S : Nat → List Nat} {n : Nat} {l0 : List Nat}
    {horn : Slice sparsecore.SparseHornRule} {mixed : Slice sparsecore.SparseMixedRule}
    {t : Slice Bool} (hp : TypePost S n l0 horn mixed t) {sh : SH}
    (hh : sh.horn = hornL horn.val) (hm : sh.mixed = mixedL mixed.val)
    {E : List (Nat × Nat)} (hb : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hSE : ∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ E) :
    TyClosed sh E (bm t) ∧ ∀ h ∈ sh.horn, h.2 = none → ¬ ∀ b ∈ h.1, bm t b := by
  refine ⟨⟨fun e he h1 => ?_, fun h hh' hd hsome hbody => ?_, fun m hm' hex hn => ?_⟩, ?_⟩
  · exact hp.closed e.1 (hb e he).1 h1 e.2 ((hSE e.1 (hb e he).1 e.2).mpr he)
  · rw [hh] at hh'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh'
    simp only at hsome hbody
    rcases hrh : r.head with _ | hd'
    · rw [hrh] at hsome; cases hsome
    · rw [hrh] at hsome
      simp only [Option.map_some, Option.some.injEq] at hsome
      subst hsome
      exact hp.hornSat r hr hd' hrh hbody
  · rw [hm] at hm'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm'
    simp only at hex hn ⊢
    refine hp.mixedSat r hr ?_ hn
    simpa [vals2] using hex
  · intro h hh' hnone hbody
    rw [hh] at hh'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh'
    simp only [Option.map_eq_none_iff] at hnone hbody
    exact hp.noclash r hr hnone hbody

/-- **ABox typing joined to the model.** If the rounds answered (`SatPost`)
and every individual with a class assertion got a type from `sh_type`
answering `true` (`TypePost`, on the forward lists `S` of the final graph),
then the rule set with the ABox has the model `aboxModel` of
`ELSparseHornABox` (so `consistent: true` is right), and the published
reading of the rows is exactly `EntailsA`. The ABox guards of the reader
(`hexs`, `hmix`: the C5/C7 declines) are hypotheses. -/
theorem sparse_abox_exact {G : Type} {IS : sparsecore.SparseGraph G} {n K : Nat} {sh : SH}
    {g : G} (hwf : WF sh) (hV : sh.V = List.range n)
    (hpost : SatPost IS n K sh sh.E true g)
    {horn : Slice sparsecore.SparseHornRule} {mixed : Slice sparsecore.SparseMixedRule}
    (hh : sh.horn = hornL horn.val) (hm : sh.mixed = mixedL mixed.val) (ab : ABox)
    (hexs : ab.exs ≠ [] → sh.exr = [])
    (hmix : (∃ m ∈ sh.mixed, m.2.1 ≠ []) → ab.exs = [] ∧ ab.cls = []) :
    ∃ E : List (Nat × Nat), (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧
      ∀ S : Nat → List Nat, (∀ v, v < n → ∀ w, w ∈ S v ↔ (v, w) ∈ E) →
      ∀ T : Nat → Slice Bool, (∀ i ∈ ab.cls.map (·.1), ∃ l0, (∀ x ∈ asserted ab i, x ∈ l0) ∧
          TypePost S n l0 horn mixed (T i)) →
      SatA sh ab (aboxModel sh E ab (fun i a => i ∈ ab.cls.map (·.1) ∧ bm (T i) a)) Sum.inr ∧
      ∀ a b, a < n → ((a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ EntailsA sh ab a b) := by
  obtain ⟨E, P, hS, hsub, hsound, hadd, hcl⟩ := hpost rfl
  refine ⟨E, hS.pok.bnd, fun S hSE T hT => ?_⟩
  have hin : InV sh.V E := fun e he => by
    rw [hV, List.mem_range, List.mem_range]; exact hS.pok.bnd e he
  let T' : Nat → Nat → Prop := fun i a => i ∈ ab.cls.map (·.1) ∧ bm (T i) a
  have hTc : ∀ i, TyClosed sh E (T' i) ∧ ∀ h ∈ sh.horn, h.2 = none → ¬ ∀ b ∈ h.1, T' i b := by
    intro i
    by_cases hi : i ∈ ab.cls.map (·.1)
    · obtain ⟨l0, -, hp⟩ := hT i hi
      obtain ⟨⟨he, hhorn, hmx⟩, hncl⟩ := type_tyClosed hp hh hm hS.pok.bnd hSE
      refine ⟨⟨fun e hE h1 => ⟨hi, he e hE h1.2⟩, fun h hh' hd hs hb =>
        ⟨hi, hhorn h hh' hd hs fun b hb' => (hb b hb').2⟩, fun m hm' hex hn =>
        ⟨hi, hmx m hm' hex fun b hb' => (hn b hb').2⟩⟩, fun h hh' hnone hb =>
        hncl h hh' hnone fun b hb' => (hb b hb').2⟩
    · have hF : ∀ a, ¬ T' i a := fun a h => hi h.1
      refine ⟨⟨fun e _ h1 => absurd h1 (hF _), fun h hh' _ _ hb => ?_, fun m hm' hex hn => ?_⟩,
        fun h hh' _ hb => ?_⟩
      · obtain ⟨hne, _, _⟩ := hwf.horn _ hh'
        obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
        exact absurd (hb b hb') (hF _)
      · obtain ⟨hne, _, _⟩ := hwf.mixed _ hm'
        rcases hne with hne | hne
        · obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
          exact absurd (hn b hb') (hF _)
        · exact absurd hex hne
      · obtain ⟨hne, _, _⟩ := hwf.horn _ hh'
        obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
        exact hF _ (hb b hb')
  have hmix' : (∃ m ∈ sh.mixed, m.2.1 ≠ []) → ab.exs = [] ∧ ∀ i a, ¬ T' i a := by
    intro hx
    obtain ⟨h1, h2⟩ := hmix hx
    refine ⟨h1, fun i a ha => ?_⟩
    have := ha.1
    rw [h2] at this
    cases this
  have hsat : SatA sh ab (aboxModel sh E ab T') Sum.inr := by
    refine ⟨aboxModel_sat hwf hin hsub hadd hcl (fun i => (hTc i).1) (fun i => (hTc i).2) hexs hmix',
      fun a ha => ?_, fun a ha => ⟨.inl a.2.2, Or.inr ⟨a.2.2, ha, Or.inl rfl⟩, FlatReach.refl _⟩⟩
    have hi : a.1 ∈ ab.cls.map (·.1) := List.mem_map.mpr ⟨a, ha, rfl⟩
    obtain ⟨l0, hl0, hp⟩ := hT a.1 hi
    refine ⟨hi, hp.asserted _ (hl0 _ ?_)⟩
    simp only [asserted, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨ha, rfl⟩, rfl⟩
  refine ⟨hsat, fun a b ha => ?_⟩
  have hread : (a = b ∨ (b ≠ a ∧ Reach S a b)) ↔ FlatReach E a b := by
    rw [← reach0_succ hSE hS.pok.bnd ha]
    unfold Reach0
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · by_cases hab : b = a
        · exact Or.inl hab.symm
        · exact Or.inr ⟨hab, h⟩
  rw [hread]
  constructor
  · intro hr D M ind hM x hx
    exact reach_sound (hsound D M hM.tbox) hr x hx
  · intro hent
    exact hent _ _ _ hsat (.inl a) (FlatReach.refl a)

end FlatCore
