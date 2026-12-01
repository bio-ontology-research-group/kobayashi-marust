import FlatCore.SparseHT

/-!
# One round of `sparsecore.rs` against `ELSparseHorn.additions`

`round_spec`: on the reversed graph of the edge list `E`, `sh_round`
either reports a clash, or reports none, in which case `clash sh E = false`
and the pairs it appends to an empty `adds` are exactly the members of the
model's `additions sh E` (`sh = shOf …`, the model rule set read from the
Rust slices, classes `0..n`).
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {F : Type}

/-! ## The model rule set read from the Rust slices -/

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

def hornL (l : List sparsecore.SparseHornRule) : List (List Nat × Option Nat) :=
  l.map fun r => (vals r.body.val, r.head.map (·.val))

def exrL (l : List sparsecore.SparseExistentialRule) : List (Nat × Nat × Nat) :=
  l.map fun r => (r.role.val, r.filler.val, r.head.val)

def mixedL (l : List sparsecore.SparseMixedRule) : List (List Nat × List (Nat × Nat) × Nat) :=
  l.map fun r => (vals r.named.val, vals2 r.existential.val, r.head.val)

/-- The model rule set (`ELSparseHorn.SH`) of the Rust data on classes `0..n`. -/
def shOf (n : Nat) (E0 : List (Nat × Nat)) (ex : Slice sparsecore.SparseExistential)
    (trans : Slice U32) (horn : Slice sparsecore.SparseHornRule)
    (exr : Slice sparsecore.SparseExistentialRule) (mixed : Slice sparsecore.SparseMixedRule) : SH :=
  ⟨List.range n, E0, exL ex.val, hornL horn.val, exrL exr.val, mixedL mixed.val, vals trans.val⟩

section Rules

variable (n : Nat) (sh : SH) (E : List (Nat × Nat))

def HAdd (r : sparsecore.SparseHornRule) (p : Nat × Nat) : Prop :=
  ∃ hd : U32, r.head = some hd ∧ p.2 = hd.val ∧ p.1 < n ∧
    (∀ b ∈ vals r.body.val, FlatReach E p.1 b) ∧ ¬ FlatReach E p.1 hd.val

def HClash (r : sparsecore.SparseHornRule) : Prop :=
  r.head = none ∧ ∃ x, x < n ∧ ∀ b ∈ vals r.body.val, FlatReach E x b

def EAdd (r : sparsecore.SparseExistentialRule) (p : Nat × Nat) : Prop :=
  p.2 = r.head.val ∧ p.1 < n ∧ hasTarget sh E r.role.val r.filler.val p.1 = true ∧
    ¬ FlatReach E p.1 r.head.val

def MAdd (r : sparsecore.SparseMixedRule) (p : Nat × Nat) : Prop :=
  p.2 = r.head.val ∧ p.1 < n ∧ (∀ b ∈ vals r.named.val, FlatReach E p.1 b) ∧
    (∀ q ∈ vals2 r.existential.val, hasTarget sh E q.1 q.2 p.1 = true) ∧
    ¬ FlatReach E p.1 r.head.val

end Rules

theorem mem_additions_shOf (n : Nat) (E0 E : List (Nat × Nat)) (ex : Slice sparsecore.SparseExistential)
    (trans : Slice U32) (horn : Slice sparsecore.SparseHornRule)
    (exr : Slice sparsecore.SparseExistentialRule) (mixed : Slice sparsecore.SparseMixedRule)
    (p : Nat × Nat) :
    p ∈ additions (shOf n E0 ex trans horn exr mixed) E ↔
      ((∃ r ∈ horn.val, HAdd n E r p) ∨
        (∃ r ∈ exr.val, EAdd n (shOf n E0 ex trans horn exr mixed) E r p)) ∨
        (∃ r ∈ mixed.val, MAdd n (shOf n E0 ex trans horn exr mixed) E r p) := by
  rcases p with ⟨x, y⟩
  simp only [additions, List.mem_append, List.mem_flatMap]
  refine or_congr (or_congr ?_ ?_) ?_
  · simp only [shOf, hornL, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hm⟩
      refine ⟨r, hr, ?_⟩
      rcases hhd : r.head with _ | hd
      · simp [hhd] at hm
      · simp only [hhd, Option.map_some] at hm
        simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
          List.all_eq_true, reachB_iff, Bool.not_eq_true', Prod.mk.injEq] at hm
        obtain ⟨x', ⟨hx, hb, hnr⟩, rfl, rfl⟩ := hm
        refine ⟨hd, hhd, rfl, hx, hb, fun h => ?_⟩
        have := reachB_iff.mpr h; rw [hnr] at this; cases this
    · rintro ⟨r, hr, hd, hhd, hy, hx, hb, hnr⟩
      refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
      simp only [hhd, Option.map_some]
      simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, reachB_iff, Bool.not_eq_true', Prod.mk.injEq]
      refine ⟨x, ⟨hx, hb, ?_⟩, rfl, hy.symm⟩
      cases h : reachB E x hd.val
      · rfl
      · exact absurd (reachB_iff.mp h) hnr
  · simp only [shOf, exrL, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hm⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', Prod.mk.injEq] at hm
      obtain ⟨x', ⟨hx, ht, hnr⟩, rfl, rfl⟩ := hm
      refine ⟨r, hr, rfl, hx, ht, fun h => ?_⟩
      have := reachB_iff.mpr h; rw [hnr] at this; cases this
    · rintro ⟨r, hr, hy, hx, ht, hnr⟩
      refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', Prod.mk.injEq]
      refine ⟨x, ⟨hx, ht, ?_⟩, rfl, hy.symm⟩
      cases h : reachB E x r.head.val
      · rfl
      · exact absurd (reachB_iff.mp h) hnr
  · simp only [shOf, mixedL, List.mem_map]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hm⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, reachB_iff, Bool.not_eq_true', Prod.mk.injEq] at hm
      obtain ⟨x', ⟨hx, ⟨hb, ht⟩, hnr⟩, rfl, rfl⟩ := hm
      refine ⟨r, hr, rfl, hx, hb, ht, fun h => ?_⟩
      have := reachB_iff.mpr h; rw [hnr] at this; cases this
    · rintro ⟨r, hr, hy, hx, hb, ht, hnr⟩
      refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        List.all_eq_true, reachB_iff, Bool.not_eq_true', Prod.mk.injEq]
      refine ⟨x, ⟨hx, ⟨hb, ht⟩, ?_⟩, rfl, hy.symm⟩
      cases h : reachB E x r.head.val
      · rfl
      · exact absurd (reachB_iff.mp h) hnr

theorem clash_shOf (n : Nat) (E0 E : List (Nat × Nat)) (ex : Slice sparsecore.SparseExistential)
    (trans : Slice U32) (horn : Slice sparsecore.SparseHornRule)
    (exr : Slice sparsecore.SparseExistentialRule) (mixed : Slice sparsecore.SparseMixedRule)
    (h : ∀ r ∈ horn.val, ¬ HClash n E r) :
    clash (shOf n E0 ex trans horn exr mixed) E = false := by
  simp only [clash, shOf, hornL, List.any_map, List.any_eq_false, Bool.and_eq_true,
    Option.isNone_iff_eq_none, List.any_eq_true, List.mem_range, List.all_eq_true, reachB_iff,
    Function.comp, not_and, not_exists]
  intro r hr hnone x hx hb
  exact h r hr ⟨by cases hh : r.head <;> simp_all, x, hx, hb⟩

/-! ## Reaching every class of a list -/

section Specs

variable {IG : flatcore.FlatGraph F} {g : F} {n : Nat} {P : Nat → List Nat}
  {E : List (Nat × Nat)}

theorem reach_all_loop_spec (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (hE : 1 + edges P n + n ≤ Usize.max) (body : Slice U32) (hb : ∀ b ∈ vals body.val, b < n)
    (common tmp : Slice Bool) (stack : alloc.vec.Vec U32) (i : Usize)
    (hc : common.length = n) (ht : tmp.length = n) (hi : i.val ≤ body.length)
    (hm : ∀ x, bm common x ↔ x < n ∧ ∀ k, ∀ h : k < body.val.length, k < i.val →
      FlatReach E x (body.val[k]).val) :
    WP.spec (sparsecore.sh_reach_all_loop IG g body common tmp stack i) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧
      ∀ x, bm r.1 x ↔ x < n ∧ ∀ b ∈ vals body.val, FlatReach E x b := by
  unfold sparsecore.sh_reach_all_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × Slice Bool × alloc.vec.Vec U32 × Usize => body.length - p.2.2.2.val)
    (fun p => p.1.length = n ∧ p.2.1.length = n ∧ p.2.2.2.val ≤ body.length ∧
      ∀ x, bm p.1 x ↔ x < n ∧ ∀ k, ∀ h : k < body.val.length, k < p.2.2.2.val →
        FlatReach E x (body.val[k]).val)
  · rintro ⟨c, t, st, j⟩ ⟨hc, ht, hj, hm⟩
    simp only at hc ht hj hm ⊢
    unfold sparsecore.sh_reach_all_loop.body
    by_cases hlt : j < Slice.len body
    · have hlt' : j.val < body.length := by
        have : j.val < (Slice.len body).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec body j hlt')
      rintro b hbj
      have hbn : b.val < n := hb _ (by rw [hbj]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      apply WP.spec_bind (reach_to_spec hG b hbn t ht st hE)
      rintro ⟨t1, st1⟩ ⟨hl1, -, hm1⟩
      simp only at hl1 hm1
      apply WP.spec_bind (and_spec c t1 (by rw [hc, hl1]))
      rintro c1 ⟨hlc1, hmc1⟩
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
        have h1 := Slice.length_ineq body; have h2 : j.val < body.val.length := hlt'; simp; omega))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by rw [hlc1, hc], hl1, by omega, fun x => ?_⟩, by omega⟩
      rw [hmc1, hm, hm1, reach0_flat hP hbn]
      constructor
      · rintro ⟨⟨hx, hk⟩, hr⟩
        refine ⟨hx, fun k h hk' => ?_⟩
        by_cases hkj : k = j.val
        · subst hkj; rw [← hbj]; exact hr
        · exact hk k h (by omega)
      · rintro ⟨hx, hk⟩
        exact ⟨⟨hx, fun k h hk' => hk k h (by omega)⟩, by
          have := hk j.val hlt' (by omega); rw [← hbj] at this; exact this⟩
    · have hge : ¬ j.val < body.length := by
        intro h; apply hlt
        show j.val < (Slice.len body).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hc, ht, fun x => ?_⟩
      rw [hm]
      constructor
      · rintro ⟨hx, hk⟩
        refine ⟨hx, fun b hb' => ?_⟩
        obtain ⟨b', hb'', rfl⟩ := List.mem_map.mp hb'
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hb''
        exact hk k hk' (by simp [Slice.length] at hge; omega)
      · rintro ⟨hx, hk⟩
        exact ⟨hx, fun k h _ => hk _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩)⟩
  · exact ⟨hc, ht, hi, hm⟩

theorem reach_all_spec (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (hE : 1 + edges P n + n ≤ Usize.max) (body : Slice U32) (hb : ∀ b ∈ vals body.val, b < n)
    (common tmp : Slice Bool) (stack : alloc.vec.Vec U32)
    (hc : common.length = n) (ht : tmp.length = n) :
    WP.spec (sparsecore.sh_reach_all IG g body common tmp stack) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧
      ∀ x, bm r.1 x ↔ x < n ∧ ∀ b ∈ vals body.val, FlatReach E x b := by
  unfold sparsecore.sh_reach_all
  dsimp only
  apply WP.spec_bind (Pₘ := fun r : Slice Bool × alloc.vec.Vec U32 × Usize =>
    r.1.length = n ∧ r.2.2.val ≤ body.length ∧
    ∀ x, bm r.1 x ↔ x < n ∧ ∀ k, ∀ h : k < body.val.length, k < r.2.2.val →
      FlatReach E x (body.val[k]).val)
  · split
    · apply WP.spec_bind (fill_true_spec common)
      rintro c1 ⟨hl1, hm1⟩
      rw [WP.spec_ok]
      exact ⟨by rw [hl1, hc], by simp, fun x => by rw [hm1, hc]; simp⟩
    · rename_i h0
      have hlen : 0 < body.length := by
        have : (Slice.len body).val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
        rw [Slice.len_val] at this; omega
      apply WP.spec_bind (Slice.index_usize_spec body 0#usize hlen)
      rintro b0 hb0
      have hb0n : b0.val < n := hb _ (by
        rw [hb0]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      apply WP.spec_bind (reach_to_spec hG b0 hb0n common hc stack hE)
      rintro ⟨c1, st1⟩ ⟨hl1, -, hm1⟩
      simp only at hl1 hm1
      show WP.spec (ok (c1, st1, 1#usize)) _
      rw [WP.spec_ok]
      have hb0' : b0 = body.val[0]'(by simpa [Slice.length] using hlen) := by simpa using hb0
      refine ⟨hl1, by have : (1#usize : Usize).val = 1 := rfl; rw [this]; exact hlen, fun x => ?_⟩
      rw [hm1, reach0_flat hP hb0n]
      constructor
      · intro h
        have hxn : x < n := by
          rcases (flat_reach0 hP h hb0n) with rfl | hr
          · exact hb0n
          · exact reach_lt hP.pbnd hb0n hr
        refine ⟨hxn, fun k hk hk1 => ?_⟩
        have : k = 0 := by simp at hk1; omega
        subst this; rw [← hb0']; exact h
      · rintro ⟨-, hk⟩
        have := hk 0 (by simpa [Slice.length] using hlen) (by simp)
        rw [← hb0'] at this; exact this
  · rintro ⟨c1, st1, i1⟩ ⟨hl, hi1, hm⟩
    exact reach_all_loop_spec hG hP hE body hb c1 tmp st1 i1 hl ht hi1 hm

/-! ## The conjunctive rules -/

theorem mul_step {i n L : Nat} (h : i < L) : (i + 1) * n ≤ L * n := Nat.mul_le_mul_right _ h

theorem round_horn_loop_spec (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (hE : 1 + edges P n + n ≤ Usize.max) (hn : n ≤ U32.max + 1)
    (horn : Slice sparsecore.SparseHornRule)
    (hh : ∀ r ∈ horn.val, (∀ b ∈ vals r.body.val, b < n) ∧ ∀ hd, r.head = some hd → hd.val < n)
    (adds0 : alloc.vec.Vec (U32 × U32)) (hcap : adds0.length + horn.length * n ≤ Usize.max)
    (common tmp : Slice Bool) (stack : alloc.vec.Vec U32) (adds : alloc.vec.Vec (U32 × U32))
    (i : Usize) (hc : common.length = n) (ht : tmp.length = n) (hi : i.val ≤ horn.length)
    (hal : adds.length ≤ adds0.length + i.val * n)
    (ham : ∀ p, p ∈ vals2 adds.val ↔ p ∈ vals2 adds0.val ∨
      ∃ k, ∃ h : k < horn.val.length, k < i.val ∧ HAdd n E horn.val[k] p)
    (hnc : ∀ k, ∀ h : k < horn.val.length, k < i.val → ¬ HClash n E horn.val[k]) :
    WP.spec (sparsecore.sh_round_horn_loop IG g horn common tmp stack adds i) fun r =>
      r.2.1.length = n ∧ r.2.2.1.length = n ∧
      (r.1 = true → r.2.2.2.2.length ≤ adds0.length + horn.length * n ∧
        (∀ p, p ∈ vals2 r.2.2.2.2.val ↔ p ∈ vals2 adds0.val ∨ ∃ rr ∈ horn.val, HAdd n E rr p) ∧
        ∀ rr ∈ horn.val, ¬ HClash n E rr) := by
  unfold sparsecore.sh_round_horn_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × Slice Bool × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32) × Usize =>
      horn.length - p.2.2.2.2.val)
    (fun p => p.1.length = n ∧ p.2.1.length = n ∧ p.2.2.2.2.val ≤ horn.length ∧
      p.2.2.2.1.length ≤ adds0.length + p.2.2.2.2.val * n ∧
      (∀ q, q ∈ vals2 p.2.2.2.1.val ↔ q ∈ vals2 adds0.val ∨
        ∃ k, ∃ h : k < horn.val.length, k < p.2.2.2.2.val ∧ HAdd n E horn.val[k] q) ∧
      ∀ k, ∀ h : k < horn.val.length, k < p.2.2.2.2.val → ¬ HClash n E horn.val[k])
  · rintro ⟨c, t, st, ad, j⟩ ⟨hc, ht, hj, hal, ham, hnc⟩
    simp only at hc ht hj hal ham hnc ⊢
    unfold sparsecore.sh_round_horn_loop.body
    by_cases hlt : j < Slice.len horn
    · have hlt' : j.val < horn.length := by
        have : j.val < (Slice.len horn).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec horn j hlt')
      rintro rule hrule
      have hrmem : rule ∈ horn.val := by rw [hrule]; exact List.getElem_mem _
      obtain ⟨hbody, hhead⟩ := hh rule hrmem
      apply WP.spec_bind (reach_all_spec hG hP hE (alloc.vec.Vec.deref rule.body)
        (by rw [deref_val]; exact hbody) c t st hc ht)
      rintro ⟨c1, t1, st1⟩ ⟨hlc1, hlt1, hmc1⟩
      simp only [deref_val] at hlc1 hlt1 hmc1
      have hj1 : j.val + 1 ≤ horn.length := hlt'
      have hstep := mul_step (n := n) hlt'
      have hjmax : j.val + 1 ≤ Usize.max := by
        have := Slice.length_ineq horn; have : horn.length = horn.val.length := rfl; omega
      rcases hhd : rule.head with _ | hd
      · simp only
        apply WP.spec_bind (any_spec c1)
        rintro b hb
        by_cases hbt : b = true
        · rw [if_pos hbt, WP.spec_ok]
          refine ⟨hlc1, hlt1, fun h => by cases h⟩
        · rw [if_neg hbt]
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
          rintro j' hj'
          replace hj' : j'.val = j.val + 1 := by simpa using hj'
          rw [WP.spec_ok]
          simp only
          refine ⟨⟨hlc1, hlt1, by omega, by
            rw [hj', Nat.add_mul, one_mul]; omega, fun q => ?_, fun k h hk => ?_⟩, by omega⟩
          · rw [ham]
            refine or_congr Iff.rfl ⟨fun ⟨k, h, hk, ha⟩ => ⟨k, h, by omega, ha⟩,
              fun ⟨k, h, hk, ha⟩ => ⟨k, h, ?_, ha⟩⟩
            by_cases hkj : k = j.val
            · subst hkj; rw [← hrule] at ha
              obtain ⟨hd', hh', -⟩ := ha; rw [hhd] at hh'; cases hh'
            · omega
          · by_cases hkj : k = j.val
            · subst hkj; rw [← hrule]
              rintro ⟨-, x, hx, hxb⟩
              exact hbt (hb.mpr ⟨x, (hmc1 x).mpr ⟨hx, hxb⟩⟩)
            · exact hnc k h (by omega)
      · simp only
        have hdn : hd.val < n := hhead hd hhd
        apply WP.spec_bind (reach_to_spec hG hd hdn t1 hlt1 st1 hE)
        rintro ⟨t2, st2⟩ ⟨hlt2, -, hmt2⟩
        simp only at hlt2 hmt2
        apply WP.spec_bind (emit_spec c1 t2 hd ad (by rw [hlt2, hlc1]) (by rw [hlc1]; exact hn)
          (by rw [hlc1]; have := Nat.mul_le_mul_right n hj1; rw [Nat.add_mul, one_mul] at this; omega))
        rintro ad1 ⟨hal1, ham1⟩
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
        rintro j' hj'
        replace hj' : j'.val = j.val + 1 := by simpa using hj'
        rw [WP.spec_ok]
        simp only
        refine ⟨⟨hlc1, hlt2, by omega, by
          rw [hj', Nat.add_mul, one_mul]; rw [hlc1] at hal1; omega, fun q => ?_, fun k h hk => ?_⟩,
          by omega⟩
        · rw [ham1, ham]
          have hnow : (q.2 = hd.val ∧ bm c1 q.1 ∧ ¬ bm t2 q.1) ↔ HAdd n E rule q := by
            rw [hmc1, hmt2, reach0_flat hP hdn]
            constructor
            · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨hd, hhd, h1, h2, h3, h4⟩
            · rintro ⟨hd', hh', h1, h2, h3, h4⟩
              rw [hhd] at hh'; cases hh'
              exact ⟨h1, ⟨h2, h3⟩, h4⟩
          rw [hnow, hrule]
          constructor
          · rintro ((h | ⟨k, h, hk, ha⟩) | ha)
            · exact Or.inl h
            · exact Or.inr ⟨k, h, by omega, ha⟩
            · exact Or.inr ⟨j.val, hlt', by omega, ha⟩
          · rintro (h | ⟨k, h, hk, ha⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hkj : k = j.val
              · subst hkj; exact Or.inr ha
              · exact Or.inl (Or.inr ⟨k, h, by omega, ha⟩)
        · by_cases hkj : k = j.val
          · subst hkj; rw [← hrule]
            rintro ⟨hn', -⟩; rw [hhd] at hn'; cases hn'
          · exact hnc k h (by omega)
    · have hge : ¬ j.val < horn.length := by
        intro h; apply hlt
        show j.val < (Slice.len horn).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      have hjl : j.val = horn.length := by omega
      refine ⟨hc, ht, fun _ => ⟨by rw [← hjl]; exact hal, fun q => ?_, fun rr hrr => ?_⟩⟩
      · rw [ham]
        refine or_congr Iff.rfl ⟨fun ⟨k, h, _, ha⟩ => ⟨_, List.getElem_mem h, ha⟩, ?_⟩
        rintro ⟨rr, hrr, ha⟩
        obtain ⟨k, h, rfl⟩ := List.getElem_of_mem hrr
        exact ⟨k, h, by rw [hjl]; exact h, ha⟩
      · obtain ⟨k, h, rfl⟩ := List.getElem_of_mem hrr
        exact hnc k h (by rw [hjl]; exact h)
  · exact ⟨hc, ht, hi, hal, ham, hnc⟩

end Specs

end FlatCore
