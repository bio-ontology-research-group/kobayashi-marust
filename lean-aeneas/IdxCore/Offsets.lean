import IdxCore.Gen.Idxcore
import FlatCore.Basic

/-!
# Counting offsets (`idxcore::ix_offsets`)

`offsets_spec`: for items whose column `c` is below `W`, `ix_offsets`
returns a vector of length `W + 1` whose entry `k` is the number of items
with column `c` below `k`.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- A table item. -/
abbrev It := Array U32 4#usize

/-- Column `c` of an item. -/
def ky (it : Array U32 4#usize) (c : Nat) : Nat := (it.val.getD c 0#u32).val

/-- Items with column `c` below `k`. -/
def cntLt (L : List (Array U32 4#usize)) (c k : Nat) : Nat :=
  (L.filter fun it => decide (ky it c < k)).length

/-- Items with column `c` equal to `k`. -/
def cntEq (L : List (Array U32 4#usize)) (c k : Nat) : Nat :=
  (L.filter fun it => decide (ky it c = k)).length

theorem cntLt_succ (L : List (Array U32 4#usize)) (c k : Nat) :
    cntLt L c (k + 1) = cntLt L c k + cntEq L c k := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      unfold cntLt cntEq at *
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      by_cases h1 : ky a c < k
      · rw [if_pos (by simpa using (show ky a c < k + 1 by omega)), if_pos (by simpa using h1),
          if_neg (by simpa using (show ky a c ≠ k by omega))]
        simp only [List.length_cons]; omega
      · by_cases h3 : ky a c = k
        · rw [if_pos (by simpa using (show ky a c < k + 1 by omega)), if_neg (by simpa using h1),
            if_pos (by simpa using h3)]
          simp only [List.length_cons]; omega
        · rw [if_neg (by simpa using (show ¬ ky a c < k + 1 by omega)), if_neg (by simpa using h1),
            if_neg (by simpa using h3)]
          exact ih

theorem cntLt_le (L : List (Array U32 4#usize)) (c k : Nat) : cntLt L c k ≤ L.length :=
  List.length_filter_le _ _

theorem cntEq_le (L : List (Array U32 4#usize)) (c k : Nat) : cntEq L c k ≤ L.length :=
  List.length_filter_le _ _

theorem cntLt_all (L : List (Array U32 4#usize)) (c W : Nat) (h : ∀ it ∈ L, ky it c < W) :
    cntLt L c W = L.length := by
  unfold cntLt
  rw [List.filter_eq_self.mpr (fun it hit => by simpa using h it hit)]

theorem cntEq_snoc (L : List It) (a : It) (c k : Nat) :
    cntEq (L ++ [a]) c k = cntEq L c k + (if ky a c = k then 1 else 0) := by
  unfold cntEq
  rw [List.filter_append, List.length_append]
  all_goals (by_cases h : ky a c = k <;> simp [h])

theorem ky_index (it : Array U32 4#usize) (c : Usize) (hc : c.val < 4) :
    ky it c.val = (it.val[c.val]'(by have := it.property; simp [List.Vector.length] at *; omega)).val := by
  unfold ky
  rw [List.getD_eq_getElem]

theorem u32_le_usize (x : U32) : x.val ≤ UScalar.max .Usize := by
  have := x.hBounds; simp [UScalar.max] at *; scalar_tac

/-- The counting loop. -/
theorem offsets_loop0_spec (items : Slice (Array U32 4#usize)) (col : Usize) (hc : col.val < 4)
    (W : Nat) (hk : ∀ it ∈ items.val, ky it col.val < W) (hm : items.length ≤ U32.max)
    (off : alloc.vec.Vec U32) (i : Usize) (hl : off.length = W + 1)
    (hi : i.val ≤ items.length)
    (hv : ∀ j (h : j < off.val.length),
      (off.val[j]).val = if j = 0 then 0 else cntEq (items.val.take i.val) col.val (j - 1)) :
    WP.spec (ix_offsets_loop0 items col off i) fun r =>
      r.length = W + 1 ∧ ∀ j (h : j < r.val.length),
        (r.val[j]).val = if j = 0 then 0 else cntEq items.val col.val (j - 1) := by
  unfold ix_offsets_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => items.length - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.1.length = W + 1 ∧ p.2.val ≤ items.length ∧
      ∀ j (h : j < p.1.val.length),
        (p.1.val[j]).val = if j = 0 then 0 else cntEq (items.val.take p.2.val) col.val (j - 1))
  · rintro ⟨o, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv ⊢
    unfold ix_offsets_loop0.body
    by_cases hlt : i < Slice.len items
    · have hlt' : i.val < items.length := by
        have : i.val < (Slice.len items).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec items i hlt')
      rintro a ha
      have hal : col.val < a.length := by
        have := a.property; simp [Array.length, List.Vector.length] at *; omega
      apply WP.spec_bind (Array.index_usize_spec a col hal)
      rintro x hx
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize x (u32_le_usize x))
      rintro k hk'
      have hkey : k.val = ky a col.val := by rw [hk', hx, ky_index a col hc]
      have hkW : k.val < W := by
        rw [hkey]; apply hk; rw [ha]; exact List.getElem_mem _
      apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; scalar_tac))
      rintro k1 hk1
      replace hk1 : k1.val = k.val + 1 := by simpa using hk1
      have hk1l : k1.val < o.length := by omega
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec o k1 hk1l)
      rintro ⟨y, back⟩ ⟨hy, rfl⟩
      have hyv : y.val = cntEq (items.val.take i.val) col.val k.val := by
        rw [hy, hv k1.val hk1l]; simp [hk1]
      apply WP.spec_bind (U32.add_spec (x := y) (y := 1#u32) (by
        have := cntEq_le (items.val.take i.val) col.val k.val
        simp [List.length_take] at this
        simp [Slice.length] at hlt' hm; rw [hyv]; simp; omega))
      rintro y1 hy1
      replace hy1 : y1.val = y.val + 1 := by simpa using hy1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
        have := Slice.length_ineq items; simp [Slice.length] at hlt' ⊢; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]; dsimp only
      have hs : (o.set k1 y1).val = o.val.set k1.val y1 := by simp [alloc.vec.Vec.set_val_eq]
      refine ⟨⟨by simp [alloc.vec.Vec.length, hs] at hl ⊢; exact hl, by omega, fun j hj => ?_⟩, by
        omega⟩
      have htake : items.val.take i'.val = items.val.take i.val ++ [a] := by
        rw [hi', ha]; exact FlatCore.take_succ_of_lt _ _ hlt'
      rw [htake, cntEq_snoc]
      have hj' : j < o.val.length := by simpa [hs] using hj
      simp only [hs, List.getElem_set]
      by_cases hjk : k1.val = j
      · subst hjk
        rw [if_pos rfl, hy1, hyv]; simp [hk1, ← hkey]
      · rw [if_neg hjk, hv j hj']
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, if_false]
          have : ¬ ky a col.val = j - 1 := by omega
          simp [this]
    · have hge : i.val = items.length := by
        have : ¬ i.val < (Slice.len items).val := hlt
        rw [Slice.len_val] at this; omega
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hl, fun j hj => ?_⟩
      rw [hv j hj, hge]
      simp [Slice.length]
  · exact ⟨hl, hi, hv⟩

/-- The prefix-sum loop. -/
theorem offsets_loop1_spec (L : List (Array U32 4#usize)) (c : Nat) (hm : L.length ≤ U32.max)
    (W : Usize) (off : alloc.vec.Vec U32) (k : Usize) (hl : off.length = W.val + 1)
    (hk : k.val ≤ W.val)
    (hv : ∀ j (h : j < off.val.length), (off.val[j]).val =
      if j ≤ k.val then cntLt L c j else cntEq L c (j - 1)) :
    WP.spec (ix_offsets_loop1 W off k) fun r =>
      r.length = W.val + 1 ∧ ∀ j (h : j < r.val.length), (r.val[j]).val = cntLt L c j := by
  unfold ix_offsets_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => W.val - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.1.length = W.val + 1 ∧ p.2.val ≤ W.val ∧
      ∀ j (h : j < p.1.val.length), (p.1.val[j]).val =
        if j ≤ p.2.val then cntLt L c j else cntEq L c (j - 1))
  · rintro ⟨o, k⟩ ⟨hl, hk, hv⟩
    simp only at hl hk hv ⊢
    unfold ix_offsets_loop1.body
    by_cases hlt : k < W
    · have hlt' : k.val < W.val := hlt
      rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
      have hkl : k.val < o.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec o k hkl)
      rintro x hx
      have hxv : x.val = cntLt L c k.val := by rw [hx, hv k.val hkl]; simp
      apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by
        have := W.hBounds; simp; scalar_tac))
      rintro k1 hk1
      replace hk1 : k1.val = k.val + 1 := by simpa using hk1
      have hk1l : k1.val < o.length := by omega
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec o k1 hk1l)
      rintro ⟨y, back⟩ ⟨hy, rfl⟩
      have hyv : y.val = cntEq L c k.val := by
        rw [hy, hv k1.val hk1l]; simp [hk1]
      apply WP.spec_bind (U32.add_spec (x := y) (y := x) (by
        have := cntLt_le L c (k.val + 1); rw [cntLt_succ] at this
        rw [hyv, hxv]; simp; omega))
      rintro y1 hy1
      replace hy1 : y1.val = y.val + x.val := by simpa using hy1
      rw [WP.spec_ok]; dsimp only
      have hs : (o.set k1 y1).val = o.val.set k1.val y1 := by simp [alloc.vec.Vec.set_val_eq]
      refine ⟨⟨by simp [alloc.vec.Vec.length, hs] at hl ⊢; exact hl, by omega, fun j hj => ?_⟩, by
        omega⟩
      have hj' : j < o.val.length := by simpa [hs] using hj
      simp only [hs, List.getElem_set]
      by_cases hjk : k1.val = j
      · subst hjk
        rw [if_pos rfl, hy1, hyv, hxv, hk1, cntLt_succ]; simp; omega
      · rw [if_neg hjk, hv j hj']
        by_cases hjle : j ≤ k.val
        · simp [hjle, show j ≤ k1.val by omega]
        · simp [hjle, show ¬ j ≤ k1.val by omega]
    · have hge : k.val = W.val := by
        have : ¬ k.val < W.val := hlt
        omega
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hl, fun j hj => ?_⟩
      rw [hv j hj]
      have : j ≤ k.val := by simp [alloc.vec.Vec.length] at hl; omega
      simp [this]
  · exact ⟨hl, hk, hv⟩

/-- **`ix_offsets`.** -/
theorem offsets_spec (items : Slice (Array U32 4#usize)) (col : Usize) (hc : col.val < 4)
    (W : Usize) (hW : W.val < Usize.max) (hk : ∀ it ∈ items.val, ky it col.val < W.val)
    (hm : items.length ≤ U32.max) :
    WP.spec (ix_offsets items col W) fun r =>
      r.length = W.val + 1 ∧ ∀ j (h : j < r.val.length), (r.val[j]).val = cntLt items.val col.val j := by
  unfold ix_offsets
  apply WP.spec_bind (Usize.add_spec (x := W) (y := 1#usize) (by simp; omega))
  rintro w1 hw1
  replace hw1 : w1.val = W.val + 1 := by simpa using hw1
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 w1 rfl)
  rintro o ⟨ho, hol⟩
  apply WP.spec_bind (offsets_loop0_spec items col hc W.val hk hm o 0#usize (by omega) (by simp)
    (fun j hj => by
      simp only [ho, List.getElem_replicate]
      by_cases hj0 : j = 0 <;> simp [hj0, cntEq]))
  rintro o1 ⟨hl1, hv1⟩
  apply offsets_loop1_spec items.val col.val hm W o1 0#usize hl1 (by simp) (fun j hj => by
    rw [hv1 j hj]
    by_cases hj0 : j = 0
    · simp [hj0, cntLt]
    · simp [hj0])

end IdxCore
