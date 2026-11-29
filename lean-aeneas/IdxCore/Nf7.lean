import IdxCore.Access

/-!
# The NF7 table (`ix7_build`, `ix7_sups`)

`ix7_build` sorts the chain axioms `[r1, r2, t]` (items `[r1, r2, t, r2]`)
stably by `r2` and then by `r1`, and splits the placed pairs `[t, r2]` into the
columns `sups` and `keys`. `ix7_sups r1 r2` scans the segment of `r1` past
the keys below `r2` and then over the keys equal to `r2`.

* `build7_spec`: **`ix7_build`** returns a table with `Ix7OK`: the segment
  of `r1` holds exactly the `(r2, t)` of the chains with first role `r1`,
  sorted by `r2`; `any` iff there is a chain.
* `sups7_spec`: **`ix7_sups`**, for every `r1 r2 : u32`, lists exactly the
  conclusions `t` of the chains `r1 ∘ r2 ⊑ t` (the field `RulesOK.nf7`).
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- Item `it` stands for the chain `a`. -/
def Is7 (a : Array U32 3#usize) (it : It) : Prop :=
  ky it 0 = g3 a 0 ∧ ky it 1 = g3 a 1 ∧ (c2 it).val = g3 a 2 ∧ (c3 it).val = g3 a 1

theorem take_succ7 {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; rfl

theorem arr2_idx (x : Array U32 2#usize) (j : Usize) (hj : j.val < 2) :
    WP.spec (Array.index_usize x j) fun y => y = x.val.getD j.val 0#u32 := by
  have hl : j.val < x.length := by have := x.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec x j hl)
  intro y hy; rw [hy, List.getD_eq_getElem]

theorem items7_loop_spec (nf7 : Slice (Array U32 3#usize)) (items0 : alloc.vec.Vec It) (i0 : Usize)
    (hi : i0.val ≤ nf7.val.length) (hl : items0.val.length = i0.val)
    (hs : ∀ it ∈ items0.val, ∃ a ∈ nf7.val, Is7 a it)
    (hc : ∀ a ∈ nf7.val.take i0.val, ∃ it ∈ items0.val, Is7 a it) :
    WP.spec (ix7_items_loop nf7 items0 i0) fun r =>
      r.val.length = nf7.val.length ∧ (∀ it ∈ r.val, ∃ a ∈ nf7.val, Is7 a it) ∧
      (∀ a ∈ nf7.val, ∃ it ∈ r.val, Is7 a it) := by
  unfold ix7_items_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec It × Usize => nf7.val.length - p.2.val)
    (fun p : alloc.vec.Vec It × Usize => p.2.val ≤ nf7.val.length ∧ p.1.val.length = p.2.val ∧
      (∀ it ∈ p.1.val, ∃ a ∈ nf7.val, Is7 a it) ∧
      (∀ a ∈ nf7.val.take p.2.val, ∃ it ∈ p.1.val, Is7 a it))
  · rintro ⟨items, i⟩ ⟨hi, hl, hs, hc⟩
    simp only at hi hl hs hc ⊢
    unfold ix7_items_loop.body
    by_cases hlt : i < Slice.len nf7
    · have hlt' : i.val < nf7.val.length := len_lt nf7 i hlt
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec nf7 i hlt')
      rintro a ha
      apply WP.spec_bind (a3_get a 0#usize (by simp))
      rintro x0 hx0
      apply WP.spec_bind (a3_get a 1#usize (by simp))
      rintro x1 hx1
      apply WP.spec_bind (a3_get a 2#usize (by simp))
      rintro x2 hx2
      apply WP.spec_bind (alloc.vec.Vec.push_spec items _ (by
        rw [hl]; scalar_tac))
      rintro items1 h1
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
        have := Slice.length_ineq nf7; simp at hlt ⊢; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      have hai : a = nf7.val[i.val] := ha
      have hnew : Is7 a (Array.make 4#usize [x0, x1, x2, x1]) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ky, c2, c3, Array.make, hx0, hx1, hx2]
      refine ⟨⟨by omega, by rw [h1, hi']; simp [hl], fun it hit => ?_, fun b hb => ?_⟩, by omega⟩
      · rw [h1, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact hs it hit
        · exact ⟨a, by rw [hai]; exact List.getElem_mem _, hnew⟩
      · rw [hi', take_succ7 _ _ hlt', List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · obtain ⟨it, h, h'⟩ := hc b hb
          exact ⟨it, by rw [h1]; exact List.mem_append_left _ h, h'⟩
        · exact ⟨_, by rw [h1]; simp, hai ▸ hnew⟩
    · have hge : ¬ i.val < nf7.val.length := fun h => hlt (by
        show i.val < (Slice.len nf7).val; rw [Slice.len_val]; exact h)
      rw [if_neg hlt, WP.spec_ok]
      have : i.val = nf7.val.length := by omega
      refine ⟨by omega, hs, fun b hb => hc b (by rw [this, List.take_length]; exact hb)⟩
  · exact ⟨hi, hl, hs, hc⟩

/-- The split of the placed pairs into the two columns. -/
theorem split7_loop_spec (pairs : Slice (Array U32 2#usize)) (sups0 keys0 : alloc.vec.Vec U32)
    (i0 : Usize) (hi : i0.val ≤ pairs.val.length)
    (hs : sups0.val = (pairs.val.take i0.val).map (fun x => x.val.getD 0 0#u32))
    (hk : keys0.val = (pairs.val.take i0.val).map (fun x => x.val.getD 1 0#u32)) :
    WP.spec (ix7_split_loop pairs sups0 keys0 i0) fun r =>
      r.1.val = pairs.val.map (fun x => x.val.getD 0 0#u32) ∧
      r.2.val = pairs.val.map (fun x => x.val.getD 1 0#u32) := by
  unfold ix7_split_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize => pairs.val.length - p.2.2.val)
    (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize => p.2.2.val ≤ pairs.val.length ∧
      p.1.val = (pairs.val.take p.2.2.val).map (fun x => x.val.getD 0 0#u32) ∧
      p.2.1.val = (pairs.val.take p.2.2.val).map (fun x => x.val.getD 1 0#u32))
  · rintro ⟨sups, keys, i⟩ ⟨hi, hs, hk⟩
    simp only at hi hs hk ⊢
    unfold ix7_split_loop.body
    by_cases hlt : i < Slice.len pairs
    · have hlt' : i.val < pairs.val.length := len_lt pairs i hlt
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec pairs i hlt')
      rintro x hx
      have hxi : x = pairs.val[i.val] := hx
      apply WP.spec_bind (arr2_idx x 0#usize (by simp))
      rintro y0 hy0
      apply WP.spec_bind (alloc.vec.Vec.push_spec sups y0 (by rw [hs]; simp; scalar_tac))
      rintro sups1 h1
      apply WP.spec_bind (arr2_idx x 1#usize (by simp))
      rintro y1 hy1
      apply WP.spec_bind (alloc.vec.Vec.push_spec keys y1 (by rw [hk]; simp; scalar_tac))
      rintro keys1 h2
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      have hl2 : x.val.length = 2 := by have := x.property; simpa [Array.length] using this
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [h1, hs, hi', take_succ7 _ _ hlt', List.map_append, ← hxi, hy0]
        rfl
      · rw [h2, hk, hi', take_succ7 _ _ hlt', List.map_append, ← hxi, hy1]
        rfl
    · have hge : ¬ i.val < pairs.val.length := fun h => hlt (by
        show i.val < (Slice.len pairs).val; rw [Slice.len_val]; exact h)
      rw [if_neg hlt, WP.spec_ok]
      have : i.val = pairs.val.length := by omega
      rw [this, List.take_length] at hs hk
      exact ⟨hs, hk⟩
  · exact ⟨hi, hs, hk⟩

/-- What `ix7_build` returns. -/
structure Ix7OK (nf7 : Slice (Array U32 3#usize)) (W : Nat) (ix : Ix7) : Prop where
  offLen : ix.off.val.length = W + 1
  offMono : ∀ j, j + 1 < ix.off.val.length → cv ix.off j ≤ cv ix.off (j + 1)
  offLast : ∀ j, j < ix.off.val.length → cv ix.off j ≤ ix.sups.val.length
  klen : ix.keys.val.length = ix.sups.val.length
  mem : ∀ d, d < W → ∀ p, cv ix.off d ≤ p → p < cv ix.off (d + 1) →
    Tr nf7 d (cv ix.keys p) (cv ix.sups p)
  cover : ∀ d, d < W → ∀ y z, Tr nf7 d y z →
    ∃ p, cv ix.off d ≤ p ∧ p < cv ix.off (d + 1) ∧ cv ix.keys p = y ∧ cv ix.sups p = z
  sorted : ∀ d, d < W → ∀ p q, cv ix.off d ≤ p → p < q → q < cv ix.off (d + 1) →
    cv ix.keys p ≤ cv ix.keys q
  any : ix.any = true ↔ nf7.val ≠ []

/-- The hypotheses of `build7_spec`: ids below `W`, counts in range. -/
structure Build7Hyp (nf7 : Slice (Array U32 3#usize)) (W : Nat) : Prop where
  ids : ∀ a ∈ nf7.val, ∀ j, j < 3 → g3 a j < W
  wu : W < Usize.max
  cnt : nf7.val.length ≤ U32.max

theorem cv_of_map {v : alloc.vec.Vec U32} {l : List (Array U32 2#usize)} {j : Nat}
    (hv : v.val = l.map (fun x => x.val.getD j 0#u32)) (p : Nat) (hp : p < l.length) :
    cv v p = (l[p].val.getD j 0#u32).val := by
  unfold cv; rw [hv, List.getD_eq_getElem _ _ (by simp; omega)]; simp

theorem pos_of_seg {sorted1 : List It} {pairs1 : alloc.vec.Vec (Array U32 2#usize)} {W d p : Nat}
    (hP2 : Placed (fun v : alloc.vec.Vec (Array U32 2#usize) => v.val) pj sorted1 0 W pairs1)
    (hd : d < W) (h1 : cntLt sorted1 0 d ≤ p) (h2 : p < cntLt sorted1 0 (d + 1)) :
    ∃ hp : p < pairs1.val.length, ∃ it ∈ sorted1, ky it 0 = d ∧ pairs1.val[p] = pj it := by
  have hlen : pairs1.val.length = sorted1.length := hP2.len
  have hp : p < pairs1.val.length := by have := cntLt_le sorted1 0 (d + 1); omega
  obtain ⟨it, hit, hk, he⟩ := (seg_mem hP2 hd pairs1.val[p]).mp ⟨p, h1, h2, List.getElem?_eq_getElem hp⟩
  exact ⟨hp, it, hit, hk, he.symm⟩

/-- **`ix7_build`.** -/
theorem build7_spec (nf7 : Slice (Array U32 3#usize)) (width : Usize) (hH : Build7Hyp nf7 width.val) :
    WP.spec (ix7_build nf7 width) fun ix => Ix7OK nf7 width.val ix := by
  unfold ix7_build ix7_items
  apply WP.spec_bind (items7_loop_spec nf7 (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
    (by simp) (by simp))
  rintro items ⟨hil, hsnd, hcov⟩
  have hkey : ∀ it ∈ items.val, ky it 0 < width.val ∧ ky it 1 < width.val := fun it h => by
    obtain ⟨a, ha, h0, h1, -⟩ := hsnd it h
    exact ⟨h0 ▸ hH.ids a ha 0 (by omega), h1 ▸ hH.ids a ha 1 (by omega)⟩
  have hilu : items.val.length ≤ U32.max := by rw [hil]; exact hH.cnt
  apply WP.spec_bind (offsets_spec (alloc.vec.Vec.deref items) 1#usize (by simp) width hH.wu
    (fun it h => (hkey it (by simpa using h)).2) (by simpa [Slice.length] using hilu))
  rintro offs ⟨hl0, hv0⟩
  simp only [dv] at hv0
  apply WP.spec_bind (zeros4_spec (alloc.vec.Vec.len items))
  rintro sorted hsl
  apply WP.spec_bind (fill_spec _ (fun v => v.val) id out4_ok (alloc.vec.Vec.deref items) 1#usize
    (by simp) (alloc.vec.Vec.deref offs) width.val (by simpa [Slice.length] using hl0)
    (fun j hj => by simp only [dv]; exact offs_cv hl0 hv0 j hj)
    (fun it h => (hkey it (by simpa using h)).2)
    (by simpa [Slice.length] using hilu) sorted (by rw [dv, hsl, alloc.vec.Vec.len_val]))
  rintro sorted1 hP1
  simp only [dv] at hP1
  have hperm := placed_perm hP1 (fun it h => (hkey it h).2)
  have hs1l : sorted1.val.length = items.val.length := hP1.len
  have hkey1 : ∀ it ∈ sorted1.val, ky it 0 < width.val ∧ ky it 1 < width.val :=
    fun it h => hkey it ((hperm it).mp h)
  apply WP.spec_bind (offsets_spec (alloc.vec.Vec.deref sorted1) 0#usize (by simp) width hH.wu
    (fun it h => (hkey1 it (by simpa using h)).1) (by simp only [Slice.length, dv]; omega))
  rintro off ⟨hl2, hv2⟩
  simp only [dv] at hv2
  apply WP.spec_bind (zeros2_spec (alloc.vec.Vec.len sorted1))
  rintro pairs hpl
  apply WP.spec_bind (fill_spec _ (fun v => v.val) pj out2_ok (alloc.vec.Vec.deref sorted1)
    0#usize (by simp) (alloc.vec.Vec.deref off) width.val (by simpa [Slice.length] using hl2)
    (fun j hj => by simp only [dv]; exact offs_cv hl2 hv2 j hj)
    (fun it h => (hkey1 it (by simpa using h)).1)
    (by simp only [Slice.length, dv]; omega) pairs (by rw [dv, hpl, alloc.vec.Vec.len_val]))
  rintro pairs1 hP2
  simp only [dv] at hP2
  unfold ix7_split
  apply WP.spec_bind (split7_loop_spec (alloc.vec.Vec.deref pairs1) (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by simp))
  rintro ⟨sups, keys⟩ ⟨hsu, hke⟩
  simp only [dv] at hsu hke
  have z0 : ((0#usize : Usize).val) = 0 := rfl
  have z1 : ((1#usize : Usize).val) = 1 := rfl
  rw [z0] at hP2 hv2
  rw [z1] at hP1
  show WP.spec (ok (Ix7.mk off keys sups (decide (Slice.len nf7 > 0#usize)))) _
  rw [WP.spec_ok]
  have hoff := offs_cv hl2 hv2
  have hP2l : pairs1.val.length = sorted1.val.length := hP2.len
  have hl2' : off.val.length = width.val + 1 := by
    have := hl2; simp only [alloc.vec.Vec.length] at this; omega
  have hsul : sups.val.length = pairs1.val.length := by rw [hsu]; simp
  have hkel : keys.val.length = pairs1.val.length := by rw [hke]; simp
  have isOf : ∀ it ∈ sorted1.val, ∃ a ∈ nf7.val, Is7 a it := fun it h => hsnd it ((hperm it).mp h)
  refine ⟨hl2', fun j hj => ?_, fun j hj => ?_, by rw [hkel, hsul], fun d hd p h1 h2 => ?_,
    fun d hd y z hyz => ?_, fun d hd p q h1 hpq h3 => ?_, ?_⟩
  all_goals (try dsimp only at hj)
  all_goals (try dsimp only)
  · rw [hoff j (by omega), hoff (j + 1) (by omega)]; exact cntLt_mono _ _ (by omega)
  · rw [hoff j (by omega), hsul, hP2l]; exact cntLt_le _ _ _
  · rw [hoff d (by omega)] at h1
    rw [hoff (d + 1) (by omega)] at h2
    obtain ⟨hp, it, hit, hk, he⟩ := pos_of_seg hP2 hd h1 h2
    obtain ⟨a, ha, i0, i1, i2, i3⟩ := isOf it hit
    rw [cv_of_map hke p hp, cv_of_map hsu p hp, he]
    exact ⟨a, ha, by rw [← i0, hk], by rw [← i3]; rfl, by rw [← i2]; rfl⟩
  · obtain ⟨a, ha, a0, a1, a2⟩ := hyz
    obtain ⟨it, hit, i0, i1, i2, i3⟩ := hcov a ha
    obtain ⟨p, h1, h2, h3⟩ := (seg_mem hP2 hd (pj it)).mpr
      ⟨it, (hperm it).mpr hit, by rw [i0, a0], rfl⟩
    have hp : p < pairs1.val.length := by
      have := cntLt_le sorted1.val 0 (d + 1); omega
    rw [List.getElem?_eq_getElem hp, Option.some.injEq] at h3
    refine ⟨p, by rw [hoff d (by omega)]; exact h1, by rw [hoff (d + 1) (by omega)]; exact h2, ?_, ?_⟩
    · rw [cv_of_map hke p hp, h3, ← a1, ← i3]; rfl
    · rw [cv_of_map hsu p hp, h3, ← a2, ← i2]; rfl
  · rw [hoff d (by omega)] at h1
    rw [hoff (d + 1) (by omega)] at h3
    obtain ⟨a, b, ha, hb, hab, hva, hvb, hka, hkb⟩ := seg_order hP2 hd h1 hpq h3
    have hp : p < pairs1.val.length := by have := cntLt_le sorted1.val 0 (d + 1); omega
    have hq : q < pairs1.val.length := by have := cntLt_le sorted1.val 0 (d + 1); omega
    rw [List.getElem?_eq_getElem hp, Option.some.injEq] at hva
    rw [List.getElem?_eq_getElem hq, Option.some.injEq] at hvb
    rw [cv_of_map hke p hp, cv_of_map hke q hq, hva, hvb]
    obtain ⟨_, _, -, j1, -, j3⟩ := isOf _ (List.getElem_mem ha)
    obtain ⟨_, _, -, k1, -, k3⟩ := isOf _ (List.getElem_mem hb)
    have e1 : ((pj sorted1.val[a]).val.getD 1 0#u32).val = ky sorted1.val[a] 1 := by
      rw [j1, ← j3]; rfl
    have e2 : ((pj sorted1.val[b]).val.getD 1 0#u32).val = ky sorted1.val[b] 1 := by
      rw [k1, ← k3]; rfl
    rw [e1, e2]
    exact placed_sorted hP1 (fun it h => (hkey it h).2) hab hb
  · simp only [gt_iff_lt, decide_eq_true_eq]
    constructor
    · intro h hn
      have : (Slice.len nf7).val = 0 := by rw [Slice.len_val]; simp [Slice.length, hn]
      exact absurd h (by intro h'; have : (0#usize).val < (Slice.len nf7).val := h'; omega)
    · intro hn
      show (0#usize).val < (Slice.len nf7).val
      rw [Slice.len_val]
      have := List.length_pos_of_ne_nil hn
      simpa [Slice.length] using this

theorem scan0_spec (v : alloc.vec.Vec U32) (r2 : U32) (e lo : Usize) (he : e.val ≤ v.val.length)
    (hlo : lo.val ≤ e.val) :
    WP.spec (ix7_sups_loop0 v r2 e lo) fun lo' => lo.val ≤ lo'.val ∧ lo'.val ≤ e.val ∧
      (∀ p, lo.val ≤ p → p < lo'.val → cv v p < r2.val) ∧
      (lo'.val < e.val → r2.val ≤ cv v lo'.val) := by
  unfold ix7_sups_loop0
  apply loop.spec_decr_nat (fun x : Usize => e.val - x.val)
    (fun x : Usize => lo.val ≤ x.val ∧ x.val ≤ e.val ∧ ∀ p, lo.val ≤ p → p < x.val → cv v p < r2.val)
  · rintro x ⟨h0, h1, h2⟩
    unfold ix7_sups_loop0.body
    by_cases hlt : x < e
    · have hlt' : x.val < e.val := hlt
      rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec v x (by show x.val < v.val.length; omega))
      rintro y rfl
      have hyv : (v.val[x.val]'(by omega)).val = cv v x.val := by rw [cv_get]
      by_cases hy : v.val[x.val]'(by omega) < r2
      · have hy' : (v.val[x.val]'(by omega)).val < r2.val := hy
        rw [if_pos hy]
        apply WP.spec_bind (Usize.add_spec (x := x) (y := 1#usize) (by simp; scalar_tac))
        rintro x' hx'
        replace hx' : x'.val = x.val + 1 := by simpa using hx'
        rw [WP.spec_ok]
        refine ⟨⟨by omega, by omega, fun p hp1 hp2 => ?_⟩, by omega⟩
        by_cases hpx : p < x.val
        · exact h2 p hp1 hpx
        · rw [show p = x.val by omega, ← hyv]; exact hy'
      · have hy' : ¬ (v.val[x.val]'(by omega)).val < r2.val := hy
        rw [if_neg hy, WP.spec_ok]
        exact ⟨h0, h1, h2, fun _ => by rw [← hyv]; omega⟩
    · have : ¬ x.val < e.val := hlt
      rw [if_neg hlt, WP.spec_ok]
      exact ⟨h0, h1, h2, fun h => absurd h this⟩
  · exact ⟨le_refl _, hlo, fun p h1 h2 => absurd h2 (by omega)⟩

theorem scan1_spec (v : alloc.vec.Vec U32) (r2 : U32) (e hi : Usize) (he : e.val ≤ v.val.length)
    (hhi : hi.val ≤ e.val) :
    WP.spec (ix7_sups_loop1 v r2 e hi) fun hi' => hi.val ≤ hi'.val ∧ hi'.val ≤ e.val ∧
      (∀ p, hi.val ≤ p → p < hi'.val → cv v p = r2.val) ∧
      (hi'.val < e.val → cv v hi'.val ≠ r2.val) := by
  unfold ix7_sups_loop1
  apply loop.spec_decr_nat (fun x : Usize => e.val - x.val)
    (fun x : Usize => hi.val ≤ x.val ∧ x.val ≤ e.val ∧ ∀ p, hi.val ≤ p → p < x.val → cv v p = r2.val)
  · rintro x ⟨h0, h1, h2⟩
    unfold ix7_sups_loop1.body
    by_cases hlt : x < e
    · have hlt' : x.val < e.val := hlt
      rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec v x (by show x.val < v.val.length; omega))
      rintro y rfl
      have hyv : (v.val[x.val]'(by omega)).val = cv v x.val := by rw [cv_get]
      by_cases hy : v.val[x.val]'(by omega) = r2
      · rw [if_pos hy]
        apply WP.spec_bind (Usize.add_spec (x := x) (y := 1#usize) (by simp; scalar_tac))
        rintro x' hx'
        replace hx' : x'.val = x.val + 1 := by simpa using hx'
        rw [WP.spec_ok]
        refine ⟨⟨by omega, by omega, fun p hp1 hp2 => ?_⟩, by omega⟩
        by_cases hpx : p < x.val
        · exact h2 p hp1 hpx
        · rw [show p = x.val by omega, ← hyv, hy]
      · rw [if_neg hy, WP.spec_ok]
        refine ⟨h0, h1, h2, fun _ h => hy ?_⟩
        rw [← hyv] at h
        exact UScalar.eq_of_val_eq h
    · have : ¬ x.val < e.val := hlt
      rw [if_neg hlt, WP.spec_ok]
      exact ⟨h0, h1, h2, fun h => absurd h this⟩
  · exact ⟨le_refl _, hhi, fun p h1 h2 => absurd h2 (by omega)⟩

/-- **`ix7_sups`** (`RulesOK.nf7`). -/
theorem sups7_spec {nf7 : Slice (Array U32 3#usize)} {W : Nat} {ix : Ix7}
    (hok : Ix7OK nf7 W ix) (hH : Build7Hyp nf7 W) (r1 r2 : U32) :
    WP.spec (ix7_sups ix r1 r2) fun s => ELCore.Lists s.val (fun t => Tr nf7 r1.val r2.val t) := by
  have := hH.wu
  unfold ix7_sups
  apply WP.spec_bind (cast_u32 r1)
  rintro k hk
  have hlv : (alloc.vec.Vec.len ix.off).val = W + 1 := by
    rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; rw [hok.offLen]
  apply WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len ix.off) (y := 1#usize) (by
    rw [hlv]; simp))
  rintro m hm
  replace hm : m.val = W := by
    have h1 : m.val = (alloc.vec.Vec.len ix.off).val - (1#usize).val := hm.1
    rw [hlv] at h1; simpa using h1
  by_cases hlt : k < m
  · have hkW : k.val < W := by have : k.val < m.val := hlt; omega
    rw [if_pos hlt]
    apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
    rintro k1 hk1
    replace hk1 : k1.val = k.val + 1 := by simpa using hk1
    have hl : k1.val < ix.off.val.length := by rw [hok.offLen]; omega
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ix.off k1 hl)
    rintro y hy
    apply WP.spec_bind (cast_u32 y)
    rintro e he
    have hl0 : k.val < ix.off.val.length := by rw [hok.offLen]; omega
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ix.off k hl0)
    rintro x hx
    apply WP.spec_bind (cast_u32 x)
    rintro a ha
    have hav : a.val = cv ix.off k.val := by rw [ha, hx, cv_get]
    have hev : e.val = cv ix.off (k.val + 1) := by
      rw [he, hy, cv, List.getD_eq_getElem?_getD, ← hk1, List.getElem?_eq_getElem hl]; rfl
    have hae : a.val ≤ e.val := by rw [hav, hev]; exact hok.offMono _ (by omega)
    have hes : e.val ≤ ix.sups.val.length := by rw [hev]; exact hok.offLast _ (by omega)
    have hek : e.val ≤ ix.keys.val.length := by rw [hok.klen]; exact hes
    apply WP.spec_bind (scan0_spec ix.keys r2 e a hek hae)
    rintro lo ⟨l0, l1, l2, l3⟩
    apply WP.spec_bind (scan1_spec ix.keys r2 e lo hek l1)
    rintro hi ⟨m0, m1, m2, m3⟩
    apply WP.spec_mono (vec_range_spec ix.sups lo hi m0 (by omega))
    intro s hs n
    rw [hs, ← hk]
    have hsrt := hok.sorted k.val hkW
    rw [← hav, ← hev] at hsrt
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, p1, p2, p3⟩ := (mem_slice_iff _ _ _ (by omega) x).mp hx
      have hpv : cv ix.sups p = x.val := by
        unfold cv; rw [List.getD_eq_getElem?_getD, p3]; rfl
      have := hok.mem k.val hkW p (by rw [← hav]; omega) (by rw [← hev]; omega)
      rw [m2 p p1 p2, hpv] at this
      exact this
    · intro htr
      obtain ⟨p, p1, p2, p3, p4⟩ := hok.cover k.val hkW _ _ htr
      rw [← hav] at p1
      rw [← hev] at p2
      have hplo : lo.val ≤ p := by
        by_contra hc
        have := l2 p p1 (by omega); omega
      have hlok : lo.val < e.val → r2.val ≤ cv ix.keys lo.val := l3
      have hphi : p < hi.val := by
        by_contra hc
        have hhe : hi.val < e.val := by omega
        have hne := m3 hhe
        have hge : r2.val ≤ cv ix.keys hi.val := by
          have h0 := hlok (by omega)
          rcases Nat.eq_or_lt_of_le m0 with heq | hlt2
          · rw [← heq]; exact h0
          · exact h0.trans (hsrt _ _ (by omega) hlt2 hhe)
        rcases Nat.eq_or_lt_of_le (show hi.val ≤ p by omega) with heq | hlt2
        · exact hne (by rw [heq, p3])
        · have := hsrt _ _ (by omega) hlt2 p2
          omega
      have hp : p < ix.sups.val.length := by omega
      refine ⟨ix.sups.val[p], (mem_slice_iff _ _ _ (by omega) _).mpr
        ⟨p, hplo, hphi, List.getElem?_eq_getElem hp⟩, ?_⟩
      rw [← p4, cv_get]
  · have hge : W ≤ r1.val := by
      have : ¬ k.val < m.val := hlt
      rw [hm, hk] at this; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec ix.sups 0#usize 0#usize (by simp) (by simp))
    intro s hs n
    rw [hs]
    refine ⟨fun ⟨x, hx, _⟩ => by simp [List.slice] at hx, fun h => ?_⟩
    obtain ⟨a', ha', h0, -⟩ := h
    have := hH.ids a' ha' 0 (by omega); omega

end IdxCore
