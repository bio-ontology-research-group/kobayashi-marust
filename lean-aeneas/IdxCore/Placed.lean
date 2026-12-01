import IdxCore.Items

/-!
# Consequences of `Placed`

`placed_mem`: the output of a placement holds exactly the projections of the
items (both directions); `placed_sorted`: with the identity projection the
output is sorted by the key; `placed_seg`: the segment of key `k` holds
exactly the projections of the items with key `k`, and positions in the
segment come from items in input order.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

variable {β : Type}

theorem seg_exists (f : Nat → Nat) (hf : ∀ k, f k ≤ f (k + 1)) (p : Nat) :
    ∀ W, f 0 ≤ p → p < f W → ∃ k, k < W ∧ f k ≤ p ∧ p < f (k + 1)
  | 0, h0, hW => absurd hW (by omega)
  | W + 1, h0, hW => by
      by_cases h : f W ≤ p
      · exact ⟨W, by omega, h, hW⟩
      · obtain ⟨k, hk, h1, h2⟩ := seg_exists f hf p W h0 (by omega)
        exact ⟨k, by omega, h1, h2⟩

theorem cntLt_zero (L : List It) (c : Nat) : cntLt L c 0 = 0 := by
  simp [cntLt]

/-- Every output position holds the projection of some item, and every
item's projection is at some position. -/
theorem placed_mem {O : Type} {Vf : O → List β} {o : O} {proj : It → β} {L : List It} {c W : Nat}
    (hP : Placed Vf proj L c W o) (hk : ∀ it ∈ L, ky it c < W) :
    (∀ p, p < L.length → ∃ j, j < L.length ∧ (Vf o)[p]? = (L[j]?).map proj) ∧
    (∀ j, j < L.length → ∃ p, p < L.length ∧ (Vf o)[p]? = (L[j]?).map proj) := by
  obtain ⟨σ, h1, h2, -⟩ := hP.sig
  have hW : cntLt L c W = L.length := cntLt_all L c W hk
  refine ⟨fun p hp => ?_, fun j hj => ?_⟩
  · obtain ⟨k, hkW, hk1, hk2⟩ := seg_exists (cntLt L c) (fun k => cntLt_mono L c (by omega)) p W
      (by rw [cntLt_zero]; omega) (by rw [hW]; exact hp)
    obtain ⟨a1, -, a3⟩ := h1 k hkW p hk1 hk2
    exact ⟨σ p, a1, a3⟩
  · obtain ⟨p, b1, b2, b3⟩ := h2 j hj
    have hkj : kyAt L c j < W := by rw [kyAt_get _ _ _ hj]; exact hk _ (List.getElem_mem _)
    have := cntLt_le L c (kyAt L c j + 1)
    obtain ⟨-, -, a3⟩ := h1 _ hkj p b1 b2
    exact ⟨p, by omega, by rw [a3, b3]⟩

/-- The key of the item at an output position, through its segment. -/
theorem placed_key {O : Type} {Vf : O → List β} {o : O} {proj : It → β} {L : List It} {c W : Nat}
    (hP : Placed Vf proj L c W o) {k p : Nat} (hk : k < W)
    (h1 : cntLt L c k ≤ p) (h2 : p < cntLt L c (k + 1)) :
    ∃ j, j < L.length ∧ kyAt L c j = k ∧ (Vf o)[p]? = (L[j]?).map proj := by
  obtain ⟨σ, hs1, -, -⟩ := hP.sig
  obtain ⟨a1, a2, a3⟩ := hs1 k hk p h1 h2
  exact ⟨σ p, a1, a2, a3⟩

end IdxCore

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

theorem mem_slice_iff {α : Type} (l : List α) (a b : Nat) (hb : b ≤ l.length) (x : α) :
    x ∈ l.slice a b ↔ ∃ p, a ≤ p ∧ p < b ∧ l[p]? = some x := by
  unfold List.slice
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_take] at hi
    split at hi
    · rw [List.getElem?_drop] at hi
      exact ⟨a + i, by omega, by omega, hi⟩
    · simp at hi
  · rintro ⟨p, h1, h2, h3⟩
    refine ⟨p - a, ?_⟩
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show a + (p - a) = p by omega]
    exact h3

/-- Entry `j` of a `u32` slice (0 outside). -/
def sv (s : Slice U32) (j : Nat) : Nat := (s.val.getD j 0#u32).val

theorem range_index_spec {α : Type} (s : Slice α) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.length) :
    WP.spec (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := a, «end» := b }) fun r => r.val = s.val.slice a.val b.val := by
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only
  rw [if_pos ⟨hab, hb⟩, WP.spec_ok]
  exact Slice.from_val _ _

/-- **`ix_seg2`**: the segment `off[k]..off[k + 1]` of `data`, or empty. -/
theorem seg2_spec (off : Slice U32) (data : Slice (Array U32 2#usize)) (k : Usize)
    (hk : k.val + 1 < Usize.max)
    (hmono : ∀ j, j + 1 < off.val.length → sv off j ≤ sv off (j + 1))
    (hlast : ∀ j, j < off.val.length → sv off j ≤ data.val.length) :
    WP.spec (ix_seg2 off data k) fun s =>
      (k.val + 1 < off.val.length → s.val = data.val.slice (sv off k.val) (sv off (k.val + 1))) ∧
      (¬ k.val + 1 < off.val.length → s.val = []) := by
  unfold ix_seg2
  apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
  rintro k1 hk1
  replace hk1 : k1.val = k.val + 1 := by simpa using hk1
  by_cases hlt : k1 < Slice.len off
  · have hlt' : k.val + 1 < off.val.length := by
      have : k1.val < (Slice.len off).val := hlt
      rw [Slice.len_val, hk1] at this; exact this
    rw [if_pos hlt]
    apply WP.spec_bind (Slice.index_usize_spec off k (by simp [Slice.length]; omega))
    rintro x hx
    apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize x (u32_le_usize x))
    rintro a ha
    apply WP.spec_bind (Slice.index_usize_spec off k1 (by simp [Slice.length]; omega))
    rintro y hy
    apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize y (u32_le_usize y))
    rintro b hb
    have hav : a.val = sv off k.val := by rw [ha, hx, sv, List.getD_eq_getElem]
    have hbv : b.val = sv off (k.val + 1) := by
      rw [hb, hy, sv, List.getD_eq_getElem?_getD, ← hk1, List.getElem?_eq_getElem (by omega)]; rfl
    apply WP.spec_mono (range_index_spec data a b (by rw [hav, hbv]; exact hmono _ hlt')
      (by rw [hbv]; exact hlast _ hlt'))
    intro r hr
    exact ⟨fun _ => by rw [hr, hav, hbv], fun h => absurd hlt' h⟩
  · have hge : ¬ k.val + 1 < off.val.length := by
      intro h; apply hlt
      show k1.val < (Slice.len off).val; rw [Slice.len_val, hk1]; exact h
    rw [if_neg hlt]
    apply WP.spec_mono (range_index_spec data 0#usize 0#usize (by simp) (by simp))
    intro r hr
    exact ⟨fun h => absurd h hge, fun _ => by rw [hr]; simp⟩

end IdxCore
