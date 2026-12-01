import IdxCore.Segs

/-!
# `idxcore::ix_build`

`build_spec`: from axiom slices with every id below `W` (and the `u32`
ranges of the keys and counts), `ix_build` returns an index `IxOK`: every
offset table monotone and in range, and the segments of every `d < W` hold
exactly its NF1 conclusions, NF2 candidates (sorted by partner), NF3 edges,
NF4 axioms; the bottom table is NF5; `has_nf4` says whether NF4 is empty.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- An NF1 pair `(d, e)` of the slice. -/
def Pr (nf : Slice (Array U32 2#usize)) (d e : Nat) : Prop := ∃ a ∈ nf.val, g2 a 0 = d ∧ g2 a 1 = e

/-- The segment `k` of a table. -/
def seg {β : Type} (off : alloc.vec.Vec U32) (data : alloc.vec.Vec β) (k : Nat) : List β :=
  data.val.slice (cv off k) (cv off (k + 1))

structure IxOK (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (W : Nat) (ix : IxCore) : Prop where
  offLen : ix.off.val.length = 3 * W + 1
  offMono : ∀ j, j + 1 < ix.off.val.length → cv ix.off j ≤ cv ix.off (j + 1)
  offLast : ∀ j, j < ix.off.val.length → cv ix.off j ≤ ix.pairs.val.length
  off1Len : ix.off1.val.length = W + 1
  off1Mono : ∀ j, j + 1 < ix.off1.val.length → cv ix.off1 j ≤ cv ix.off1 (j + 1)
  off1Last : ∀ j, j < ix.off1.val.length → cv ix.off1 j ≤ ix.sups.val.length
  botLen : ix.bottom.val.length = W
  m2 : ∀ d, d < W → ∀ x, x ∈ seg ix.off ix.pairs (3 * d) ↔
    Tr nf2 d (p0 x) (p1 x) ∨ Tr nf2 (p0 x) d (p1 x)
  s2 : ∀ d, d < W → ((seg ix.off ix.pairs (3 * d)).map p0).Pairwise (· ≤ ·)
  m3 : ∀ d, d < W → ∀ x, x ∈ seg ix.off ix.pairs (3 * d + 1) ↔ Tr nf3 d (p0 x) (p1 x)
  m4 : ∀ d, d < W → ∀ x, x ∈ seg ix.off ix.pairs (3 * d + 2) ↔ Tr nf4 (p0 x) d (p1 x)
  m1 : ∀ d, d < W → ∀ e : U32, e ∈ seg ix.off1 ix.sups d ↔ Pr nf1 d e.val
  bot : ∀ k, k < W → (ix.bottom.val.getD k false = true ↔ ∃ x ∈ nf5.val, x.val = k)
  h4 : ix.has_nf4 = true ↔ nf4.val ≠ []

/-- Membership is kept by a placement with the identity projection. -/
theorem placed_perm {O : Type} {Vf : O → List It} {o : O} {L : List It} {c W : Nat}
    (hP : Placed Vf id L c W o) (hk : ∀ it ∈ L, ky it c < W) (it : It) :
    it ∈ Vf o ↔ it ∈ L := by
  obtain ⟨h1, h2⟩ := placed_mem hP hk
  have hlen := hP.len
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
    obtain ⟨j, hj, hv⟩ := h1 p (by omega)
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hj] at hv
    simp only [Option.map_some, Option.some.injEq, id] at hv
    rw [hv]; exact List.getElem_mem _
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    obtain ⟨p, hp, hv⟩ := h2 j hj
    rw [List.getElem?_eq_getElem hj] at hv
    simp only [Option.map_some, id] at hv
    exact List.mem_of_getElem? hv

theorem zeros4_spec (n : Usize) :
    WP.spec (ix_zeros4 n) fun v => v.val.length = n.val := by
  unfold ix_zeros4 ix_zeros4_loop
  apply loop.spec_decr_nat (fun v : alloc.vec.Vec (Array U32 4#usize) => n.val - v.val.length)
    (fun v : alloc.vec.Vec (Array U32 4#usize) => v.val.length ≤ n.val)
  · intro v hv
    unfold ix_zeros4_loop.body
    by_cases hlt : alloc.vec.Vec.len v < n
    · have hlt' : v.val.length < n.val := by
        have : (alloc.vec.Vec.len v).val < n.val := hlt
        rwa [alloc.vec.Vec.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (alloc.vec.Vec.push_spec v _ (by have := n.hBounds; scalar_tac))
      rintro v1 h1
      rw [WP.spec_ok]; dsimp only
      rw [h1, List.length_append]; simp only [List.length_singleton]; omega
    · have hge : n.val ≤ v.val.length := by
        have : ¬ (alloc.vec.Vec.len v).val < n.val := hlt
        rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length] at this; omega
      rw [if_neg hlt, WP.spec_ok]; omega
  · simp [alloc.vec.Vec.new]

theorem zeros2_spec (n : Usize) :
    WP.spec (ix_zeros2 n) fun v => v.val.length = n.val := by
  unfold ix_zeros2 ix_zeros2_loop
  apply loop.spec_decr_nat (fun v : alloc.vec.Vec (Array U32 2#usize) => n.val - v.val.length)
    (fun v : alloc.vec.Vec (Array U32 2#usize) => v.val.length ≤ n.val)
  · intro v hv
    unfold ix_zeros2_loop.body
    by_cases hlt : alloc.vec.Vec.len v < n
    · have hlt' : v.val.length < n.val := by
        have : (alloc.vec.Vec.len v).val < n.val := hlt
        rwa [alloc.vec.Vec.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (alloc.vec.Vec.push_spec v _ (by have := n.hBounds; scalar_tac))
      rintro v1 h1
      rw [WP.spec_ok]; dsimp only
      rw [h1, List.length_append]; simp only [List.length_singleton]; omega
    · have hge : n.val ≤ v.val.length := by
        have : ¬ (alloc.vec.Vec.len v).val < n.val := hlt
        rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length] at this; omega
      rw [if_neg hlt, WP.spec_ok]; omega
  · simp [alloc.vec.Vec.new]

/-- The bottom loop. -/
theorem build_loop_spec (nf5 : Slice U32) (W : Nat) (hb : ∀ x ∈ nf5.val, x.val < W)
    (bottom : alloc.vec.Vec Bool) (i : Usize) (hl : bottom.val.length = W) (hi : i.val ≤ nf5.val.length)
    (hv : ∀ k, k < W → (bottom.val.getD k false = true ↔ ∃ x ∈ nf5.val.take i.val, x.val = k)) :
    WP.spec (ix_build_loop nf5 bottom i) fun r => r.val.length = W ∧
      ∀ k, k < W → (r.val.getD k false = true ↔ ∃ x ∈ nf5.val, x.val = k) := by
  unfold ix_build_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec Bool × Usize => nf5.val.length - p.2.val)
    (fun p : alloc.vec.Vec Bool × Usize => p.1.val.length = W ∧ p.2.val ≤ nf5.val.length ∧
      ∀ k, k < W → (p.1.val.getD k false = true ↔ ∃ x ∈ nf5.val.take p.2.val, x.val = k))
  · rintro ⟨b, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv ⊢
    unfold ix_build_loop.body
    by_cases hlt : i < Slice.len nf5
    · have hlt' := len_lt nf5 i hlt
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec nf5 i hlt')
      rintro x hx
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize x (u32_le_usize x))
      rintro k hk
      have hkW : k.val < W := by rw [hk, hx]; exact hb _ (List.getElem_mem _)
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec b k (by
        show k.val < b.val.length; omega))
      rintro ⟨y, back⟩ ⟨-, rfl⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
        have := Slice.length_ineq nf5; simp at hlt' ⊢; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]; dsimp only
      have hs : (b.set k true).val = b.val.set k.val true := by simp [alloc.vec.Vec.set_val_eq]
      refine ⟨⟨by rw [hs]; simp [hl], by omega, fun j hj => ?_⟩, by omega⟩
      rw [hi', FlatCore.take_succ_of_lt _ _ hlt', hs]
      simp only [List.mem_append, List.mem_singleton]
      by_cases hjk : j = k.val
      · subst hjk
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega : k.val < b.val.length),
          Option.getD_some, true_iff]
        exact ⟨_, Or.inr rfl, by rw [hk, hx]⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjk), ← List.getD_eq_getElem?_getD,
          hv j hj]
        constructor
        · rintro ⟨x, h1, h2⟩; exact ⟨x, Or.inl h1, h2⟩
        · rintro ⟨x', h1 | h1, h2⟩
          · exact ⟨x', h1, h2⟩
          · subst h1; exact absurd (by rw [← h2, hk, hx]) hjk
    · have hge : i.val = nf5.val.length := by
        have h1 : ¬ i.val < nf5.val.length := fun h => hlt (by
          have : i.val < (Slice.len nf5).val := by rw [Slice.len_val]; exact h
          exact this)
        omega
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv k hk, hge, List.take_length]
  · exact ⟨hl, hi, hv⟩

end IdxCore

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

@[simp] theorem dv {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val :=
  by simp [alloc.vec.Vec.deref]

/-- The offsets of `offsets_spec`, read with `cv`. -/
theorem offs_cv {r : alloc.vec.Vec U32} {L : List It} {c W : Nat}
    (hl : r.length = W + 1) (hv : ∀ j (h : j < r.val.length), (r.val[j]).val = cntLt L c j) :
    ∀ j, j ≤ W → cv r j = cntLt L c j := by
  intro j hj
  have : j < r.val.length := by simp [alloc.vec.Vec.length] at hl; omega
  rw [cv_get r j this, hv j this]

/-- Segment membership, through the offsets. -/
theorem seg_iff {β : Type} {off : alloc.vec.Vec U32} {data : alloc.vec.Vec β} {L : List It}
    {c W : Nat} (hoff : ∀ j, j ≤ W → cv off j = cntLt L c j) (hlen : data.val.length = L.length)
    {k : Nat} (hk : k < W) (x : β) :
    x ∈ seg off data k ↔ ∃ p, cntLt L c k ≤ p ∧ p < cntLt L c (k + 1) ∧ data.val[p]? = some x := by
  unfold seg
  rw [hoff k (by omega), hoff (k + 1) (by omega)]
  exact mem_slice_iff _ _ _ (by rw [hlen]; exact cntLt_le _ _ _) x

end IdxCore

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

/-- The hypotheses of `build_spec`: ids below `W`, keys and counts in range. -/
structure BuildHyp (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (W : Nat) : Prop where
  i1 : ∀ a ∈ nf1.val, ∀ j, j < 2 → g2 a j < W
  i2 : ∀ a ∈ nf2.val, ∀ j, j < 3 → g3 a j < W
  i3 : ∀ a ∈ nf3.val, ∀ j, j < 3 → g3 a j < W
  i4 : ∀ a ∈ nf4.val, ∀ j, j < 3 → g3 a j < W
  i5 : ∀ x ∈ nf5.val, x.val < W
  kw : 3 * W + 3 ≤ U32.max
  kwu : 3 * W + 1 < Usize.max
  cnt : 2 * (nf2.val.length + nf3.val.length + nf4.val.length) ≤ U32.max
  cnt1 : 2 * nf1.val.length ≤ U32.max
  cntu : 2 * (nf2.val.length + nf3.val.length + nf4.val.length) < Usize.max
  cnt1u : 2 * nf1.val.length < Usize.max

theorem hb3_of {a : Array U32 3#usize} {W : Nat} (h : ∀ j, j < 3 → g3 a j < W)
    (kw : 3 * W + 3 ≤ U32.max) : HB3 a := fun j hj => by have := h j hj; omega

/-- The item keys and sort columns are in range. -/
theorem items_keys {nf2 nf3 nf4 : Slice (Array U32 3#usize)} {W : Nat} {items : alloc.vec.Vec It}
    (hI : ItemsOK nf2 nf3 nf4 items) (h2 : ∀ a ∈ nf2.val, ∀ j, j < 3 → g3 a j < W)
    (h3 : ∀ a ∈ nf3.val, ∀ j, j < 3 → g3 a j < W) (h4 : ∀ a ∈ nf4.val, ∀ j, j < 3 → g3 a j < W) :
    ∀ it ∈ items.val, ky it 0 < 3 * W ∧ ky it 1 < W := by
  intro it hit
  rcases hI.sound it hit with ⟨a, ha, h | h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · have := h2 a ha 0 (by omega); have := h2 a ha 1 (by omega)
    rw [h.1, h.2.1]; omega
  · have := h2 a ha 0 (by omega); have := h2 a ha 1 (by omega)
    rw [h.1, h.2.1]; omega
  · have := h3 a ha 0 (by omega)
    rw [h.1, h.2.1]; omega
  · have := h4 a ha 0 (by omega); have := h4 a ha 1 (by omega)
    rw [h.1, h.2.1]; omega

theorem ky1_eq_c2 {nf2 nf3 nf4 : Slice (Array U32 3#usize)} {items : alloc.vec.Vec It}
    (hI : ItemsOK nf2 nf3 nf4 items) {it : It} (hit : it ∈ items.val) {d : Nat}
    (hk : ky it 0 = 3 * d) : ky it 1 = (c2 it).val := by
  rcases hI.sound it hit with ⟨a, ha, h | h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · rw [h.2.1, h.2.2.1]
  · rw [h.2.1, h.2.2.1]
  · have := h.1; omega
  · have := h.1; omega

theorem m2_items {nf2 nf3 nf4 : Slice (Array U32 3#usize)} {items : alloc.vec.Vec It}
    (hI : ItemsOK nf2 nf3 nf4 items) (d : Nat) (x : Array U32 2#usize) :
    (∃ it ∈ items.val, ky it 0 = 3 * d ∧ pj it = x) ↔
      Tr nf2 d (p0 x) (p1 x) ∨ Tr nf2 (p0 x) d (p1 x) := by
  constructor
  · rintro ⟨it, hit, hk, rfl⟩
    rw [p0_pj, p1_pj]
    rcases hI.sound it hit with ⟨a, ha, h | h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact Or.inl ⟨a, ha, by have := h.1; omega, h.2.2.1.symm, h.2.2.2.symm⟩
    · exact Or.inr ⟨a, ha, h.2.2.1.symm, by have := h.1; omega, h.2.2.2.symm⟩
    · have := h.1; omega
    · have := h.1; omega
  · rintro (⟨a, ha, e0, e1, e2⟩ | ⟨a, ha, e0, e1, e2⟩)
    · obtain ⟨it, hit, h⟩ := (hI.c2 a ha).1
      exact ⟨it, hit, by rw [h.1, e0], arr2_ext _ _ (by rw [p0_pj, h.2.2.1, e1])
        (by rw [p1_pj, h.2.2.2, e2])⟩
    · obtain ⟨it, hit, h⟩ := (hI.c2 a ha).2
      exact ⟨it, hit, by rw [h.1, e1], arr2_ext _ _ (by rw [p0_pj, h.2.2.1, e0])
        (by rw [p1_pj, h.2.2.2, e2])⟩

theorem m3_items {nf2 nf3 nf4 : Slice (Array U32 3#usize)} {items : alloc.vec.Vec It}
    (hI : ItemsOK nf2 nf3 nf4 items) (d : Nat) (x : Array U32 2#usize) :
    (∃ it ∈ items.val, ky it 0 = 3 * d + 1 ∧ pj it = x) ↔ Tr nf3 d (p0 x) (p1 x) := by
  constructor
  · rintro ⟨it, hit, hk, rfl⟩
    rw [p0_pj, p1_pj]
    rcases hI.sound it hit with ⟨a, ha, h | h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · have := h.1; omega
    · have := h.1; omega
    · exact ⟨a, ha, by have := h.1; omega, h.2.2.1.symm, h.2.2.2.symm⟩
    · have := h.1; omega
  · rintro ⟨a, ha, e0, e1, e2⟩
    obtain ⟨it, hit, h⟩ := hI.c3 a ha
    exact ⟨it, hit, by rw [h.1, e0], arr2_ext _ _ (by rw [p0_pj, h.2.2.1, e1])
      (by rw [p1_pj, h.2.2.2, e2])⟩

theorem m4_items {nf2 nf3 nf4 : Slice (Array U32 3#usize)} {items : alloc.vec.Vec It}
    (hI : ItemsOK nf2 nf3 nf4 items) (d : Nat) (x : Array U32 2#usize) :
    (∃ it ∈ items.val, ky it 0 = 3 * d + 2 ∧ pj it = x) ↔ Tr nf4 (p0 x) d (p1 x) := by
  constructor
  · rintro ⟨it, hit, hk, rfl⟩
    rw [p0_pj, p1_pj]
    rcases hI.sound it hit with ⟨a, ha, h | h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · have := h.1; omega
    · have := h.1; omega
    · have := h.1; omega
    · exact ⟨a, ha, h.2.2.1.symm, by have := h.1; omega, h.2.2.2.symm⟩
  · rintro ⟨a, ha, e0, e1, e2⟩
    obtain ⟨it, hit, h⟩ := hI.c4 a ha
    exact ⟨it, hit, by rw [h.1, e1], arr2_ext _ _ (by rw [p0_pj, h.2.2.1, e0])
      (by rw [p1_pj, h.2.2.2, e2])⟩

theorem m1_items {nf1 : Slice (Array U32 2#usize)} {items : alloc.vec.Vec It}
    (hJ : Items1OK nf1 items) (d : Nat) (e : U32) :
    (∃ it ∈ items.val, ky it 0 = d ∧ c2 it = e) ↔ Pr nf1 d e.val := by
  constructor
  · rintro ⟨it, hit, hk, rfl⟩
    obtain ⟨a, ha, h⟩ := hJ.sound it hit
    exact ⟨a, ha, by rw [← hk, h.1], h.2.2.1.symm⟩
  · rintro ⟨a, ha, e0, e1⟩
    obtain ⟨it, hit, h⟩ := hJ.compl a ha
    exact ⟨it, hit, by rw [h.1, e0], UScalar.eq_of_val_eq (by rw [h.2.2.1, e1])⟩

theorem pairwise_slice {β : Type} {l : List β} {a b : Nat} (hb : b ≤ l.length) (f : β → Nat)
    (h : ∀ p q (hp : p < l.length) (hq : q < l.length), a ≤ p → p < q → q < b → f l[p] ≤ f l[q]) :
    ((l.slice a b).map f).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hl : (l.slice a b).length = min (l.length - a) (b - a) := List.slice_length a b l
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
  exact h _ _ _ _ (by omega) (by omega) (by omega)

/-- **`ix_build`.** -/
theorem build_spec (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (width : Usize) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 width.val) :
    WP.spec (ix_build nf1 nf2 nf3 nf4 nf5 width) fun ix =>
      IxOK nf1 nf2 nf3 nf4 nf5 width.val ix := by
  have kw := hH.kw
  have kwu := hH.kwu
  unfold ix_build
  apply WP.spec_bind (items_spec nf2 nf3 nf4 (fun a ha => hb3_of (hH.i2 a ha) kw)
    (fun a ha => hb3_of (hH.i3 a ha) kw) (fun a ha => hb3_of (hH.i4 a ha) kw) hH.cntu)
  rintro items hI
  have hkey := items_keys hI hH.i2 hH.i3 hH.i4
  have hil : items.val.length ≤ U32.max := le_trans hI.len hH.cnt
  -- pass 1: by the sort column
  apply WP.spec_bind (offsets_spec (alloc.vec.Vec.deref items) 1#usize (by simp) width
    (by omega) (fun it h => (hkey it (by simpa using h)).2) (by simpa [Slice.length] using hil))
  rintro offs ⟨hl0, hv0⟩
  simp only [dv] at hv0
  apply WP.spec_bind (zeros4_spec (alloc.vec.Vec.len items))
  rintro sorted hsl
  apply WP.spec_bind (fill_spec _ (fun v => v.val) id out4_ok (alloc.vec.Vec.deref items) 1#usize
    (by simp) (alloc.vec.Vec.deref offs) width.val (by simpa [Slice.length] using hl0)
    (fun j hj => by simp only [dv]; exact offs_cv hl0 hv0 j hj) (fun it h => (hkey it (by simpa using h)).2)
    (by simpa [Slice.length] using hil) sorted (by
      rw [dv, hsl, alloc.vec.Vec.len_val]))
  rintro sorted1 hP1
  simp only [dv] at hP1
  have hperm := placed_perm hP1 (fun it h => (hkey it h).2)
  have hs1l : sorted1.val.length = items.val.length := hP1.len
  have hkey1 : ∀ it ∈ sorted1.val, ky it 0 < 3 * width.val ∧ ky it 1 < width.val :=
    fun it h => hkey it ((hperm it).mp h)
  -- pass 2: by the key
  apply WP.spec_bind (UScalar.mul_spec (x := 3#usize) (y := width) (by
    have h3 : (3#usize : Usize).val = 3 := rfl
    rw [h3]; scalar_tac))
  rintro w3 hw3
  have hw3' : w3.val = 3 * width.val := by rw [hw3]; rfl
  apply WP.spec_bind (offsets_spec (alloc.vec.Vec.deref sorted1) 0#usize (by simp) w3
    (by omega) (fun it h => by rw [hw3']; exact (hkey1 it (by simpa using h)).1)
    (by simp only [Slice.length, dv]; omega))
  rintro off ⟨hl2, hv2⟩
  simp only [dv] at hv2
  apply WP.spec_bind (zeros2_spec (alloc.vec.Vec.len sorted1))
  rintro pairs hpl
  apply WP.spec_bind (fill_spec _ (fun v => v.val) pj out2_ok (alloc.vec.Vec.deref sorted1)
    0#usize (by simp) (alloc.vec.Vec.deref off) w3.val (by simpa [Slice.length] using hl2)
    (fun j hj => by simp only [dv]; exact offs_cv hl2 hv2 j hj) (fun it h => (hkey1 it (by simpa using h)).1.trans_eq hw3'.symm)
    (by simp only [Slice.length, dv]; omega) pairs (by
      rw [dv, hpl, alloc.vec.Vec.len_val]))
  rintro pairs1 hP2
  simp only [dv] at hP2
  -- NF1
  apply WP.spec_bind (items1_spec nf1 hH.cnt1u)
  rintro items1 hJ
  have hkey2 : ∀ it ∈ items1.val, ky it 0 < width.val := by
    intro it h
    obtain ⟨a, ha, hf⟩ := hJ.sound it h
    rw [hf.1]; exact hH.i1 a ha 0 (by omega)
  have hjl : items1.val.length ≤ U32.max := le_trans hJ.len hH.cnt1
  apply WP.spec_bind (offsets_spec (alloc.vec.Vec.deref items1) 0#usize (by simp) width
    (by omega) (fun it h => hkey2 it (by simpa using h)) (by simpa [Slice.length] using hjl))
  rintro off1 ⟨hl3, hv3⟩
  simp only [dv] at hv3
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32
    (alloc.vec.Vec.len items1) rfl)
  rintro sups ⟨-, hsu⟩
  apply WP.spec_bind (fill_spec _ (fun v => v.val) c2 out1_ok (alloc.vec.Vec.deref items1)
    0#usize (by simp) (alloc.vec.Vec.deref off1) width.val (by simpa [Slice.length] using hl3)
    (fun j hj => by simp only [dv]; exact offs_cv hl3 hv3 j hj) (fun it h => hkey2 it (by simpa using h))
    (by simpa [Slice.length] using hjl) sups (by
      rw [dv, show sups.val.length = sups.length from rfl, hsu, alloc.vec.Vec.len_val]))
  rintro sups1 hP3
  simp only [dv] at hP3
  -- NF5
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneBool false width rfl)
  rintro bot ⟨hbv, hbl⟩
  apply WP.spec_bind (build_loop_spec nf5 width.val hH.i5 bot 0#usize (by
    rw [show bot.val.length = bot.length from rfl, hbl]) (by simp) (fun k hk => by
      rw [hbv, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp))
  rintro bot1 ⟨hb1l, hb1⟩
  rw [WP.spec_ok]
  have hoff := offs_cv hl2 hv2
  rw [hw3'] at hoff
  have hoff1 := offs_cv hl3 hv3
  have hP2l : pairs1.val.length = sorted1.val.length := hP2.len
  have hP3l : sups1.val.length = items1.val.length := hP3.len
  have hl2' : off.val.length = 3 * width.val + 1 := by
    have := hl2; simp only [alloc.vec.Vec.length] at this; omega
  have hl3' : off1.val.length = width.val + 1 := by
    have := hl3; simp only [alloc.vec.Vec.length] at this; omega
  have seg_items : ∀ k, k < 3 * width.val → ∀ x, x ∈ seg off pairs1 k ↔
      ∃ it ∈ items.val, ky it 0 = k ∧ pj it = x := by
    intro k hk x
    rw [seg_iff hoff hP2l hk x, seg_mem hP2 (show k < w3.val by omega) x]
    exact ⟨fun ⟨it, h1, h2⟩ => ⟨it, (hperm it).mp h1, h2⟩,
      fun ⟨it, h1, h2⟩ => ⟨it, (hperm it).mpr h1, h2⟩⟩
  refine ⟨hl2', fun j hj => ?_, fun j hj => ?_, hl3', fun j hj => ?_, fun j hj => ?_, hb1l,
    fun d hd x => ?_, fun d hd => ?_, fun d hd x => ?_, fun d hd x => ?_, fun d hd e => ?_,
    hb1, ?_⟩
  all_goals (try dsimp only at hj)
  all_goals (try dsimp only)
  · rw [hoff j (by omega), hoff (j + 1) (by omega)]; exact cntLt_mono _ _ (by omega)
  · rw [hoff j (by omega), hP2l]; exact cntLt_le _ _ _
  · rw [hoff1 j (by omega), hoff1 (j + 1) (by omega)]; exact cntLt_mono _ _ (by omega)
  · rw [hoff1 j (by omega), hP3l]; exact cntLt_le _ _ _
  · rw [seg_items (3 * d) (by omega) x]; exact m2_items hI d x
  · unfold seg
    rw [hoff (3 * d) (by omega), hoff (3 * d + 1) (by omega)]
    apply pairwise_slice (by rw [hP2l]; exact cntLt_le _ _ _) p0
    intro p q hp hq h1 hpq h3
    obtain ⟨a, b, ha, hb, hab, hva, hvb, hka, hkb⟩ :=
      seg_order hP2 (show 3 * d < w3.val by omega) h1 hpq h3
    rw [List.getElem?_eq_getElem hp] at hva
    rw [List.getElem?_eq_getElem hq] at hvb
    simp only [Option.some.injEq] at hva hvb
    rw [hva, hvb, p0_pj, p0_pj]
    have hma : sorted1.val[a] ∈ items.val := (hperm _).mp (List.getElem_mem _)
    have hmb : sorted1.val[b] ∈ items.val := (hperm _).mp (List.getElem_mem _)
    rw [← ky1_eq_c2 hI hma hka, ← ky1_eq_c2 hI hmb hkb]
    exact placed_sorted hP1 (fun it h => (hkey it h).2) hab hb
  · rw [seg_items (3 * d + 1) (by omega) x]; exact m3_items hI d x
  · rw [seg_items (3 * d + 2) (by omega) x]; exact m4_items hI d x
  · rw [seg_iff hoff1 hP3l hd e, seg_mem hP3 hd e]; exact m1_items hJ d e
  · simp only [gt_iff_lt, decide_eq_true_eq]
    constructor
    · intro h hn
      have : (Slice.len nf4).val = 0 := by rw [Slice.len_val]; simp [Slice.length, hn]
      exact absurd h (by intro h'; have : (0#usize).val < (Slice.len nf4).val := h'; omega)
    · intro hn
      show (0#usize).val < (Slice.len nf4).val
      rw [Slice.len_val]
      have := List.length_pos_of_ne_nil hn
      simpa [Slice.length] using this

end IdxCore
