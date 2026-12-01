import IdxCore.Build
import ELCore.Spec

/-!
# The accessors of the index, in the shape of `ELCore.RulesOK`

On an index with `IxOK` (from `build_spec`) and ids below `W`
(`BuildHyp`), for every `d : u32`: `ix_nf1_sups` lists exactly the NF1
conclusions of `d`, `ix_nf2_cands` exactly its NF2 candidates (either operand
position) sorted by partner, `ix_nf3_edges` its NF3 edges, `ix_nf4_axioms`
the NF4 axioms with filler `d`, `ix_nf5` whether `d ⊑ ⊥` is an axiom; these
are the fields `nf1`, `nf2`, `nf3`, `nf4`, `nf5` of `ELCore.RulesOK` for the
ontology whose clauses are read off the slices.
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

variable {nf1 : Slice (Array U32 2#usize)} {nf2 nf3 nf4 : Slice (Array U32 3#usize)}
  {nf5 : Slice U32} {W : Nat} {ix : IxCore}

theorem vec_range_spec {β : Type} (v : alloc.vec.Vec β) (a b : Usize) (h0 : a.val ≤ b.val)
    (h1 : b.val ≤ v.val.length) :
    WP.spec (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice β) v
      { start := a, «end» := b }) fun s => s.val = v.val.slice a.val b.val := by
  apply WP.spec_mono (alloc.vec.Vec.index_Range_spec v _ h0 h1)
  intro s hs; exact hs.1

theorem sv_deref (v : alloc.vec.Vec U32) (j : Nat) : sv (alloc.vec.Vec.deref v) j = cv v j := by
  unfold sv cv; rw [dv]

/-- The segment `j` of the pair table, through `ix_seg2`. -/
theorem seg2_ok (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (j : Usize) (hj : j.val < 3 * W) :
    WP.spec (ix_seg2 (alloc.vec.Vec.deref ix.off) (alloc.vec.Vec.deref ix.pairs) j) fun s =>
      s.val = seg ix.off ix.pairs j.val := by
  have := hH.kwu
  apply WP.spec_mono (seg2_spec _ _ j (by omega)
    (fun i hi => by rw [sv_deref, sv_deref]; rw [dv] at hi; exact hok.offMono i hi)
    (fun i hi => by rw [sv_deref, dv]; rw [dv] at hi; exact hok.offLast i hi))
  rintro s ⟨h1, -⟩
  rw [h1 (by rw [dv, hok.offLen]; omega), dv, sv_deref, sv_deref]; rfl

theorem tr_lt {nf : Slice (Array U32 3#usize)} (hb : ∀ a ∈ nf.val, ∀ j, j < 3 → g3 a j < W)
    {x y z : Nat} (h : Tr nf x y z) : x < W ∧ y < W ∧ z < W := by
  obtain ⟨a, ha, rfl, rfl, rfl⟩ := h
  exact ⟨hb a ha 0 (by omega), hb a ha 1 (by omega), hb a ha 2 (by omega)⟩

/-- A pair with the given entries. -/
def mk2 (u v : U32) : Array U32 2#usize := Array.make 2#usize [u, v]

/-- Lists2 of a segment from its membership. -/
theorem lists2_of_seg {s : List (Array U32 2#usize)} {P : Nat → Nat → Prop}
    (hs : ∀ x, x ∈ s ↔ P (p0 x) (p1 x))
    (hP : ∀ a b, P a b → ∃ u v : U32, u.val = a ∧ v.val = b) :
    ELCore.Lists2 s P := by
  intro a b
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩; exact (hs x).mp hx
  · intro h
    obtain ⟨u, v, rfl, rfl⟩ := hP a b h
    exact ⟨mk2 u v, (hs _).mpr h, rfl, rfl⟩

theorem tr_vals {nf : Slice (Array U32 3#usize)} {x y z : Nat} (h : Tr nf x y z) :
    ∃ u v w : U32, u.val = x ∧ v.val = y ∧ w.val = z := by
  obtain ⟨a, -, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl⟩

theorem cast_u32 (d : U32) : WP.spec (lift (UScalar.cast .Usize d)) fun k => k.val = d.val :=
  UScalar.cast_inBounds_spec .Usize d (u32_le_usize d)

/-- **NF2 candidates** (`RulesOK.nf2`). -/
theorem nf2_cands_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (d : U32) :
    WP.spec (ix_nf2_cands ix d) fun s =>
      ELCore.Lists2 s.val (fun x e => Tr nf2 d.val x e ∨ Tr nf2 x d.val e) ∧
      (s.val.map ELCore.fst2).Pairwise (· ≤ ·) := by
  have := hH.kwu
  unfold ix_nf2_cands
  apply WP.spec_bind (cast_u32 d)
  rintro k hk
  by_cases hlt : k < alloc.vec.Vec.len ix.bottom
  · have hkW : k.val < W := by
      have : k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length, hok.botLen] using this
    rw [if_pos hlt]
    apply WP.spec_bind (UScalar.mul_spec (x := 3#usize) (y := k) (by
      have h3 : (3#usize : Usize).val = 3 := rfl
      rw [h3]; scalar_tac))
    rintro j hj
    have hj' : j.val = 3 * k.val := by rw [hj]; rfl
    apply WP.spec_mono (seg2_ok hok hH j (by omega))
    intro s hs
    rw [hs, hj', ← hk]
    refine ⟨lists2_of_seg (fun x => hok.m2 k.val (by rw [hk] at hkW ⊢; omega) x |>.trans
      (by rw [hk])) (fun a b h => by
        rcases h with h | h
        · obtain ⟨-, u, v, -, hu, hv⟩ := tr_vals h; exact ⟨u, v, hu, hv⟩
        · obtain ⟨u, -, v, hu, -, hv⟩ := tr_vals h; exact ⟨u, v, hu, hv⟩), ?_⟩
    exact hok.s2 k.val (by omega)
  · have hge : W ≤ d.val := by
      have : ¬ k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length, hok.botLen] at this; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec ix.pairs 0#usize 0#usize (by simp) (by simp))
    intro s hs
    rw [hs]
    refine ⟨fun a b => ⟨fun ⟨x, hx, _⟩ => by simp [List.slice] at hx, fun h => ?_⟩, by
      simp [List.slice]⟩
    rcases h with h | h
    · have := (tr_lt hH.i2 h).1; omega
    · have := (tr_lt hH.i2 h).2.1; omega

/-- **NF3 edges** (`RulesOK.nf3`). -/
theorem nf3_edges_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (d : U32) :
    WP.spec (ix_nf3_edges ix d) fun s => ELCore.Lists2 s.val (fun x e => Tr nf3 d.val x e) := by
  have := hH.kwu
  unfold ix_nf3_edges
  apply WP.spec_bind (cast_u32 d)
  rintro k hk
  by_cases hlt : k < alloc.vec.Vec.len ix.bottom
  · have hkW : k.val < W := by
      have : k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length, hok.botLen] using this
    rw [if_pos hlt]
    apply WP.spec_bind (UScalar.mul_spec (x := 3#usize) (y := k) (by
      have h3 : (3#usize : Usize).val = 3 := rfl
      rw [h3]; scalar_tac))
    rintro j hj
    have hj' : j.val = 3 * k.val := by rw [hj]; rfl
    apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
    rintro j1 hj1
    have hj1' : j1.val = 3 * k.val + 1 := by rw [hj1, hj']; rfl
    apply WP.spec_mono (seg2_ok hok hH j1 (by omega))
    intro s hs
    rw [hs, hj1', ← hk]
    exact lists2_of_seg (fun x => (hok.m3 k.val (by rw [hk] at hkW ⊢; omega) x).trans
      (by rw [hk])) (fun a b h => by obtain ⟨-, u, v, -, hu, hv⟩ := tr_vals h; exact ⟨u, v, hu, hv⟩)
  · have hge : W ≤ d.val := by
      have : ¬ k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length, hok.botLen] at this; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec ix.pairs 0#usize 0#usize (by simp) (by simp))
    intro s hs
    rw [hs]
    refine fun a b => ⟨fun ⟨x, hx, _⟩ => by simp [List.slice] at hx, fun h => ?_⟩
    have := (tr_lt hH.i3 h).1; omega

/-- **NF4 axioms** (`RulesOK.nf4`). -/
theorem nf4_axioms_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (d : U32) :
    WP.spec (ix_nf4_axioms ix d) fun s => ELCore.Lists2 s.val (fun x e => Tr nf4 x d.val e) := by
  have := hH.kwu
  unfold ix_nf4_axioms
  apply WP.spec_bind (cast_u32 d)
  rintro k hk
  by_cases hlt : k < alloc.vec.Vec.len ix.bottom
  · have hkW : k.val < W := by
      have : k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length, hok.botLen] using this
    rw [if_pos hlt]
    apply WP.spec_bind (UScalar.mul_spec (x := 3#usize) (y := k) (by
      have h3 : (3#usize : Usize).val = 3 := rfl
      rw [h3]; scalar_tac))
    rintro j hj
    have hj' : j.val = 3 * k.val := by rw [hj]; rfl
    apply WP.spec_bind (Usize.add_spec (x := j) (y := 2#usize) (by simp; omega))
    rintro j1 hj1
    have hj1' : j1.val = 3 * k.val + 2 := by rw [hj1, hj']; rfl
    apply WP.spec_mono (seg2_ok hok hH j1 (by omega))
    intro s hs
    rw [hs, hj1', ← hk]
    exact lists2_of_seg (fun x => (hok.m4 k.val (by rw [hk] at hkW ⊢; omega) x).trans
      (by rw [hk])) (fun a b h => by obtain ⟨u, -, v, hu, -, hv⟩ := tr_vals h; exact ⟨u, v, hu, hv⟩)
  · have hge : W ≤ d.val := by
      have : ¬ k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length, hok.botLen] at this; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec ix.pairs 0#usize 0#usize (by simp) (by simp))
    intro s hs
    rw [hs]
    refine fun a b => ⟨fun ⟨x, hx, _⟩ => by simp [List.slice] at hx, fun h => ?_⟩
    have := (tr_lt hH.i4 h).2.1; omega

/-- **NF5** (`RulesOK.nf5`). -/
theorem nf5_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (d : U32) :
    WP.spec (ix_nf5 ix d) fun b => (b = true ↔ ∃ x ∈ nf5.val, x.val = d.val) := by
  unfold ix_nf5
  apply WP.spec_bind (cast_u32 d)
  rintro k hk
  by_cases hlt : k < alloc.vec.Vec.len ix.bottom
  · have hkl : k.val < ix.bottom.val.length := by
      have : k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rwa [alloc.vec.Vec.len_val] at this
    rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
    apply WP.spec_mono (alloc.vec.Vec.index_usize_spec ix.bottom k hkl)
    intro b hb
    rw [← hk, ← hok.bot k.val (by rw [← hok.botLen]; exact hkl), hb, List.getD_eq_getElem]
  · rw [if_neg hlt, WP.spec_ok]
    have hge : W ≤ d.val := by
      have : ¬ k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length, hok.botLen] at this; omega
    constructor
    · intro h; cases h
    · rintro ⟨x, hx, hxd⟩; have := hH.i5 x hx; omega

/-- **`has_nf4`** (`RulesOK.has_nf4`). -/
theorem has_nf4_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) :
    ix.has_nf4 = false → ∀ x y z, ¬ Tr nf4 x y z := by
  intro h x y z ⟨a, ha, _⟩
  have : ix.has_nf4 = true := hok.h4.mpr (List.ne_nil_of_mem ha)
  rw [h] at this; cases this

/-- **NF1 conclusions** (`RulesOK.nf1`). -/
theorem nf1_sups_spec (hok : IxOK nf1 nf2 nf3 nf4 nf5 W ix) (hH : BuildHyp nf1 nf2 nf3 nf4 nf5 W)
    (d : U32) :
    WP.spec (ix_nf1_sups ix d) fun s => ELCore.Lists s.val (fun e => Pr nf1 d.val e) := by
  have := hH.kwu
  unfold ix_nf1_sups
  apply WP.spec_bind (cast_u32 d)
  rintro k hk
  by_cases hlt : k < alloc.vec.Vec.len ix.bottom
  · have hkW : k.val < W := by
      have : k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simpa [alloc.vec.Vec.length, hok.botLen] using this
    have hl0 : k.val < ix.off1.val.length := by rw [hok.off1Len]; omega
    rw [if_pos hlt, alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ix.off1 k hl0)
    rintro x hx
    apply WP.spec_bind (cast_u32 x)
    rintro a ha
    apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
    rintro k1 hk1
    replace hk1 : k1.val = k.val + 1 := by simpa using hk1
    have hl : k1.val < ix.off1.val.length := by rw [hok.off1Len]; omega
    rw [alloc.vec.Vec.index_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ix.off1 k1 hl)
    rintro y hy
    apply WP.spec_bind (cast_u32 y)
    rintro b hb
    have hav : a.val = cv ix.off1 k.val := by rw [ha, hx, cv_get]
    have hbv : b.val = cv ix.off1 (k.val + 1) := by
      rw [hb, hy, cv, List.getD_eq_getElem?_getD, ← hk1, List.getElem?_eq_getElem hl]; rfl
    apply WP.spec_mono (vec_range_spec ix.sups a b
      (by rw [hav, hbv]; exact hok.off1Mono _ (by omega))
      (by rw [hbv]; exact hok.off1Last _ (by omega)))
    intro s hs n
    have hseg : s.val = seg ix.off1 ix.sups k.val := by rw [hs, hav, hbv]; rfl
    rw [hseg, ← hk]
    constructor
    · rintro ⟨e, he, rfl⟩; exact (hok.m1 k.val hkW e).mp he
    · intro h
      obtain ⟨a', ha', h0, he⟩ := h
      refine ⟨a'.val.getD 1 0#u32, (hok.m1 k.val hkW _).mpr ⟨a', ha', h0, rfl⟩, he⟩
  · have hge : W ≤ d.val := by
      have : ¬ k.val < (alloc.vec.Vec.len ix.bottom).val := hlt
      rw [alloc.vec.Vec.len_val] at this; simp [alloc.vec.Vec.length, hok.botLen] at this; omega
    rw [if_neg hlt]
    apply WP.spec_mono (vec_range_spec ix.sups 0#usize 0#usize (by simp) (by simp))
    intro s hs n
    rw [hs]
    refine ⟨fun ⟨x, hx, _⟩ => by simp [List.slice] at hx, fun h => ?_⟩
    obtain ⟨a', ha', h0, -⟩ := h
    have := hH.i1 a' ha' 0 (by omega); omega

end IdxCore
