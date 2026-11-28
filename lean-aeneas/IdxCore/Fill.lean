import IdxCore.Offsets

/-!
# Stable placement (`idxcore::ix_fill`)

`fill_spec`: with `off` the offsets of `ix_offsets`, `ix_fill` writes into
`out` (through the `IxOut` contract `OutOK`) a permutation `σ` of the items
such that the segment `cntLt k ≤ p < cntLt (k + 1)` holds exactly the items
with key `k`, in input order (`σ` increasing on every segment).
-/

namespace IdxCore

open Aeneas Aeneas.Std Result ControlFlow
open idxcore idxcore.idxcore

variable {O β : Type}

/-- Contract of an `IxOut` instance: `ix_put` at `p` sets entry `p` of the
abstract view to `proj it`. -/
def OutOK (IO : idxcore.IxOut O) (V : O → List β) (proj : It → β) : Prop :=
  ∀ o p it, p.val < (V o).length → WP.spec (IO.ix_put o p it) fun o' =>
    V o' = (V o).set p.val (proj it)

/-- Key of entry `j` (0 outside). -/
def kyAt (L : List It) (c j : Nat) : Nat :=
  match L[j]? with
  | some it => ky it c
  | none => 0

theorem kyAt_get (L : List It) (c j : Nat) (h : j < L.length) : kyAt L c j = ky L[j] c := by
  unfold kyAt; rw [List.getElem?_eq_getElem h]

/-- Value of a `u32` vector at `k` (0 outside). -/
def cv (v : alloc.vec.Vec U32) (k : Nat) : Nat := (v.val.getD k 0#u32).val

theorem cv_get (v : alloc.vec.Vec U32) (k : Nat) (h : k < v.val.length) :
    cv v k = (v.val[k]).val := by
  unfold cv; rw [List.getD_eq_getElem]

theorem cv_set (v : alloc.vec.Vec U32) (i : Usize) (x : U32) (k : Nat) (hi : i.val < v.val.length) :
    cv (v.set i x) k = if k = i.val then x.val else cv v k := by
  unfold cv
  rw [alloc.vec.Vec.set_val_eq]
  by_cases h : k = i.val
  · subst h; simp [List.getD_eq_getElem, hi]
  · simp only [h, if_false]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem cntLt_mono (L : List It) (c : Nat) {k k' : Nat} (h : k ≤ k') : cntLt L c k ≤ cntLt L c k' := by
  induction k' with
  | zero => have : k = 0 := by omega
            subst this; exact le_refl _
  | succ k' ih =>
      rcases Nat.lt_or_ge k (k' + 1) with hlt | hge
      · have := ih (by omega); rw [cntLt_succ]; omega
      · have : k = k' + 1 := by omega
        subst this; exact le_refl _

theorem cntEq_take_le (L : List It) (c k i : Nat) : cntEq (L.take i) c k ≤ cntEq L c k :=
  ((List.take_sublist i L).filter _).length_le

theorem cntEq_take_lt (L : List It) (c i : Nat) (h : i < L.length) :
    cntEq (L.take i) c (ky L[i] c) < cntEq L c (ky L[i] c) := by
  have h1 := cntEq_take_le L c (ky L[i] c) (i + 1)
  rw [FlatCore.take_succ_of_lt L i h, cntEq_snoc] at h1
  simp at h1; omega

/-- The copy loop of `ix_fill`. -/
theorem fill_loop0_spec (off : Slice U32) (W : Usize) (hW : off.length = W.val + 1)
    (cur : alloc.vec.Vec U32) (k : Usize) (hl : cur.length = W.val) (hk : k.val ≤ W.val)
    (hv : ∀ j, j < k.val → cv cur j = (off.val.getD j 0#u32).val) :
    WP.spec (ix_fill_loop0 off W cur k) fun r =>
      r.length = W.val ∧ ∀ j, j < W.val → cv r j = (off.val.getD j 0#u32).val := by
  unfold ix_fill_loop0
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => W.val - p.2.val)
    (fun p : alloc.vec.Vec U32 × Usize => p.1.length = W.val ∧ p.2.val ≤ W.val ∧
      ∀ j, j < p.2.val → cv p.1 j = (off.val.getD j 0#u32).val)
  · rintro ⟨c, k⟩ ⟨hl, hk, hv⟩
    simp only at hl hk hv ⊢
    unfold ix_fill_loop0.body
    by_cases hlt : k < W
    · have hlt' : k.val < W.val := hlt
      rw [if_pos hlt]
      have hko : k.val < off.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec off k hko)
      rintro x hx
      have hkl : k.val < c.length := by omega
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec c k hkl)
      rintro ⟨y, back⟩ ⟨-, rfl⟩
      apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by
        have := W.hBounds; simp; scalar_tac))
      rintro k1 hk1
      replace hk1 : k1.val = k.val + 1 := by simpa using hk1
      rw [WP.spec_ok]; dsimp only
      refine ⟨⟨by simp [alloc.vec.Vec.length] at hl ⊢; exact hl, by omega, fun j hj => ?_⟩, by omega⟩
      rw [cv_set c k x j hkl]
      by_cases hjk : j = k.val
      · rw [if_pos hjk, hx, hjk, List.getD_eq_getElem]
      · rw [if_neg hjk]; exact hv j (by omega)
    · have hge : k.val = W.val := by
        have : ¬ k.val < W.val := hlt
        omega
      rw [if_neg hlt, WP.spec_ok]
      exact ⟨hl, fun j hj => hv j (by omega)⟩
  · exact ⟨hl, hk, hv⟩

/-- The invariant of the placement loop. -/
structure FInv (V : O → List β) (proj : It → β) (L : List It) (c W : Nat)
    (o : O) (cur : alloc.vec.Vec U32) (i : Nat) : Prop where
  lenV : (V o).length = L.length
  lenC : cur.length = W
  le : i ≤ L.length
  cur_eq : ∀ k, k < W → cv cur k = cntLt L c k + cntEq (L.take i) c k
  sig : ∃ σ : Nat → Nat,
    (∀ k, k < W → ∀ p, cntLt L c k ≤ p → p < cv cur k →
      σ p < i ∧ kyAt L c (σ p) = k ∧ (V o)[p]? = (L[σ p]?).map proj) ∧
    (∀ j, j < i → ∃ p, cntLt L c (kyAt L c j) ≤ p ∧ p < cv cur (kyAt L c j) ∧ σ p = j) ∧
    (∀ k, k < W → ∀ p q, cntLt L c k ≤ p → p < q → q < cv cur k → σ p < σ q)

/-- What `ix_fill` returns. -/
structure Placed (V : O → List β) (proj : It → β) (L : List It) (c W : Nat) (o : O) : Prop where
  len : (V o).length = L.length
  sig : ∃ σ : Nat → Nat,
    (∀ k, k < W → ∀ p, cntLt L c k ≤ p → p < cntLt L c (k + 1) →
      σ p < L.length ∧ kyAt L c (σ p) = k ∧ (V o)[p]? = (L[σ p]?).map proj) ∧
    (∀ j, j < L.length → ∃ p, cntLt L c (kyAt L c j) ≤ p ∧ p < cntLt L c (kyAt L c j + 1) ∧ σ p = j) ∧
    (∀ k, k < W → ∀ p q, cntLt L c k ≤ p → p < q → q < cntLt L c (k + 1) → σ p < σ q)

theorem cur_le_next {L : List It} {c W : Nat} {cur : alloc.vec.Vec U32} {i : Nat}
    (hc : ∀ k, k < W → cv cur k = cntLt L c k + cntEq (L.take i) c k) {k : Nat} (hk : k < W) :
    cv cur k ≤ cntLt L c (k + 1) := by
  rw [hc k hk, cntLt_succ]; have := cntEq_take_le L c k i; omega

/-- Non-interference: the slot of key `k0` is outside the filled part of
every other key's segment. -/
theorem slot_apart {L : List It} {c W : Nat} {cur : alloc.vec.Vec U32} {i : Nat}
    (hc : ∀ k, k < W → cv cur k = cntLt L c k + cntEq (L.take i) c k) {k0 k : Nat}
    (hk0 : k0 < W) (hk : k < W) (hne : k ≠ k0) (hlt : cv cur k0 < cntLt L c (k0 + 1))
    {p : Nat} (hp1 : cntLt L c k ≤ p) (hp2 : p < cv cur k) : p ≠ cv cur k0 := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 := cur_le_next hc hk
    have h2 := cntLt_mono L c (show k + 1 ≤ k0 by omega)
    have h3 : cntLt L c k0 ≤ cv cur k0 := by rw [hc k0 hk0]; omega
    omega
  · have h2 := cntLt_mono L c (show k0 + 1 ≤ k by omega)
    omega

theorem fill_loop1_spec (IO : idxcore.IxOut O) (V : O → List β) (proj : It → β)
    (hO : OutOK IO V proj) (items : Slice (Array U32 4#usize)) (col : Usize) (hc : col.val < 4)
    (W : Nat) (hk : ∀ it ∈ items.val, ky it col.val < W) (hm : items.length ≤ U32.max)
    (o : O) (cur : alloc.vec.Vec U32) (i : Usize)
    (hI : FInv V proj items.val col.val W o cur i.val) :
    WP.spec (ix_fill_loop1 IO items col o cur i) fun r => Placed V proj items.val col.val W r := by
  unfold ix_fill_loop1
  apply loop.spec_decr_nat (fun p : O × alloc.vec.Vec U32 × Usize => items.length - p.2.2.val)
    (fun p : O × alloc.vec.Vec U32 × Usize => FInv V proj items.val col.val W p.1 p.2.1 p.2.2.val)
  · rintro ⟨o, cur, i⟩ hI
    simp only at hI ⊢
    unfold ix_fill_loop1.body
    by_cases hlt : i < Slice.len items
    · have hlt' : i.val < items.val.length := by
        have : i.val < (Slice.len items).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec items i hlt')
      rintro it hit
      have hal : col.val < it.length := by
        have := it.property; simp [Array.length] at *; omega
      apply WP.spec_bind (Array.index_usize_spec it col hal)
      rintro x hx
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize x (u32_le_usize x))
      rintro key hkey'
      have hkey : key.val = kyAt items.val col.val i.val := by
        rw [kyAt_get _ _ _ hlt', ← hit, ky_index it col hc, hkey', hx]
      have hkW : key.val < W := by
        rw [hkey, kyAt_get _ _ _ hlt']; apply hk; exact List.getElem_mem _
      have hkl : key.val < cur.length := by rw [hI.lenC]; exact hkW
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec cur key hkl)
      rintro p hp
      have hpv : p.val = cv cur key.val := by rw [hp, cv_get]
      -- the slot is inside the key's segment
      have hslot : p.val < cntLt items.val col.val (key.val + 1) := by
        rw [hpv, hI.cur_eq key.val hkW, cntLt_succ]
        have := cntEq_take_lt items.val col.val i.val hlt'
        rw [← kyAt_get _ _ _ hlt', ← hkey] at this
        omega
      have hpm : p.val < items.val.length := by
        have := cntLt_le items.val col.val (key.val + 1); omega
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize p (u32_le_usize p))
      rintro p' hp'
      apply WP.spec_bind (hO o p' it (by rw [hI.lenV, hp']; exact hpm))
      rintro o1 ho1
      apply WP.spec_bind (U32.add_spec (x := p) (y := 1#u32) (by
        simp [Slice.length] at hm; simp; omega))
      rintro p1 hp1
      replace hp1 : p1.val = p.val + 1 := by simpa using hp1
      rw [alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec cur key hkl)
      rintro ⟨y, back⟩ ⟨-, rfl⟩
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by
        have := Slice.length_ineq items; simp [Slice.length] at hlt' ⊢; scalar_tac))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]; dsimp only
      have hkl' : key.val < cur.val.length := hkl
      have hcv : ∀ k, cv (cur.set key p1) k = if k = key.val then p.val + 1 else cv cur k := by
        intro k; rw [cv_set cur key p1 k hkl', hp1]
      have htake : items.val.take i'.val = items.val.take i.val ++ [items.val[i.val]] := by
        rw [hi']; exact FlatCore.take_succ_of_lt _ _ hlt'
      have hV : ∀ q, (V o1)[q]? = if q = p.val then some (proj it) else (V o)[q]? := by
        intro q; rw [ho1, hp', List.getElem?_set]
        by_cases hq : p.val = q
        · subst hq; simp [hpm, hI.lenV]
        · simp [hq, Ne.symm hq]
      obtain ⟨σ, hs1, hs2, hs3⟩ := hI.sig
      have hlen : items.length = items.val.length := rfl
      have hkyit : ky items.val[i.val] col.val = key.val := by
        rw [← kyAt_get _ _ _ hlt']; exact hkey.symm
      refine ⟨⟨by rw [ho1]; simp [hI.lenV], by simp [alloc.vec.Vec.length] at hI ⊢; exact hI.lenC,
        by rw [hi']; exact hlt', fun k hk => ?_, ?_⟩, by rw [hlen, hi']; omega⟩
      · rw [hcv k, htake, cntEq_snoc, hkyit, hI.cur_eq k hk]
        by_cases hkk : k = key.val
        · rw [if_pos hkk, if_pos hkk.symm, hpv, hI.cur_eq key.val hkW, ← hkk]
          omega
        · rw [if_neg hkk, if_neg (Ne.symm hkk)]
          omega
      · have hlt0 : cv cur key.val < cntLt items.val col.val (key.val + 1) := hpv ▸ hslot
        have hapart : ∀ k, k < W → k ≠ key.val → ∀ q, cntLt items.val col.val k ≤ q →
            q < cv cur k → q ≠ p.val := by
          intro k hk hne q hq1 hq2
          rw [hpv]
          exact slot_apart hI.cur_eq hkW hk hne hlt0 hq1 hq2
        have hP0 : cntLt items.val col.val key.val ≤ p.val := by
          rw [hpv, hI.cur_eq key.val hkW]; omega
        have hkyi : kyAt items.val col.val i.val = key.val := hkey.symm
        have hLi : items.val[i.val]? = some it := by rw [List.getElem?_eq_getElem hlt', hit]
        refine ⟨fun q => if q = p.val then i.val else σ q, ?_, ?_, ?_⟩
        · intro k hk q hq1 hq2
          rw [hcv k] at hq2
          by_cases hkk : k = key.val
          · rw [if_pos hkk] at hq2
            by_cases hqP : q = p.val
            · simp only [hqP, if_true, hV]
              refine ⟨by omega, by rw [hkyi, hkk], ?_⟩
              rw [hLi]; rfl
            · have hq2' : q < cv cur k := by rw [hkk, ← hpv]; omega
              obtain ⟨a1, a2, a3⟩ := hs1 k hk q hq1 hq2'
              simp only [hqP, if_false, hV]
              exact ⟨by omega, a2, a3⟩
          · rw [if_neg hkk] at hq2
            have hqP := hapart k hk hkk q hq1 hq2
            obtain ⟨a1, a2, a3⟩ := hs1 k hk q hq1 hq2
            simp only [hqP, if_false, hV]
            exact ⟨by omega, a2, a3⟩
        · intro j hj
          by_cases hji : j = i.val
          · subst hji
            refine ⟨p.val, by rw [hkyi]; exact hP0, by rw [hkyi, hcv, if_pos rfl]; omega, by simp⟩
          · obtain ⟨q, hq1, hq2, hq3⟩ := hs2 j (by omega)
            have hjl : j < items.val.length := by have := hI.le; omega
            have hkj : kyAt items.val col.val j < W := by
              rw [kyAt_get _ _ _ hjl]; apply hk; exact List.getElem_mem _
            have hqP : q ≠ p.val := by
              by_cases hkk : kyAt items.val col.val j = key.val
              · rw [hkk, ← hpv] at hq2; omega
              · exact hapart _ hkj hkk q hq1 hq2
            refine ⟨q, hq1, ?_, by simp [hqP, hq3]⟩
            rw [hcv]
            by_cases hkk : kyAt items.val col.val j = key.val
            · rw [if_pos hkk]; rw [hkk, ← hpv] at hq2; omega
            · rw [if_neg hkk]; exact hq2
        · intro k hk q1 q2 h1 h2 h3
          rw [hcv k] at h3
          by_cases hkk : k = key.val
          · rw [if_pos hkk] at h3
            have hq1P : q1 ≠ p.val := by omega
            by_cases hq2P : q2 = p.val
            · simp only [hq2P, if_true, hq1P, if_false]
              exact (hs1 k hk q1 h1 (by rw [hkk, ← hpv]; omega)).1
            · simp only [hq1P, hq2P, if_false]
              exact hs3 k hk q1 q2 h1 h2 (by rw [hkk, ← hpv]; omega)
          · rw [if_neg hkk] at h3
            have hq1P := hapart k hk hkk q1 h1 (by omega)
            have hq2P := hapart k hk hkk q2 (by omega) h3
            simp only [hq1P, hq2P, if_false]
            exact hs3 k hk q1 q2 h1 h2 h3
    · have hge : i.val = items.val.length := by
        have h1 : ¬ i.val < items.length := by rw [← Slice.len_val]; exact hlt
        have h2 : items.length = items.val.length := rfl
        have := hI.le; omega
      rw [if_neg hlt, WP.spec_ok]
      obtain ⟨σ, hs1, hs2, hs3⟩ := hI.sig
      have hfull : ∀ k, k < W → cv cur k = cntLt items.val col.val (k + 1) := by
        intro k hk; rw [hI.cur_eq k hk, hge, List.take_length, cntLt_succ]
      refine ⟨hI.lenV, σ, fun k hk p h1 h2 => ?_, fun j hj => ?_, fun k hk p q h1 h2 h3 => ?_⟩
      · have := hs1 k hk p h1 (by rw [hfull k hk]; exact h2)
        rw [hge] at this; exact this
      · obtain ⟨p, h1, h2, h3⟩ := hs2 j (by rw [hge]; exact hj)
        have hkj : kyAt items.val col.val j < W := by
          rw [kyAt_get _ _ _ hj]; apply hk; exact List.getElem_mem _
        exact ⟨p, h1, by rw [← hfull _ hkj]; exact h2, h3⟩
      · exact hs3 k hk p q h1 h2 (by rw [hfull k hk]; exact h3)
  · exact hI

/-- **`ix_fill`.** -/
theorem fill_spec (IO : idxcore.IxOut O) (V : O → List β) (proj : It → β)
    (hO : OutOK IO V proj) (items : Slice (Array U32 4#usize)) (col : Usize) (hc : col.val < 4)
    (off : Slice U32) (W : Nat) (hW : off.length = W + 1)
    (hoff : ∀ j, j ≤ W → (off.val.getD j 0#u32).val = cntLt items.val col.val j)
    (hk : ∀ it ∈ items.val, ky it col.val < W) (hm : items.length ≤ U32.max)
    (o : O) (ho : (V o).length = items.val.length) :
    WP.spec (ix_fill IO items col off o) fun r => Placed V proj items.val col.val W r := by
  unfold ix_fill
  have hlo : (Slice.len off).val = W + 1 := by rw [Slice.len_val]; exact hW
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len off) (y := 1#usize) (by
    show (1#usize).val ≤ (Slice.len off).val; rw [hlo]; simp))
  rintro w hw
  replace hw : w.val = W := by
    have : w.val = (Slice.len off).val - (1#usize).val := hw.1
    rw [hlo] at this; simpa using this
  apply WP.spec_bind (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 w rfl)
  rintro c ⟨-, hcl⟩
  apply WP.spec_bind (fill_loop0_spec off w (by omega) c 0#usize hcl (by simp)
    (fun j hj => by simp at hj))
  rintro c1 ⟨hl1, hv1⟩
  apply fill_loop1_spec IO V proj hO items col hc W hk hm o c1 0#usize
  refine ⟨ho, by rw [hl1, hw], by simp, fun k hk' => ?_, id, ?_, ?_, ?_⟩
  · rw [hv1 k (by omega), hoff k (by omega)]; simp [cntEq]
  · intro k hk' p h1 h2
    rw [hv1 k (by omega), hoff k (by omega)] at h2; omega
  · intro j hj; simp at hj
  · intro k hk' p q h1 h2 h3
    rw [hv1 k (by omega), hoff k (by omega)] at h3; omega

/-! ## The three `IxOut` instances -/

/-- Column 2 of an item. -/
def c2 (it : It) : U32 := it.val.getD 2 0#u32
/-- Column 3 of an item. -/
def c3 (it : It) : U32 := it.val.getD 3 0#u32

theorem it_get (it : It) (j : Usize) (hj : j.val < 4) :
    WP.spec (Array.index_usize it j) fun x => x = it.val.getD j.val 0#u32 := by
  have hl : j.val < it.length := by have := it.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec it j hl)
  intro x hx; rw [hx, List.getD_eq_getElem]

theorem out1_ok : OutOK alloc.vec.VecU32.Insts.IdxcoreIdxcoreIxOut (fun v => v.val) c2 := by
  intro o p it hp
  show WP.spec (alloc.vec.VecU32.Insts.IdxcoreIdxcoreIxOut.ix_put o p it) _
  unfold alloc.vec.VecU32.Insts.IdxcoreIdxcoreIxOut.ix_put
  apply WP.spec_bind (it_get it 2#usize (by simp))
  rintro x hx
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec o p hp)
  rintro ⟨y, back⟩ ⟨-, rfl⟩
  show WP.spec (ok (o.set p x)) _
  rw [WP.spec_ok]; dsimp only; rw [alloc.vec.Vec.set_val_eq, hx]; rfl

theorem out2_ok : OutOK alloc.vec.VecArrayU322.Insts.IdxcoreIdxcoreIxOut (fun v => v.val)
    (fun it => Array.make 2#usize [c2 it, c3 it]) := by
  intro o p it hp
  show WP.spec (alloc.vec.VecArrayU322.Insts.IdxcoreIdxcoreIxOut.ix_put o p it) _
  unfold alloc.vec.VecArrayU322.Insts.IdxcoreIdxcoreIxOut.ix_put
  apply WP.spec_bind (it_get it 2#usize (by simp))
  rintro x hx
  apply WP.spec_bind (it_get it 3#usize (by simp))
  rintro x1 hx1
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec o p hp)
  rintro ⟨y, back⟩ ⟨-, rfl⟩
  show WP.spec (ok (o.set p (Array.make 2#usize [x, x1]))) _
  rw [WP.spec_ok]; dsimp only; rw [alloc.vec.Vec.set_val_eq, hx, hx1]; rfl

theorem out4_ok : OutOK alloc.vec.VecArrayU324.Insts.IdxcoreIdxcoreIxOut (fun v => v.val) id := by
  intro o p it hp
  show WP.spec (alloc.vec.VecArrayU324.Insts.IdxcoreIdxcoreIxOut.ix_put o p it) _
  unfold alloc.vec.VecArrayU324.Insts.IdxcoreIdxcoreIxOut.ix_put
  rw [alloc.vec.Vec.index_mut_slice_index]
  apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec o p hp)
  rintro ⟨y, back⟩ ⟨-, rfl⟩
  show WP.spec (ok (o.set p it)) _
  rw [WP.spec_ok]; dsimp only; rw [alloc.vec.Vec.set_val_eq]; rfl

end IdxCore
