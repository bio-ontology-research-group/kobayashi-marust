import NfCore.Out

/-!
# `nf_pair`: the existential halves joined (`PairOK`)

`roles_spec`, `fills_spec`: when the two table passes answer `true`, the
tables hold, per Skolem function `f`, its one role half `(ra f, rr f)` and its
one filler `fb f` (`RInv`, `FInv`). `pemit_spec`: the emission loop appends,
for every function with a role half, `a ⊑ ∃r.b` (or `a ⊑ ⊥`). `pair_spec`:
`nf_pair` answering `true` establishes `PairOK` for the appended lists.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore

/-- Entry `f` of a table, as a number. -/
def tv (l : List U32) (f : Nat) : Nat := (l.getD f 0#u32).val

theorem tv_get (l : List U32) (f : Nat) (h : f < l.length) : (l[f]'h).val = tv l f := by
  rw [tv, List.getD_eq_getElem]

theorem gv_set (l : List U32) (f g : Nat) (x : U32) (hf : f < l.length) :
    tv (l.set f x) g = if g = f then x.val else tv l g := by
  unfold tv
  by_cases h : g = f
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set, hf]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h, Ne.symm h]

theorem gv_rep (w f : Nat) : tv (List.replicate w 0#u32) f = 0 := by
  unfold tv
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem a3g (a : Array U32 3#usize) (j : Usize) (hj : j.val < 3) :
    Array.index_usize a j ⦃ x => x.val = (a.val.getD j.val 0#u32).val ⦄ := by
  have hl : j.val < a.length := by have := a.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec a j hl)
  intro x hx; rw [hx, List.getD_eq_getElem]

theorem cast_us (x : U32) : lift (UScalar.cast .Usize x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.cast_inBounds_spec .Usize x (by scalar_tac)

theorem take_snoc {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; rfl

/-! ### The role halves -/

structure RInv (roles : List (Array U32 3#usize)) (w : Nat) (rs ra rr : List U32) (i : Nat) : Prop where
  le : i ≤ roles.length
  l1 : rs.length = w
  l2 : ra.length = w
  l3 : rr.length = w
  cov : ∀ q ∈ roles.take i, (h3 q).1 < w ∧ tv rs (h3 q).1 = 1 ∧
    tv ra (h3 q).1 = (h3 q).2.1 ∧ tv rr (h3 q).1 = (h3 q).2.2
  snd : ∀ f < w, tv rs f ≠ 0 → tv rs f = 1 ∧ (f, tv ra f, tv rr f) ∈ roles.map h3

theorem rinv_new {roles : List (Array U32 3#usize)} {w : Nat} {rs ra rr : List U32} {i : Nat}
    (hI : RInv roles w rs ra rr i) (hi : i < roles.length) (hf : (h3 roles[i]).1 < w)
    (h0 : tv rs (h3 roles[i]).1 = 0) (x1 x2 : U32)
    (hx1 : x1.val = (h3 roles[i]).2.1) (hx2 : x2.val = (h3 roles[i]).2.2) :
    RInv roles w (rs.set (h3 roles[i]).1 1#u32) (ra.set (h3 roles[i]).1 x1)
      (rr.set (h3 roles[i]).1 x2) (i + 1) := by
  have l1 := hI.l1; have l2 := hI.l2; have l3 := hI.l3
  refine ⟨by omega, by simp [l1], by simp [l2], by simp [l3], ?_, ?_⟩
  · intro q hq
    rw [take_snoc _ _ hi] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨c1, c2, c3, c4⟩ := hI.cov q hq
      have hne : (h3 q).1 ≠ (h3 roles[i]).1 := by intro e; rw [e] at c2; omega
      refine ⟨c1, ?_, ?_, ?_⟩
      · rw [gv_set _ _ _ _ (by omega), if_neg hne]; exact c2
      · rw [gv_set _ _ _ _ (by omega), if_neg hne]; exact c3
      · rw [gv_set _ _ _ _ (by omega), if_neg hne]; exact c4
    · have : q = roles[i] := by simpa using hq
      subst this
      refine ⟨hf, ?_, ?_, ?_⟩
      · rw [gv_set _ _ _ _ (by omega), if_pos rfl]; rfl
      · rw [gv_set _ _ _ _ (by omega), if_pos rfl]; exact hx1
      · rw [gv_set _ _ _ _ (by omega), if_pos rfl]; exact hx2
  · intro g hg hne
    rw [gv_set _ _ _ _ (by omega)] at hne ⊢
    rw [gv_set _ _ _ _ (by omega), gv_set _ _ _ _ (by omega)]
    by_cases e : g = (h3 roles[i]).1
    · simp only [if_pos e] at hne ⊢
      refine ⟨rfl, ?_⟩
      rw [hx1, hx2, e]
      exact List.mem_map.mpr ⟨roles[i], List.getElem_mem _, rfl⟩
    · simp only [if_neg e] at hne ⊢
      exact hI.snd g hg hne

theorem rinv_old {roles : List (Array U32 3#usize)} {w : Nat} {rs ra rr : List U32} {i : Nat}
    (hI : RInv roles w rs ra rr i) (hi : i < roles.length) (hf : (h3 roles[i]).1 < w)
    (h0 : tv rs (h3 roles[i]).1 ≠ 0)
    (e1 : tv ra (h3 roles[i]).1 = (h3 roles[i]).2.1) (e2 : tv rr (h3 roles[i]).1 = (h3 roles[i]).2.2) :
    RInv roles w rs ra rr (i + 1) := by
  refine ⟨by omega, hI.l1, hI.l2, hI.l3, ?_, hI.snd⟩
  intro q hq
  rw [take_snoc _ _ hi] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hI.cov q hq
  · have : q = roles[i] := by simpa using hq
    subst this
    exact ⟨hf, (hI.snd _ hf h0).1, e1, e2⟩

theorem h3_vals (q : Array U32 3#usize) :
    (h3 q).1 = (q.val.getD 0 0#u32).val ∧ (h3 q).2.1 = (q.val.getD 1 0#u32).val ∧
    (h3 q).2.2 = (q.val.getD 2 0#u32).val := ⟨rfl, rfl, rfl⟩

theorem roles_spec (roles : Slice (Array U32 3#usize)) (w : Nat)
    (rs ra rr : alloc.vec.Vec U32) (i : Usize)
    (hI : RInv roles.val w rs.val ra.val rr.val i.val) :
    nf_pair_roles_loop roles rs ra rr i ⦃ r =>
      r.1 = true → RInv roles.val w r.2.1.val r.2.2.1.val r.2.2.2.val roles.val.length ⦄ := by
  unfold nf_pair_roles_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize =>
      roles.val.length - p.2.2.2.val)
    (fun p => RInv roles.val w p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val)
  · rintro ⟨rs, ra, rr, i⟩ hI
    simp only at hI ⊢
    unfold nf_pair_roles_loop.body
    have l1 := hI.l1; have l2 := hI.l2; have l3 := hI.l3; have hle := hI.le
    by_cases hlt : i < Slice.len roles
    · rw [if_pos hlt]
      have hlt' : i.val < roles.val.length := by have := Slice.len_val roles; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec roles i hlt'); rintro q hq
      apply WP.spec_bind (a3g q 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (cast_us x0); rintro f hf
      have hfv : f.val = (h3 roles.val[i.val]).1 := by rw [hf, hx0, hq]; rfl
      by_cases hge : f >= alloc.vec.Vec.len rs
      · rw [if_pos hge, WP.spec_ok]; simp
      · rw [if_neg hge]
        have hfw : f.val < rs.val.length := by
          have := alloc.vec.Vec.len_val rs; scalar_tac
        have hfa : f.val < ra.val.length := by omega
        have hfr : f.val < rr.val.length := by omega
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec rs f hfw); rintro y hy
        by_cases h0 : y = 0#u32
        · rw [if_pos h0]
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec rs f hfw); rintro ⟨_, bk⟩ ⟨_, hbk⟩
          apply WP.spec_bind (a3g q 1#usize (by decide)); rintro x1 hx1
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec ra f hfa); rintro ⟨_, bk1⟩ ⟨_, hbk1⟩
          apply WP.spec_bind (a3g q 2#usize (by decide)); rintro x2 hx2
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec rr f hfr); rintro ⟨_, bk2⟩ ⟨_, hbk2⟩
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)); rintro i1 hi1
          rw [WP.spec_ok]
          simp only
          have hi1' : i1.val = i.val + 1 := by simpa using hi1
          refine ⟨?_, by omega⟩
          rw [hbk, hbk1, hbk2, hi1']
          simp only [alloc.vec.Vec.set_val_eq]
          rw [hfv]
          have hy0 : tv rs.val (h3 roles.val[i.val]).1 = 0 := by
            rw [← hfv, ← tv_get _ _ hfw, ← hy, h0]; rfl
          exact rinv_new (w := w) hI hlt' (by rw [← hfv]; omega) hy0 x1 x2 (by rw [hx1, hq]; rfl) (by rw [hx2, hq]; rfl)
        · rw [if_neg h0]
          apply WP.spec_bind (alloc.vec.Vec.index_usize_spec ra f hfa); rintro y1 hy1
          apply WP.spec_bind (a3g q 1#usize (by decide)); rintro x1 hx1
          by_cases hn1 : (y1 != x1) = true
          · rw [if_pos hn1, WP.spec_ok]; simp
          · rw [if_neg hn1]
            apply WP.spec_bind (alloc.vec.Vec.index_usize_spec rr f hfr); rintro y2 hy2
            apply WP.spec_bind (a3g q 2#usize (by decide)); rintro x2 hx2
            by_cases hn2 : (y2 != x2) = true
            · rw [if_pos hn2, WP.spec_ok]; simp
            · rw [if_neg hn2]
              apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)); rintro i1 hi1
              rw [WP.spec_ok]
              simp only
              have hi1' : i1.val = i.val + 1 := by simpa using hi1
              refine ⟨?_, by omega⟩
              rw [hi1']
              have e1 : y1 = x1 := UScalar.eq_of_val_eq (by simpa using hn1)
              have e2 : y2 = x2 := UScalar.eq_of_val_eq (by simpa using hn2)
              have hy0 : tv rs.val (h3 roles.val[i.val]).1 ≠ 0 := by
                rw [← hfv, ← tv_get _ _ hfw, ← hy]; intro e; exact h0 (UScalar.eq_of_val_eq e)
              refine rinv_old (w := w) hI hlt' (by rw [← hfv]; omega) hy0 ?_ ?_
              · rw [← hfv, ← tv_get _ _ (by omega), ← hy1, e1, hx1, hq]; rfl
              · rw [← hfv, ← tv_get _ _ (by omega), ← hy2, e2, hx2, hq]; rfl
    · rw [if_neg hlt, WP.spec_ok]
      intro _
      have : i.val = roles.val.length := by
        have : ¬ i.val < roles.val.length := fun h => hlt (by have := Slice.len_val roles; scalar_tac)
        omega
      rw [← this]; exact hI
  · exact hI

/-! ### The filler halves -/

structure FInv (fills : List (Array U32 3#usize)) (w : Nat) (rs ra fs fb : List U32) (j : Nat) : Prop where
  le : j ≤ fills.length
  l1 : fs.length = w
  l2 : fb.length = w
  cov : ∀ q ∈ fills.take j, (h3 q).1 < w ∧ tv rs (h3 q).1 ≠ 0 ∧ tv ra (h3 q).1 = (h3 q).2.1 ∧
    tv fs (h3 q).1 = 1 ∧ tv fb (h3 q).1 = (h3 q).2.2
  snd : ∀ f < w, tv fs f ≠ 0 → tv fs f = 1 ∧ ∃ a, (f, a, tv fb f) ∈ fills.map h3

theorem finv_new {fills : List (Array U32 3#usize)} {w : Nat} {rs ra fs fb : List U32} {j : Nat}
    (hI : FInv fills w rs ra fs fb j) (hj : j < fills.length) (hf : (h3 fills[j]).1 < w)
    (hr : tv rs (h3 fills[j]).1 ≠ 0) (ha : tv ra (h3 fills[j]).1 = (h3 fills[j]).2.1)
    (h0 : tv fs (h3 fills[j]).1 = 0) (x2 : U32) (hx2 : x2.val = (h3 fills[j]).2.2) :
    FInv fills w rs ra (fs.set (h3 fills[j]).1 1#u32) (fb.set (h3 fills[j]).1 x2) (j + 1) := by
  have l1 := hI.l1; have l2 := hI.l2
  refine ⟨by omega, by simp [l1], by simp [l2], ?_, ?_⟩
  · intro q hq
    rw [take_snoc _ _ hj] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hI.cov q hq
      have hne : (h3 q).1 ≠ (h3 fills[j]).1 := by intro e; rw [e] at c4; omega
      refine ⟨c1, c2, c3, ?_, ?_⟩
      · rw [gv_set _ _ _ _ (by omega), if_neg hne]; exact c4
      · rw [gv_set _ _ _ _ (by omega), if_neg hne]; exact c5
    · have : q = fills[j] := by simpa using hq
      subst this
      refine ⟨hf, hr, ha, ?_, ?_⟩
      · rw [gv_set _ _ _ _ (by omega), if_pos rfl]; rfl
      · rw [gv_set _ _ _ _ (by omega), if_pos rfl]; exact hx2
  · intro g hg hne
    rw [gv_set _ _ _ _ (by omega)] at hne ⊢
    rw [gv_set _ _ _ _ (by omega)]
    by_cases e : g = (h3 fills[j]).1
    · simp only [if_pos e] at hne ⊢
      refine ⟨rfl, (h3 fills[j]).2.1, ?_⟩
      rw [hx2, e]
      exact List.mem_map.mpr ⟨fills[j], List.getElem_mem _, rfl⟩
    · simp only [if_neg e] at hne ⊢
      exact hI.snd g hg hne

theorem finv_old {fills : List (Array U32 3#usize)} {w : Nat} {rs ra fs fb : List U32} {j : Nat}
    (hI : FInv fills w rs ra fs fb j) (hj : j < fills.length) (hf : (h3 fills[j]).1 < w)
    (hr : tv rs (h3 fills[j]).1 ≠ 0) (ha : tv ra (h3 fills[j]).1 = (h3 fills[j]).2.1)
    (h0 : tv fs (h3 fills[j]).1 ≠ 0) (e2 : tv fb (h3 fills[j]).1 = (h3 fills[j]).2.2) :
    FInv fills w rs ra fs fb (j + 1) := by
  refine ⟨by omega, hI.l1, hI.l2, ?_, hI.snd⟩
  intro q hq
  rw [take_snoc _ _ hj] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hI.cov q hq
  · have : q = fills[j] := by simpa using hq
    subst this
    exact ⟨hf, hr, ha, (hI.snd _ hf h0).1, e2⟩

theorem fills_spec (fills : Slice (Array U32 3#usize)) (w : Nat) (rs ra : Slice U32)
    (hrs : rs.val.length = w) (hra : ra.val.length = w)
    (fs fb : alloc.vec.Vec U32) (j : Usize)
    (hI : FInv fills.val w rs.val ra.val fs.val fb.val j.val) :
    nf_pair_fills_loop fills rs ra fs fb j ⦃ r =>
      r.1 = true → FInv fills.val w rs.val ra.val r.2.1.val r.2.2.val fills.val.length ⦄ := by
  unfold nf_pair_fills_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize => fills.val.length - p.2.2.val)
    (fun p => FInv fills.val w rs.val ra.val p.1.val p.2.1.val p.2.2.val)
  · rintro ⟨fs, fb, j⟩ hI
    simp only at hI ⊢
    unfold nf_pair_fills_loop.body
    have l1 := hI.l1; have l2 := hI.l2; have hle := hI.le
    by_cases hlt : j < Slice.len fills
    · rw [if_pos hlt]
      have hlt' : j.val < fills.val.length := by have := Slice.len_val fills; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec fills j hlt'); rintro q hq
      apply WP.spec_bind (a3g q 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (cast_us x0); rintro f hf
      have hfv : f.val = (h3 fills.val[j.val]).1 := by rw [hf, hx0, hq]; rfl
      by_cases hge : f >= Slice.len rs
      · rw [if_pos hge, WP.spec_ok]; simp
      · rw [if_neg hge]
        have hfw : f.val < rs.val.length := by
          have := Slice.len_val rs; scalar_tac
        have hfa : f.val < ra.val.length := by omega
        have hfs : f.val < fs.val.length := by omega
        have hfb : f.val < fb.val.length := by omega
        apply WP.spec_bind (Slice.index_usize_spec rs f hfw); rintro y hy
        by_cases h0 : y = 0#u32
        · rw [if_pos h0, WP.spec_ok]; simp
        rw [if_neg h0]
        have hr : tv rs.val (h3 fills.val[j.val]).1 ≠ 0 := by
          rw [← hfv, ← tv_get _ _ hfw, ← hy]; intro e; exact h0 (UScalar.eq_of_val_eq e)
        apply WP.spec_bind (Slice.index_usize_spec ra f hfa); rintro y1 hy1
        apply WP.spec_bind (a3g q 1#usize (by decide)); rintro x1 hx1
        by_cases hn1 : (y1 != x1) = true
        · rw [if_pos hn1, WP.spec_ok]; simp
        rw [if_neg hn1]
        have e1 : y1 = x1 := UScalar.eq_of_val_eq (by simpa using hn1)
        have ha : tv ra.val (h3 fills.val[j.val]).1 = (h3 fills.val[j.val]).2.1 := by
          rw [← hfv, ← tv_get _ _ hfa, ← hy1, e1, hx1, hq]; rfl
        simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec fs f hfs); rintro y2 hy2
        by_cases h2 : y2 = 0#u32
        · rw [if_pos h2]
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec fs f hfs); rintro ⟨_, bk⟩ ⟨_, hbk⟩
          apply WP.spec_bind (a3g q 2#usize (by decide)); rintro x2 hx2
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec fb f hfb); rintro ⟨_, bk1⟩ ⟨_, hbk1⟩
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac)); rintro j1 hj1
          rw [WP.spec_ok]
          simp only
          have hj1' : j1.val = j.val + 1 := by simpa using hj1
          refine ⟨?_, by omega⟩
          rw [hbk, hbk1, hj1']
          simp only [alloc.vec.Vec.set_val_eq]
          rw [hfv]
          have hy0 : tv fs.val (h3 fills.val[j.val]).1 = 0 := by
            rw [← hfv, ← tv_get _ _ hfs, ← hy2, h2]; rfl
          exact finv_new (w := w) hI hlt' (by rw [← hfv]; omega) hr ha hy0 x2 (by rw [hx2, hq]; rfl)
        · rw [if_neg h2]
          apply WP.spec_bind (alloc.vec.Vec.index_usize_spec fb f hfb); rintro y3 hy3
          apply WP.spec_bind (a3g q 2#usize (by decide)); rintro x2 hx2
          by_cases hn2 : (y3 != x2) = true
          · rw [if_pos hn2, WP.spec_ok]; simp
          rw [if_neg hn2]
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac)); rintro j1 hj1
          rw [WP.spec_ok]
          simp only
          have hj1' : j1.val = j.val + 1 := by simpa using hj1
          refine ⟨?_, by omega⟩
          rw [hj1']
          have e2 : y3 = x2 := UScalar.eq_of_val_eq (by simpa using hn2)
          have hy0 : tv fs.val (h3 fills.val[j.val]).1 ≠ 0 := by
            rw [← hfv, ← tv_get _ _ hfs, ← hy2]; intro e; exact h2 (UScalar.eq_of_val_eq e)
          refine finv_old (w := w) hI hlt' (by rw [← hfv]; omega) hr ha hy0 ?_
          rw [← hfv, ← tv_get _ _ hfb, ← hy3, e2, hx2, hq]; rfl
    · rw [if_neg hlt, WP.spec_ok]
      intro _
      have : j.val = fills.val.length := by
        have : ¬ j.val < fills.val.length := fun h => hlt (by have := Slice.len_val fills; scalar_tac)
        omega
      rw [← this]; exact hI
  · exact hI

/-! ### The emission loop -/

/-- The filler of `f`: its filler half, or `⊤`. -/
def Bf (fs fb : List U32) (f : Nat) : Nat := if tv fs f = 1 then tv fb f else 0

/-- What the loop has appended for `f`. -/
def Em (fs fb ra rr : List U32) (N3 : List T3) (P5 : List Nat) (f : Nat) : Prop :=
  (Bf fs fb f = 1 → tv ra f ∈ P5) ∧ (Bf fs fb f ≠ 1 → (tv ra f, tv rr f, Bf fs fb f) ∈ N3)

structure EInv (roles : List (Array U32 3#usize)) (w : Nat) (rs0 ra rr fs fb : List U32)
    (out0 : NfOut) (rs : List U32) (out : NfOut) (l : Nat) : Prop where
  le : l ≤ roles.length
  len : rs.length = w
  shape : out = { out0 with nf3 := out.nf3, nf5 := out.nf5, cn := out.cn, rn := out.rn, sk := out.sk }
  lists : ∃ N3 P5, out.nf3.val.map h3 = out0.nf3.val.map h3 ++ N3 ∧
    out.nf5.val.map (·.val) = out0.nf5.val.map (·.val) ++ P5 ∧
    (∀ e ∈ N3, ∃ f < w, tv rs0 f = 1 ∧ Bf fs fb f ≠ 1 ∧ e = (tv ra f, tv rr f, Bf fs fb f)) ∧
    (∀ a ∈ P5, ∃ f < w, tv rs0 f = 1 ∧ Bf fs fb f = 1 ∧ a = tv ra f) ∧
    (∀ f < w, (tv rs f = tv rs0 f ∧ tv rs f ≠ 2) ∨
      (tv rs0 f = 1 ∧ tv rs f = 2 ∧ Em fs fb ra rr N3 P5 f))
  done : ∀ q ∈ roles.take l, tv rs (h3 q).1 = 2
  tot : tot out ≤ tot out0 + 5 * l

theorem em_mono {fs fb ra rr : List U32} {N3 N3' : List T3} {P5 P5' : List Nat} {f : Nat}
    (h : Em fs fb ra rr N3 P5 f) (h3' : ∀ e ∈ N3, e ∈ N3') (h5' : ∀ a ∈ P5, a ∈ P5') :
    Em fs fb ra rr N3' P5' f :=
  ⟨fun e => h5' _ (h.1 e), fun e => h3' _ (h.2 e)⟩

theorem einv_skip {roles : List (Array U32 3#usize)} {w : Nat} {rs0 ra rr fs fb : List U32}
    {out0 : NfOut} {rs : List U32} {out : NfOut} {l : Nat}
    (hR : RInv roles w rs0 ra rr roles.length)
    (hI : EInv roles w rs0 ra rr fs fb out0 rs out l) (hl : l < roles.length)
    (h1 : tv rs (h3 roles[l]).1 ≠ 1) :
    EInv roles w rs0 ra rr fs fb out0 rs out (l + 1) := by
  refine ⟨by omega, hI.len, hI.shape, hI.lists, ?_, by have := hI.tot; omega⟩
  intro q hq
  rw [take_snoc _ _ hl] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hI.done q hq
  · have : q = roles[l] := by simpa using hq
    subst this
    obtain ⟨c1, c2, _, _⟩ := hR.cov roles[l] (by rw [List.take_length]; exact List.getElem_mem hl)
    obtain ⟨_, _, _, _, _, _, hst⟩ := hI.lists
    rcases hst _ c1 with ⟨e1, _⟩ | ⟨_, e2, _⟩
    · omega
    · exact e2

theorem einv_fire {roles : List (Array U32 3#usize)} {w : Nat} {rs0 ra rr fs fb : List U32}
    {out0 : NfOut} {rs : List U32} {out : NfOut} {l : Nat}
    (hR : RInv roles w rs0 ra rr roles.length)
    (hI : EInv roles w rs0 ra rr fs fb out0 rs out l) (hl : l < roles.length)
    (h1 : tv rs (h3 roles[l]).1 = 1) (out' : NfOut)
    (hsh : out' = { out0 with nf3 := out'.nf3, nf5 := out'.nf5, cn := out'.cn, rn := out'.rn, sk := out'.sk })
    (hn3 : out'.nf3.val.map h3 = out.nf3.val.map h3 ++
      (if Bf fs fb (h3 roles[l]).1 = 1 then [] else
        [(tv ra (h3 roles[l]).1, tv rr (h3 roles[l]).1, Bf fs fb (h3 roles[l]).1)]))
    (hn5 : out'.nf5.val.map (·.val) = out.nf5.val.map (·.val) ++
      (if Bf fs fb (h3 roles[l]).1 = 1 then [tv ra (h3 roles[l]).1] else []))
    (ht : tot out' ≤ tot out + 5) :
    EInv roles w rs0 ra rr fs fb out0 (rs.set (h3 roles[l]).1 2#u32) out' (l + 1) := by
  obtain ⟨c1, c2, _, _⟩ := hR.cov roles[l] (by rw [List.take_length]; exact List.getElem_mem hl)
  set f := (h3 roles[l]).1 with hfdef
  have hlen := hI.len
  obtain ⟨N3, P5, e3, e5, s3, s5, hst⟩ := hI.lists
  have h01 : tv rs0 f = 1 := by
    rcases hst f c1 with ⟨e, _⟩ | ⟨_, e, _⟩
    · omega
    · omega
  let N3' := N3 ++ (if Bf fs fb f = 1 then [] else [(tv ra f, tv rr f, Bf fs fb f)])
  let P5' := P5 ++ (if Bf fs fb f = 1 then [tv ra f] else [])
  have i3 : ∀ e ∈ N3, e ∈ N3' := fun e h => List.mem_append_left _ h
  have i5 : ∀ a ∈ P5, a ∈ P5' := fun e h => List.mem_append_left _ h
  refine ⟨by omega, by simp [hlen], hsh, ⟨N3', P5', ?_, ?_, ?_, ?_, ?_⟩, ?_, by have := hI.tot; omega⟩
  · rw [hn3, e3, List.append_assoc]
  · rw [hn5, e5, List.append_assoc]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact s3 e he
    · by_cases hb : Bf fs fb f = 1
      · simp [hb] at he
      · simp only [if_neg hb, List.mem_singleton] at he
        exact ⟨f, c1, h01, hb, he⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact s5 a ha
    · by_cases hb : Bf fs fb f = 1
      · simp only [if_pos hb, List.mem_singleton] at ha
        exact ⟨f, c1, h01, hb, ha⟩
      · simp [hb] at ha
  · intro g hg
    rw [gv_set _ _ _ _ (by omega)]
    by_cases e : g = f
    · subst e
      refine Or.inr ⟨h01, by simp, ?_, ?_⟩
      · intro hb; simp [P5', hb]
      · intro hb; simp [N3', hb]
    · simp only [if_neg e]
      rcases hst g hg with h | ⟨a1, a2, a3⟩
      · exact Or.inl h
      · exact Or.inr ⟨a1, a2, em_mono a3 i3 i5⟩
  · intro q hq
    rw [take_snoc _ _ hl] at hq
    rw [gv_set _ _ _ _ (by omega)]
    rcases List.mem_append.mp hq with hq | hq
    · by_cases e : (h3 q).1 = f
      · simp [e]
      · simp only [if_neg e]; exact hI.done q hq
    · have : q = roles[l] := by simpa using hq
      subst this
      simp only [← hfdef, if_pos rfl]; rfl

theorem shape_upd {out out0 : NfOut}
    (hs : out = { out0 with nf3 := out.nf3, nf5 := out.nf5, cn := out.cn, rn := out.rn, sk := out.sk })
    (a b c d e) :
    ({ out with nf3 := a, nf5 := b, cn := c, rn := d, sk := e } : NfOut) =
      { out0 with nf3 := a, nf5 := b, cn := c, rn := d, sk := e } := by
  cases out; cases out0; simp only [NfOut.mk.injEq] at hs ⊢; simp_all

/-- The fourteen vectors of an output, as the tuple `nf_pair_emit_loop` returns. -/
def tup (o : NfOut) := (o.nf1, o.nf2, o.nf3, o.nf4, o.nf5, o.nf6, o.nf7, o.refl, o.roles, o.fills,
  o.res, o.cn, o.rn, o.sk)

theorem pemit_loop_spec (roles : List (Array U32 3#usize)) (w : Nat) (rs0 ra rr : List U32)
    (fs fb : Slice U32) (out0 : NfOut)
    (hro : out0.roles.val = roles) (hR : RInv roles w rs0 ra rr roles.length)
    (hfs : fs.val.length = w) (hfb : fb.val.length = w)
    (hcap : tot out0 + 5 * roles.length ≤ Usize.max)
    (rs : alloc.vec.Vec U32) (out : NfOut) (l : Usize)
    (hI : EInv roles w rs0 ra rr fs.val fb.val out0 rs.val out l.val) :
    nf_pair_emit_loop rs fs fb out l ⦃ r => ∃ o : NfOut, r.2 = tup o ∧
      EInv roles w rs0 ra rr fs.val fb.val out0 r.1.val o roles.length ⦄ := by
  unfold nf_pair_emit_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × NfOut × Usize => roles.length - p.2.2.val)
    (fun p => EInv roles w rs0 ra rr fs.val fb.val out0 p.1.val p.2.1 p.2.2.val)
  · rintro ⟨rs, out, l⟩ hI
    simp only at hI ⊢
    unfold nf_pair_emit_loop.body
    have hro' : out.roles.val = roles := (congrArg (fun o : NfOut => o.roles.val) hI.shape).trans hro
    have hle := hI.le
    have hlen := hI.len
    by_cases hlt : l < alloc.vec.Vec.len out.roles
    · rw [if_pos hlt]
      have hlt' : l.val < roles.length := by
        have h' : l.val < (alloc.vec.Vec.len out.roles).val := hlt
        rw [alloc.vec.Vec.len_val] at h'; rw [← hro']; exact h'
      have htot := hI.tot
      have ht0 : tot out + 5 ≤ Usize.max := by
        have : 5 * l.val + 5 ≤ 5 * roles.length := by omega
        omega
      unfold tot at ht0
      have hq : (out.roles.val[l.val]'(by rw [hro']; exact hlt')) = roles[l.val] := by simp [hro']
      obtain ⟨c1, c2, c3, c4⟩ := hR.cov roles[l.val] (by rw [List.take_length]; exact List.getElem_mem hlt')
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec out.roles l (show l.val < out.roles.val.length by rw [hro']; exact hlt'))
      rintro q hq'
      rw [hq] at hq'
      subst hq'
      apply WP.spec_bind (a3g roles[l.val] 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (cast_us x0); rintro f hf
      have hfv : f.val = (h3 roles[l.val]).1 := by rw [hf, hx0]; rfl
      have hfr : f.val < rs.val.length := by omega
      have hff : f.val < fs.val.length := by omega
      have hfb' : f.val < fb.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec rs f hfr); rintro y hy
      have hy1 : tv rs.val f.val = y.val := by rw [hy, tv_get]
      by_cases hi2 : y = 1#u32
      · rw [if_pos hi2]
        have h1 : tv rs.val (h3 roles[l.val]).1 = 1 := by rw [← hfv, hy1, hi2]; rfl
        apply WP.spec_bind (Pₘ := fun t : alloc.vec.Vec U32 × alloc.vec.Vec (Array U32 3#usize) ×
            alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec (Array U32 4#usize) =>
          t.1.val = rs.val.set f.val 2#u32 ∧
          t.2.1.val.map h3 = out.nf3.val.map h3 ++
            (if Bf fs.val fb.val f.val = 1 then [] else
              [(tv ra f.val, tv rr f.val, Bf fs.val fb.val f.val)]) ∧
          t.2.2.1.val.map (·.val) = out.nf5.val.map (·.val) ++
            (if Bf fs.val fb.val f.val = 1 then [tv ra f.val] else []) ∧
          t.2.2.2.1.val.length ≤ out.cn.val.length + 2 ∧
          t.2.2.2.2.1.val.length = out.rn.val.length + 1 ∧
          t.2.2.2.2.2.val.length = out.sk.val.length + 1)
        · apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec rs f hfr); rintro ⟨_, bk⟩ ⟨_, hbk⟩
          apply WP.spec_bind (a3g roles[l.val] 1#usize (by decide)); rintro a ha
          apply WP.spec_bind (a3g roles[l.val] 2#usize (by decide)); rintro r hr
          apply WP.spec_bind (Slice.index_usize_spec fs f hff); rintro i3 hi3
          have hav : a.val = tv ra f.val := by rw [ha, hfv, c3]; rfl
          have hrv : r.val = tv rr f.val := by rw [hr, hfv, c4]; rfl
          apply WP.spec_bind (Pₘ := fun p : alloc.vec.Vec U32 × U32 =>
            p.1.val = rs.val.set f.val 2#u32 ∧ p.2.val = Bf fs.val fb.val f.val)
          · by_cases e3 : i3 = 1#u32
            · rw [if_pos e3]
              apply WP.spec_bind (Slice.index_usize_spec fb f hfb'); rintro b1 hb1
              rw [WP.spec_ok]
              refine ⟨by simp only; rw [hbk]; simp only [alloc.vec.Vec.set_val_eq], ?_⟩
              have : tv fs.val f.val = 1 := by rw [← tv_get _ _ hff, ← hi3, e3]; rfl
              rw [Bf, if_pos this, hb1, tv_get]
            · rw [if_neg e3, WP.spec_ok]
              refine ⟨by simp only; rw [hbk]; simp only [alloc.vec.Vec.set_val_eq], ?_⟩
              have : tv fs.val f.val ≠ 1 := by
                rw [← tv_get _ _ hff, ← hi3]; intro e; exact e3 (UScalar.eq_of_val_eq e)
              rw [Bf, if_neg this, top_val]
          rintro ⟨rs2, b⟩ ⟨hrs2, hb⟩
          apply WP.spec_bind (alloc.vec.Vec.push_spec out.rn r (by omega)); rintro v5 hv5
          apply WP.spec_bind (alloc.vec.Vec.push_spec out.cn a (by omega)); rintro v6 hv6
          apply WP.spec_bind (Pₘ := fun t : alloc.vec.Vec (Array U32 3#usize) × alloc.vec.Vec U32 × alloc.vec.Vec U32 =>
            (b.val = 1 → t.1 = out.nf3 ∧ t.2.1.val = out.nf5.val ++ [a] ∧ t.2.2 = v6) ∧
            (b.val ≠ 1 → t.1.val.map h3 = out.nf3.val.map h3 ++ [(a.val, r.val, b.val)] ∧ t.2.1 = out.nf5 ∧
              t.2.2.val = v6.val ++ [b]))
          · by_cases eb : b = NF_BOTTOM
            · rw [if_pos eb]
              apply WP.spec_bind (alloc.vec.Vec.push_spec out.nf5 a (by omega)); rintro v10 hv10
              rw [WP.spec_ok]
              have : b.val = 1 := by rw [eb, bot_val]
              exact ⟨fun _ => ⟨rfl, hv10, rfl⟩, fun h => absurd this h⟩
            · rw [if_neg eb]
              have hb1 : b.val ≠ 1 := fun h => eb (UScalar.eq_of_val_eq (by rw [h, bot_val]))
              apply WP.spec_bind (alloc.vec.Vec.push_spec v6 b (by rw [hv6]; simp only [List.length_append, List.length_singleton]; omega)); rintro v10 hv10
              apply WP.spec_bind (alloc.vec.Vec.push_spec out.nf3 _ (by omega)); rintro v11 hv11
              rw [WP.spec_ok]
              exact ⟨fun h => absurd h hb1, fun _ => ⟨by simp only; rw [hv11]; simp [h3_make], rfl, hv10⟩⟩
          rintro ⟨v7, v8, v9⟩ ⟨hb1, hb2⟩
          simp only at hb1 hb2
          apply WP.spec_bind (alloc.vec.Vec.push_spec out.sk _ (by omega)); rintro v10 hv10
          rw [WP.spec_ok]
          simp only
          refine ⟨hrs2, ?_, ?_, ?_, by rw [hv5]; simp, by rw [hv10]; simp⟩
          · by_cases e : Bf fs.val fb.val f.val = 1
            · rw [if_pos e]; rw [← hb] at e; rw [(hb1 e).1]; simp
            · rw [if_neg e]; rw [← hb] at e; rw [(hb2 e).1]; simp [hav, hrv, hb]
          · by_cases e : Bf fs.val fb.val f.val = 1
            · rw [if_pos e]; rw [← hb] at e; rw [(hb1 e).2.1]; simp [hav]
            · rw [if_neg e]; rw [← hb] at e; rw [(hb2 e).2.1]; simp
          · by_cases e : b.val = 1
            · rw [(hb1 e).2.2, hv6]; simp
            · rw [(hb2 e).2.2, hv6]; simp
        rintro ⟨rs1, v, v1, v2, v3, v4⟩ ⟨hrs1, hv, hv1, hv2, hv3, hv4⟩
        simp only at hrs1 hv hv1 hv2 hv3 hv4
        apply WP.spec_bind (Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac)); rintro l1 hl1
        rw [WP.spec_ok]
        simp only
        have hl1' : l1.val = l.val + 1 := by simpa using hl1
        refine ⟨?_, by omega⟩
        rw [hl1', hrs1, hfv]
        rw [hfv] at hv hv1
        refine einv_fire hR hI hlt' h1 _ (shape_upd hI.shape _ _ _ _ _) hv hv1 ?_
        simp only [tot]
        have e3 := congrArg List.length hv
        have e5 := congrArg List.length hv1
        simp only [List.length_map, List.length_append] at e3 e5
        have : (if Bf fs.val fb.val (h3 roles[l.val]).1 = 1 then ([] : List T3) else
            [(tv ra (h3 roles[l.val]).1, tv rr (h3 roles[l.val]).1, Bf fs.val fb.val (h3 roles[l.val]).1)]).length +
            (if Bf fs.val fb.val (h3 roles[l.val]).1 = 1 then [tv ra (h3 roles[l.val]).1] else []).length = 1 := by
          split <;> simp
        omega
      · rw [if_neg hi2]
        apply WP.spec_bind (Pₘ := fun t => t = (rs, out.nf3, out.nf5, out.cn, out.rn, out.sk))
          (by rw [WP.spec_ok])
        rintro t ht
        subst ht
        apply WP.spec_bind (Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac)); rintro l1 hl1
        rw [WP.spec_ok]
        simp only
        have hl1' : l1.val = l.val + 1 := by simpa using hl1
        refine ⟨?_, by omega⟩
        rw [hl1']
        have h1 : tv rs.val (h3 roles[l.val]).1 ≠ 1 := by
          rw [← hfv, hy1]; intro e; exact hi2 (UScalar.eq_of_val_eq e)
        exact einv_skip hR hI hlt' h1
    · rw [if_neg hlt, WP.spec_ok]
      have : l.val = roles.length := by
        have : ¬ l.val < roles.length := fun h => hlt (by
          show l.val < (alloc.vec.Vec.len out.roles).val
          rw [alloc.vec.Vec.len_val]; show l.val < out.roles.val.length; rw [hro']; exact h)
        omega
      exact ⟨out, rfl, by rw [← this]; exact hI⟩
  · exact hI

theorem pemit_spec (roles : List (Array U32 3#usize)) (w : Nat) (rs0 ra rr : List U32)
    (fs fb : Slice U32) (out0 : NfOut)
    (hro : out0.roles.val = roles) (hR : RInv roles w rs0 ra rr roles.length)
    (hfs : fs.val.length = w) (hfb : fb.val.length = w)
    (hcap : tot out0 + 5 * roles.length ≤ Usize.max)
    (rs : alloc.vec.Vec U32)
    (hI : EInv roles w rs0 ra rr fs.val fb.val out0 rs.val out0 0) :
    nf_pair_emit rs fs fb out0 ⦃ r => EInv roles w rs0 ra rr fs.val fb.val out0 r.1.val r.2 roles.length ⦄ := by
  unfold nf_pair_emit
  apply WP.spec_bind (pemit_loop_spec roles w rs0 ra rr fs fb out0 hro hR hfs hfb hcap rs out0 0#usize hI)
  rintro ⟨rs2, t⟩ ⟨o, ht, hE⟩
  simp only at ht hE
  subst ht
  show WP.spec (ok (rs2, o)) _
  rw [WP.spec_ok]
  exact hE

/-! ### `PairOK` from the three passes -/

theorem pairok_of {roles fills : List (Array U32 3#usize)} {w : Nat} {rs0 ra rr fs fb rs : List U32}
    {out0 o : NfOut}
    (hR : RInv roles w rs0 ra rr roles.length) (hF : FInv fills w rs0 ra fs fb fills.length)
    (hE : EInv roles w rs0 ra rr fs fb out0 rs o roles.length) :
    ∃ N3 P5, o.nf3.val.map h3 = out0.nf3.val.map h3 ++ N3 ∧
      o.nf5.val.map (·.val) = out0.nf5.val.map (·.val) ++ P5 ∧
      PairOK (roles.map h3) (fills.map h3) N3 P5 := by
  obtain ⟨N3, P5, e3, e5, s3, s5, hst⟩ := hE.lists
  have rcov := hR.cov; rw [List.take_length] at rcov
  have fcov := hF.cov; rw [List.take_length] at fcov
  have hdone := hE.done; rw [List.take_length] at hdone
  have fs01 : ∀ f < w, tv fs f ≠ 1 → ∀ a b, (f, a, b) ∉ fills.map h3 := by
    intro f hf h1 a b hm
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
    have := (fcov q hq).2.2.2.1
    rw [e] at this; exact h1 this
  have fill_of : ∀ f < w, tv fs f = 1 → (f, tv ra f, tv fb f) ∈ fills.map h3 := by
    intro f hf h1
    obtain ⟨_, a', ha'⟩ := hF.snd f hf (by omega)
    obtain ⟨q, hq, e⟩ := List.mem_map.mp ha'
    have := (fcov q hq).2.2.1
    rw [e] at this; simp only at this
    rw [this]; exact ha'
  refine ⟨N3, P5, e3, e5, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f a r a' r' h1 h2
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h1
    obtain ⟨q', hq', e'⟩ := List.mem_map.mp h2
    have c := rcov q hq; have c' := rcov q' hq'
    rw [e] at c; rw [e'] at c'
    simp only at c c'
    exact ⟨c.2.2.1.symm.trans c'.2.2.1, c.2.2.2.symm.trans c'.2.2.2⟩
  · intro f a b a' b' h1 h2
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h1
    obtain ⟨q', hq', e'⟩ := List.mem_map.mp h2
    have c := fcov q hq; have c' := fcov q' hq'
    rw [e] at c; rw [e'] at c'
    simp only at c c'
    exact c.2.2.2.2.symm.trans c'.2.2.2.2
  · intro f a b h
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h
    have c := fcov q hq
    rw [e] at c; simp only at c
    have := (hR.snd f c.1 c.2.1).2
    rw [c.2.2.1] at this
    exact ⟨_, this⟩
  · intro f a r h
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h
    have c := rcov q hq
    have d := hdone q hq
    rw [e] at c d; simp only at c d
    rcases hst f c.1 with ⟨_, h2⟩ | ⟨_, _, em⟩
    · exact absurd d h2
    · rw [← c.2.2.1, ← c.2.2.2]
      by_cases h1 : tv fs f = 1
      · left
        have hb : Bf fs fb f = tv fb f := by rw [Bf, if_pos h1]
        refine ⟨tv fb f, fill_of f c.1 h1, fun hb1 => em.1 (by rw [hb]; exact hb1), fun hb1 => ?_⟩
        have := em.2 (by rw [hb]; exact hb1)
        rw [hb] at this; exact this
      · right
        have hb : Bf fs fb f = 0 := by rw [Bf, if_neg h1]
        refine ⟨fun a' b' => fs01 f c.1 h1 a' b', ?_⟩
        have := em.2 (by rw [hb]; omega)
        rw [hb] at this; exact this
  · intro a r b h
    obtain ⟨f, hf, h01, hb1, e⟩ := s3 _ h
    simp only [Prod.mk.injEq] at e
    obtain ⟨ea, er, eb⟩ := e
    refine ⟨f, ?_, ?_⟩
    · have := (hR.snd f hf (by omega)).2
      rw [ea, er]; exact this
    · by_cases h1 : tv fs f = 1
      · left; rw [ea, eb, Bf, if_pos h1]; exact fill_of f hf h1
      · right; rw [eb, Bf, if_neg h1]
  · intro a h
    obtain ⟨f, hf, h01, hb1, ea⟩ := s5 _ h
    have h1 : tv fs f = 1 := by
      by_contra h1; rw [Bf, if_neg h1] at hb1; omega
    have hfb : tv fb f = 1 := by rw [Bf, if_pos h1] at hb1; exact hb1
    refine ⟨f, tv rr f, ?_, ?_⟩
    · have := (hR.snd f hf (by omega)).2
      rw [ea]; exact this
    · have := fill_of f hf h1
      rw [hfb] at this; rw [ea]; exact this

/-! ### `nf_pair` -/

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem zeros_spec (n : Usize) : nf_zeros n ⦃ v => v.val = List.replicate n.val 0#u32 ⦄ := by
  unfold nf_zeros nf_zeros_loop
  apply loop.spec_decr_nat (fun v : alloc.vec.Vec U32 => n.val - v.val.length)
    (fun v => v.val = List.replicate v.val.length 0#u32 ∧ v.val.length ≤ n.val)
  · intro v ⟨hv, hle⟩
    have hmx : n.val ≤ Usize.max := by clear hv; scalar_tac
    unfold nf_zeros_loop.body
    by_cases hlt : alloc.vec.Vec.len v < n
    · rw [if_pos hlt]
      have hlt' : v.val.length < n.val := by
        have h' : (alloc.vec.Vec.len v).val < n.val := hlt
        rw [alloc.vec.Vec.len_val] at h'; exact h'
      apply WP.spec_bind (alloc.vec.Vec.push_spec v 0#u32 (by omega)); rintro v1 hv1
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨?_, by rw [hv1]; simp; omega⟩, by rw [hv1]; simp; omega⟩
      rw [hv1, hv]; simp [List.replicate_succ']
    · rw [if_neg hlt, WP.spec_ok]
      have : v.val.length = n.val := by
        have : ¬ v.val.length < n.val := fun h => hlt (by
          show (alloc.vec.Vec.len v).val < n.val; rw [alloc.vec.Vec.len_val]; exact h)
        omega
      simp only
      rw [hv, this]
  · exact ⟨rfl, by simp⟩

theorem pair_spec (out : NfOut) (width : Usize)
    (hcap : tot out + 5 * out.roles.val.length ≤ Usize.max) :
    nf_pair out width ⦃ r => r.1 = true →
      r.2 = { out with nf3 := r.2.nf3, nf5 := r.2.nf5, cn := r.2.cn, rn := r.2.rn, sk := r.2.sk } ∧
      tot r.2 ≤ tot out + 5 * out.roles.val.length ∧
      ∃ N3 P5, r.2.nf3.val.map h3 = out.nf3.val.map h3 ++ N3 ∧
        r.2.nf5.val.map (·.val) = out.nf5.val.map (·.val) ++ P5 ∧
        PairOK (absO out).roles (absO out).fills N3 P5 ⦄ := by
  unfold nf_pair
  apply WP.spec_bind (zeros_spec width); rintro rs hrs
  have hR0 : RInv (alloc.vec.Vec.deref out.roles).val width.val rs.val rs.val rs.val (0#usize).val := by
    rw [deref_val]
    refine ⟨by simp, by rw [hrs]; simp, by rw [hrs]; simp, by rw [hrs]; simp, by simp, ?_⟩
    intro f _ h; rw [hrs, gv_rep] at h; exact absurd rfl h
  apply WP.spec_bind (roles_spec (alloc.vec.Vec.deref out.roles) width.val rs rs rs 0#usize hR0)
  rintro ⟨b, rs1, ra, rr⟩ hR
  simp only [deref_val] at hR
  simp only
  by_cases hb : b = true
  · simp only [hb]
    have hR := hR hb
    have hF0 : FInv (alloc.vec.Vec.deref out.fills).val width.val (alloc.vec.Vec.deref rs1).val
        (alloc.vec.Vec.deref ra).val rs.val rs.val (0#usize).val := by
      simp only [deref_val]
      refine ⟨by simp, by rw [hrs]; simp, by rw [hrs]; simp, by simp, ?_⟩
      intro f _ h; rw [hrs, gv_rep] at h; exact absurd rfl h
    apply WP.spec_bind (fills_spec (alloc.vec.Vec.deref out.fills) width.val
      (alloc.vec.Vec.deref rs1) (alloc.vec.Vec.deref ra) (by rw [deref_val]; exact hR.l1)
      (by rw [deref_val]; exact hR.l2) rs rs 0#usize hF0)
    rintro ⟨b1, fs, fb⟩ hF
    simp only [deref_val] at hF
    by_cases hb1 : b1 = true
    · show WP.spec (if b1 = true then _ else _) _
      rw [if_pos hb1]
      have hF := hF hb1
      have hE0 : EInv out.roles.val width.val rs1.val ra.val rr.val fs.val fb.val out rs1.val out 0 := by
        refine ⟨by simp, hR.l1, rfl, ⟨[], [], by simp, by simp, by simp, by simp, ?_⟩, by simp, by simp⟩
        intro f hf
        left
        refine ⟨rfl, fun h2 => ?_⟩
        have := (hR.snd f hf (by omega)).1
        omega
      apply WP.spec_bind (pemit_spec out.roles.val width.val rs1.val ra.val rr.val
        (alloc.vec.Vec.deref fs) (alloc.vec.Vec.deref fb) out rfl hR (by rw [deref_val]; exact hF.l1)
        (by rw [deref_val]; exact hF.l2) hcap rs1 (by simpa only [deref_val] using hE0))
      rintro ⟨rs2, o⟩ hE
      simp only [deref_val] at hE
      show WP.spec (ok (true, o)) _
      rw [WP.spec_ok]
      intro _
      obtain ⟨N3, P5, e3, e5, hP⟩ := pairok_of hR hF hE
      refine ⟨hE.shape, by have := hE.tot; simpa using this, N3, P5, e3, e5, hP⟩
    · have hb1' : b1 = false := by simpa using hb1
      simp only [hb1', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; simp
  · have hb' : b = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; simp

end NfCore
