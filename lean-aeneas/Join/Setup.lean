import Join.Route
import Join.Gen.Setupcore

/-!
# The width and the context list (`setupcore::sc_setup`)

`setup_spec`: when `sc_setup` on the vectors of `nfcore::nf_all` answers
`(true, w, cs)`, the width `w` and the context list `cs` meet every
hypothesis of `Join.RouteHyp` (ids below the width, the size bounds of the
index, every NF3 filler a context other than `⊥`, `⊤` a context). `cs`
holds exactly the ids of `cn`, `⊤` and the NF3 fillers, each once.
-/

namespace Join

open Aeneas Aeneas.Std Result ControlFlow
open ContextCalculus ELCore
open ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy
open ContextCalculus.ELCommonSourceRecognizerCopy.Source
open setupcore

/-! ### The maxima -/

theorem max1_spec (a : Slice U32) (m : U32) :
    setupcore.sc_max1 a m ⦃ r => m.val ≤ r.val ∧ ∀ x ∈ a.val, x.val ≤ r.val ⦄ := by
  unfold setupcore.sc_max1 setupcore.sc_max1_loop
  have := foreach_spec a.val.length (fun x : U32 × Usize => x.2.val) (fun x => x.1)
    (fun x => setupcore.sc_max1_loop.body a x.1 x.2)
    (fun r => m.val ≤ r.val) (fun r r' => r.val ≤ r'.val)
    (fun j r => ∀ h : j < a.val.length, (a.val[j]'h).val ≤ r.val)
    (fun _ => le_refl _) (fun _ _ _ h1 h2 => le_trans h1 h2)
    (fun j r r' h hp hj => le_trans (hp hj) h)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max1_loop.body
      have hi' : i < Slice.len a := by scalar_tac
      rw [if_pos hi']
      apply WP.spec_bind (Slice.index_usize_spec a i (by scalar_tac)); rintro x hx
      apply WP.spec_bind (Pₘ := fun m1 : U32 => mm.val ≤ m1.val ∧ x.val ≤ m1.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m1 ⟨h1, h2⟩
      apply WP.spec_bind (incr_spec i (n := a.val.length) (slice_len_le a) hi); rintro i3 hi3
      rw [WP.spec_ok]
      refine ⟨(m1, i3), rfl, hi3, le_trans hI h1, h1, fun h => ?_⟩
      have : a.val[i.val] = x := by rw [hx]
      rw [this]; exact h2)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max1_loop.body
      have hi' : ¬ i < Slice.len a := by scalar_tac
      rw [if_neg hi', WP.spec_ok])
    (m, 0#usize) (le_refl _)
  apply WP.spec_mono this
  rintro r ⟨hm, -, hP⟩
  refine ⟨hm, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact hP j (by simp) hj hj


@[step] theorem max1_step (a : Slice U32) (m : U32) :
    setupcore.sc_max1 a m ⦃ r => m.val ≤ r.val ∧ ∀ x ∈ a.val, x.val ≤ r.val ⦄ := max1_spec a m

theorem max2_spec (a : Slice (Array U32 2#usize)) (m : U32) :
    setupcore.sc_max2 a m ⦃ r => m.val ≤ r.val ∧
      ∀ x ∈ a.val, IdxCore.g2 x 0 ≤ r.val ∧ IdxCore.g2 x 1 ≤ r.val ⦄ := by
  unfold setupcore.sc_max2 setupcore.sc_max2_loop
  have := foreach_spec a.val.length (fun x : U32 × Usize => x.2.val) (fun x => x.1)
    (fun x => setupcore.sc_max2_loop.body a x.1 x.2)
    (fun r => m.val ≤ r.val) (fun r r' => r.val ≤ r'.val)
    (fun j r => ∀ h : j < a.val.length,
      IdxCore.g2 (a.val[j]'h) 0 ≤ r.val ∧ IdxCore.g2 (a.val[j]'h) 1 ≤ r.val)
    (fun _ => le_refl _) (fun _ _ _ h1 h2 => le_trans h1 h2)
    (fun j r r' h hp hj => ⟨le_trans (hp hj).1 h, le_trans (hp hj).2 h⟩)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max2_loop.body
      have hi' : i < Slice.len a := by scalar_tac
      rw [if_pos hi']
      apply WP.spec_bind (Slice.index_usize_spec a i (by scalar_tac)); rintro x hx
      apply WP.spec_bind (IdxCore.a2_get x 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (Pₘ := fun m1 : U32 => mm.val ≤ m1.val ∧ x0.val ≤ m1.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m1 ⟨h1, h2⟩
      apply WP.spec_bind (IdxCore.a2_get x 1#usize (by decide)); rintro x1 hx1
      apply WP.spec_bind (Pₘ := fun m2 : U32 => m1.val ≤ m2.val ∧ x1.val ≤ m2.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m2 ⟨h3, h4⟩
      apply WP.spec_bind (incr_spec i (n := a.val.length) (slice_len_le a) hi); rintro i3 hi3
      rw [WP.spec_ok]
      refine ⟨(m2, i3), rfl, hi3, le_trans hI (le_trans h1 h3), le_trans h1 h3, fun h => ?_⟩
      have : a.val[i.val] = x := by rw [hx]
      rw [this]
      have e0 : IdxCore.g2 x 0 = x0.val := hx0.symm
      have e1 : IdxCore.g2 x 1 = x1.val := hx1.symm
      show IdxCore.g2 x 0 ≤ m2.val ∧ IdxCore.g2 x 1 ≤ m2.val
      rw [e0, e1]; exact ⟨le_trans h2 h3, h4⟩)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max2_loop.body
      have hi' : ¬ i < Slice.len a := by scalar_tac
      rw [if_neg hi', WP.spec_ok])
    (m, 0#usize) (le_refl _)
  apply WP.spec_mono this
  rintro r ⟨hm, -, hP⟩
  refine ⟨hm, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact hP j (by simp) hj hj

@[step] theorem max2_step (a : Slice (Array U32 2#usize)) (m : U32) :
    setupcore.sc_max2 a m ⦃ r => m.val ≤ r.val ∧
      ∀ x ∈ a.val, IdxCore.g2 x 0 ≤ r.val ∧ IdxCore.g2 x 1 ≤ r.val ⦄ := max2_spec a m

theorem max3_spec (a : Slice (Array U32 3#usize)) (m : U32) :
    setupcore.sc_max3 a m ⦃ r => m.val ≤ r.val ∧
      ∀ x ∈ a.val, ∀ j, j < 3 → IdxCore.g3 x j ≤ r.val ⦄ := by
  unfold setupcore.sc_max3 setupcore.sc_max3_loop
  have := foreach_spec a.val.length (fun x : U32 × Usize => x.2.val) (fun x => x.1)
    (fun x => setupcore.sc_max3_loop.body a x.1 x.2)
    (fun r => m.val ≤ r.val) (fun r r' => r.val ≤ r'.val)
    (fun j r => ∀ h : j < a.val.length, ∀ k, k < 3 → IdxCore.g3 (a.val[j]'h) k ≤ r.val)
    (fun _ => le_refl _) (fun _ _ _ h1 h2 => le_trans h1 h2)
    (fun j r r' h hp hj k hk => le_trans (hp hj k hk) h)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max3_loop.body
      have hi' : i < Slice.len a := by scalar_tac
      rw [if_pos hi']
      apply WP.spec_bind (Slice.index_usize_spec a i (by scalar_tac)); rintro x hx
      apply WP.spec_bind (IdxCore.a3_get x 0#usize (by decide)); rintro x0 hx0
      apply WP.spec_bind (Pₘ := fun m1 : U32 => mm.val ≤ m1.val ∧ x0.val ≤ m1.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m1 ⟨h1, h2⟩
      apply WP.spec_bind (IdxCore.a3_get x 1#usize (by decide)); rintro x1 hx1
      apply WP.spec_bind (Pₘ := fun m2 : U32 => m1.val ≤ m2.val ∧ x1.val ≤ m2.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m2 ⟨h3, h4⟩
      apply WP.spec_bind (IdxCore.a3_get x 2#usize (by decide)); rintro x2 hx2
      apply WP.spec_bind (Pₘ := fun m3 : U32 => m2.val ≤ m3.val ∧ x2.val ≤ m3.val)
      · split
        · rw [WP.spec_ok]; constructor <;> scalar_tac
        · rw [WP.spec_ok]; constructor <;> scalar_tac
      rintro m3 ⟨h5, h6⟩
      apply WP.spec_bind (incr_spec i (n := a.val.length) (slice_len_le a) hi); rintro i3 hi3
      rw [WP.spec_ok]
      refine ⟨(m3, i3), rfl, hi3, le_trans hI (le_trans h1 (le_trans h3 h5)), le_trans h1 (le_trans h3 h5), fun h k hk => ?_⟩
      have : a.val[i.val] = x := by rw [hx]
      rw [this]; show IdxCore.g3 x k ≤ m3.val
      have e0 : IdxCore.g3 x 0 = x0.val := hx0.symm
      have e1 : IdxCore.g3 x 1 = x1.val := hx1.symm
      have e2 : IdxCore.g3 x 2 = x2.val := hx2.symm
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [e0]; omega
      · rw [e1]; omega
      · rw [e2]; omega)
    (by
      rintro ⟨mm, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_max3_loop.body
      have hi' : ¬ i < Slice.len a := by scalar_tac
      rw [if_neg hi', WP.spec_ok])
    (m, 0#usize) (le_refl _)
  apply WP.spec_mono this
  rintro r ⟨hm, -, hP⟩
  refine ⟨hm, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  exact hP j (by simp) hj hj

@[step] theorem max3_step (a : Slice (Array U32 3#usize)) (m : U32) :
    setupcore.sc_max3 a m ⦃ r => m.val ≤ r.val ∧
      ∀ x ∈ a.val, ∀ j, j < 3 → IdxCore.g3 x j ≤ r.val ⦄ := max3_spec a m

/-! ### The width -/

/-- What a `true` answer of `sc_width` guarantees. -/
structure WidthOK (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (nf6 : Slice (Array U32 2#usize)) (nf7 : Slice (Array U32 3#usize))
    (refl cn : Slice U32) (n W : Nat) : Prop where
  i1 : ∀ a ∈ nf1.val, ∀ j, j < 2 → IdxCore.g2 a j < W
  i2 : ∀ a ∈ nf2.val, ∀ j, j < 3 → IdxCore.g3 a j < W
  i3 : ∀ a ∈ nf3.val, ∀ j, j < 3 → IdxCore.g3 a j < W
  i4 : ∀ a ∈ nf4.val, ∀ j, j < 3 → IdxCore.g3 a j < W
  i5 : ∀ x ∈ nf5.val, x.val < W
  i6 : ∀ a ∈ nf6.val, ∀ j, j < 2 → IdxCore.g2 a j < W
  i7 : ∀ a ∈ nf7.val, ∀ j, j < 3 → IdxCore.g3 a j < W
  ir : ∀ x ∈ refl.val, x.val < W
  ic : ∀ x ∈ cn.val, x.val < W
  hn : n ≤ W
  hW : 2 ≤ W
  kw : 3 * W + 3 ≤ U32.max
  c1 : 2 * nf1.val.length ≤ U32.max
  c234 : 2 * (nf2.val.length + nf3.val.length + nf4.val.length) ≤ U32.max
  c7 : nf7.val.length ≤ U32.max
  hNN : W * W + 1 ≤ Usize.max
  h6c : nf6.val.length + W < Usize.max
  hrc : refl.val.length * W ≤ Usize.max

theorem width_spec (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (nf6 : Slice (Array U32 2#usize)) (nf7 : Slice (Array U32 3#usize))
    (refl cn : Slice U32) (n : Usize) :
    setupcore.sc_width nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n ⦃ r =>
      r.1 = true → WidthOK nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n.val r.2.val ⦄ := by
  unfold setupcore.sc_width
  step*
  have hi1 : i1.val = m8.val := by rw [i1_post]; simp
  apply WP.spec_bind (Pₘ := fun w1 : Usize => w1.val = max n.val w.val)
  · split
    · rw [WP.spec_ok]; scalar_tac
    · rw [WP.spec_ok]; scalar_tac
  rintro w1 hw1
  step*
  rename_i a9 a8 a7 a6 a5 a4 a3 a2 a1 a0
  intro _
  have hi : i.val = m8.val := by rw [i_post]; simp
  have hm8 : m8.val < 1431655764 := by scalar_tac
  have hlt : m8.val < w1.val := by omega
  have hw8 : w1.val ≤ 1431655764 := by scalar_tac
  have l1 : nf1.val.length ≤ 2147483647 := by scalar_tac
  have l2 : nf2.val.length ≤ 2147483647 := by scalar_tac
  have l3 : nf3.val.length ≤ 2147483647 - nf2.val.length := by scalar_tac
  have l4 : nf4.val.length ≤ 2147483647 - nf2.val.length - nf3.val.length := by scalar_tac
  have l7 : nf7.val.length ≤ 2147483647 := by scalar_tac
  have hw0 : 0 < w1.val := by omega
  have hNN : w1.val * w1.val ≤ Usize.max - 1 := by
    have : w1.val ≤ (Usize.max - 1) / w1.val := by scalar_tac
    exact (Nat.le_div_iff_mul_le hw0).mp this
  have h6c : nf6.val.length < Usize.max - w1.val := by scalar_tac
  have hrc : refl.val.length * w1.val ≤ Usize.max := by
    have : refl.val.length ≤ Usize.max / w1.val := by scalar_tac
    exact (Nat.le_div_iff_mul_le hw0).mp this
  have hU : U32.max = 4294967295 := by scalar_tac
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hrc⟩
  · intro a ha j hj
    have := m_post1 a ha
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
  · intro a ha j hj; have := m1_post1 a ha j hj; omega
  · intro a ha j hj; have := m2_post1 a ha j hj; omega
  · intro a ha j hj; have := m3_post1 a ha j hj; omega
  · intro x hx; have := m4_post1 x hx; omega
  · intro a ha j hj
    have := m5_post1 a ha
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
  · intro a ha j hj; have := m6_post1 a ha j hj; omega
  · intro x hx; have := m7_post1 x hx; omega
  · intro x hx; have := m8_post1 x hx; omega

/-! ### The context list: each id once -/

/-- `y` is (the value of) an entry of `cs`. -/
def Mem (cs : List U32) (y : Nat) : Prop := ∃ c ∈ cs, c.val = y

/-- The marks `sv` record exactly the entries of `cs`, which are distinct
and below `W`. -/
structure DInv (W : Nat) (cs sv : List U32) : Prop where
  len : sv.length = W
  seen : ∀ y, y < W → (sv.getD y 0#u32 ≠ 0#u32 ↔ Mem cs y)
  nd : (cs.map (·.val)).Nodup
  lt : ∀ c ∈ cs, c.val < W

theorem len_lt {W : Nat} {cs sv : List U32} {x : Nat} (h : DInv W cs sv) (hx : x < W)
    (hn : ¬ Mem cs x) : cs.length < W := by
  have hsub : (cs.map (·.val)).toFinset ⊆ (Finset.range W).erase x := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun e => hn ⟨c, hc, e⟩, h.lt c hc⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.nd, Finset.card_erase_of_mem (by simp; omega),
    Finset.card_range] at hc
  simp at hc; omega

theorem getD_set (l : List U32) (i y : Nat) (v : U32) :
    (l.set i v).getD y 0#u32 = if i = y ∧ i < l.length then v else l.getD y 0#u32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = y
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2, List.getElem?_eq_none (by omega : l.length ≤ i)]
  · simp [h1]

theorem add_spec (W : Nat) (cs : alloc.vec.Vec U32) (seen : Slice U32) (x : U32)
    (hI : DInv W cs.val seen.val) (hx : x.val < W) :
    setupcore.sc_add cs seen x ⦃ r => DInv W r.1.val r.2.val ∧
      ∀ y, Mem r.1.val y ↔ Mem cs.val y ∨ y = x.val ⦄ := by
  unfold setupcore.sc_add
  have hlen := hI.len
  apply WP.spec_bind (NfCore.cast_us x); rintro i hi
  apply WP.spec_bind (Slice.index_usize_spec seen i (by rw [hi]; simp; omega)); rintro v hv
  have hgv : seen.val.getD x.val 0#u32 = v := by
    rw [hv, List.getD_eq_getElem _ _ (by omega)]; simp only [hi]
  split
  · rename_i h0
    have hn : ¬ Mem cs.val x.val := by
      rw [← hI.seen x.val hx, hgv, h0]; simp
    apply WP.spec_bind (Slice.update_spec seen i 1#u32 (by rw [hi]; simp; omega)); rintro s1 hs1
    have hW : W ≤ Usize.max := by rw [← hlen]; exact Slice.length_ineq seen
    apply WP.spec_bind (alloc.vec.Vec.push_spec cs x (by have := len_lt hI hx hn; omega))
    rintro c1 hc1
    rw [WP.spec_ok]
    have hs1v : s1.val = seen.val.set x.val 1#u32 := by rw [hs1, Slice.set_val_eq, hi]
    have hmem : ∀ y, Mem c1.val y ↔ Mem cs.val y ∨ y = x.val := by
      intro y; rw [hc1]; simp only [Mem, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨c, hc | rfl, rfl⟩
        · exact Or.inl ⟨c, hc, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨c, hc, rfl⟩ | rfl)
        · exact ⟨c, Or.inl hc, rfl⟩
        · exact ⟨x, Or.inr rfl, rfl⟩
    refine ⟨⟨by rw [hs1v]; simp [hlen], fun y hy => ?_, ?_, ?_⟩, hmem⟩
    · rw [hmem, hs1v, getD_set, ← hI.seen y hy]
      by_cases hxy : x.val = y
      · subst hxy; simp [hlen, hx]
      · simp [hxy, Ne.symm hxy]
    · rw [hc1, List.map_append, List.nodup_append]
      refine ⟨hI.nd, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      intro e; apply hn
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact ⟨c, hc, e⟩
    · intro c hc; rw [hc1] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hI.lt c hc
      · simp at hc; subst hc; exact hx
  · rename_i h0
    rw [WP.spec_ok]
    refine ⟨hI, fun y => ⟨Or.inl, ?_⟩⟩
    rintro (h | rfl)
    · exact h
    · exact (hI.seen x.val hx).mp (by rw [hgv]; exact h0)

theorem add_all_spec (W : Nat) (cs : alloc.vec.Vec U32) (seen : Slice U32) (a : Slice U32)
    (hI : DInv W cs.val seen.val) (ha : ∀ x ∈ a.val, x.val < W) :
    setupcore.sc_add_all cs seen a ⦃ r => DInv W r.1.val r.2.val ∧
      ∀ y, Mem r.1.val y ↔ Mem cs.val y ∨ ∃ x ∈ a.val, x.val = y ⦄ := by
  unfold setupcore.sc_add_all setupcore.sc_add_all_loop
  have := foreach_spec a.val.length (fun x : alloc.vec.Vec U32 × Slice U32 × Usize => x.2.2.val)
    (fun x => (x.1, x.2.1))
    (fun x => setupcore.sc_add_all_loop.body a x.1 x.2.1 x.2.2)
    (fun s => DInv W s.1.val s.2.val ∧ ∀ y, Mem s.1.val y → Mem cs.val y ∨ ∃ x ∈ a.val, x.val = y)
    (fun s s' => ∀ y, Mem s.1.val y → Mem s'.1.val y)
    (fun j s => ∀ h : j < a.val.length, Mem s.1.val (a.val[j]'h).val)
    (fun _ _ h => h) (fun _ _ _ h1 h2 y hy => h2 y (h1 y hy))
    (fun j s s' h hp hj => h _ (hp hj))
    (by
      rintro ⟨c, sn, i⟩ ⟨hD, hM⟩ hi
      simp only at hD hM hi ⊢
      unfold setupcore.sc_add_all_loop.body
      have hi' : i < Slice.len a := by scalar_tac
      rw [if_pos hi']
      apply WP.spec_bind (Slice.index_usize_spec a i (by scalar_tac)); rintro x hx
      have hxm : x ∈ a.val := by rw [hx]; exact List.getElem_mem _
      apply WP.spec_bind (add_spec W c sn x hD (ha x hxm)); rintro ⟨c1, s1⟩ ⟨hD1, hM1⟩
      apply WP.spec_bind (incr_spec i (n := a.val.length) (slice_len_le a) hi); rintro i3 hi3
      rw [WP.spec_ok]
      refine ⟨(c1, s1, i3), rfl, hi3, ⟨hD1, fun y hy => ?_⟩, fun y hy => (hM1 y).mpr (Or.inl hy),
        fun h => ?_⟩
      · rcases (hM1 y).mp hy with h | rfl
        · exact hM y h
        · exact Or.inr ⟨x, hxm, rfl⟩
      · have : a.val[i.val] = x := by rw [hx]
        rw [this]; exact (hM1 _).mpr (Or.inr rfl))
    (by
      rintro ⟨c, sn, i⟩ hI hi
      simp only at hI hi ⊢
      unfold setupcore.sc_add_all_loop.body
      have hi' : ¬ i < Slice.len a := by scalar_tac
      rw [if_neg hi', WP.spec_ok])
    (cs, seen, 0#usize) ⟨hI, fun y hy => Or.inl hy⟩
  apply WP.spec_mono this
  rintro r ⟨⟨hD, hM⟩, hQ, hP⟩
  refine ⟨hD, fun y => ⟨hM y, ?_⟩⟩
  rintro (h | ⟨x, hx, rfl⟩)
  · exact hQ y h
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hP j (by simp) hj hj

/-- The NF3 filler of a row. -/
abbrev fl (t : Array U32 3#usize) : Nat := IdxCore.g3 t 2

theorem add_fillers_spec (W : Nat) (cs : alloc.vec.Vec U32) (seen : Slice U32)
    (a : Slice (Array U32 3#usize))
    (hI : DInv W cs.val seen.val) (ha : ∀ t ∈ a.val, fl t < W) :
    setupcore.sc_add_fillers cs seen a ⦃ r => r.1 = true → DInv W r.2.1.val r.2.2.val ∧
      (∀ y, Mem r.2.1.val y ↔ Mem cs.val y ∨ ∃ t ∈ a.val, fl t = y) ∧
      ∀ t ∈ a.val, fl t ≠ 1 ⦄ := by
  unfold setupcore.sc_add_fillers setupcore.sc_add_fillers_loop
  apply loop.spec_decr_nat (fun x : alloc.vec.Vec U32 × Slice U32 × Usize => a.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ a.val.length ∧ DInv W x.1.val x.2.1.val ∧
      (∀ y, Mem x.1.val y ↔ Mem cs.val y ∨ ∃ j, ∃ h : j < a.val.length, j < x.2.2.val ∧ fl (a.val[j]'h) = y) ∧
      ∀ j, ∀ h : j < a.val.length, j < x.2.2.val → fl (a.val[j]'h) ≠ 1)
  · rintro ⟨c, sn, i⟩ ⟨hle, hD, hM, hB⟩
    simp only at hle hD hM hB ⊢
    unfold setupcore.sc_add_fillers_loop.body
    by_cases hi : i.val < a.val.length
    · have hi' : i < Slice.len a := by scalar_tac
      rw [if_pos hi']
      apply WP.spec_bind (Slice.index_usize_spec a i (by scalar_tac)); rintro t ht
      have htm : t ∈ a.val := by rw [ht]; exact List.getElem_mem _
      apply WP.spec_bind (IdxCore.a3_get t 2#usize (by decide)); rintro f hf
      have hff : f.val = fl t := hf
      split
      · rw [WP.spec_ok]; simp
      · rename_i hne
        have hf1 : fl t ≠ 1 := by
          intro e; apply hne
          have : f.val = (setupcore.SC_BOTTOM).val := by rw [hff, e]; unfold setupcore.SC_BOTTOM; rfl
          exact UScalar.eq_of_val_eq this
        apply WP.spec_bind (add_spec W c sn f hD (by rw [hff]; exact ha t htm))
        rintro ⟨c1, s1⟩ ⟨hD1, hM1⟩
        apply WP.spec_bind (incr_spec i (n := a.val.length) (slice_len_le a) hi); rintro i3 hi3
        rw [WP.spec_ok]
        simp only
        have hti : a.val[i.val] = t := by first | (subst ht; rfl) | (rw [ht]; rfl) | (cases ht; rfl) | (simp only [ht]; exact List.getElem_congr_idx rfl)
        refine ⟨⟨by omega, hD1, fun y => ?_, fun j hj hj' => ?_⟩, by omega⟩
        · rw [hM1, hM]
          constructor
          · rintro ((h | ⟨j, hj, hj', e⟩) | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨j, hj, by omega, e⟩
            · exact Or.inr ⟨i.val, hi, by omega, by rw [hff]; exact congrArg fl hti⟩
          · rintro (h | ⟨j, hj, hj', e⟩)
            · exact Or.inl (Or.inl h)
            · by_cases hji : j < i.val
              · exact Or.inl (Or.inr ⟨j, hj, hji, e⟩)
              · have : j = i.val := by omega
                subst this
                right; rw [← e, hff]; exact congrArg fl hti
        · by_cases hji : j < i.val
          · exact hB j hj hji
          · have : j = i.val := by omega
            subst this
            intro e; exact hf1 ((congrArg fl hti).symm.trans e)
    · have hi' : ¬ i < Slice.len a := by scalar_tac
      rw [if_neg hi', WP.spec_ok]
      intro _
      simp only
      have hia : i.val = a.val.length := by omega
      refine ⟨hD, fun y => ?_, fun t ht => ?_⟩
      · rw [hM]
        constructor
        · rintro (h | ⟨j, hj, -, e⟩)
          · exact Or.inl h
          · exact Or.inr ⟨_, List.getElem_mem hj, e⟩
        · rintro (h | ⟨t, ht, e⟩)
          · exact Or.inl h
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
            exact Or.inr ⟨j, hj, by omega, e⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
        exact hB j hj (by omega)
  · refine ⟨by simp, hI, fun y => ⟨Or.inl, ?_⟩, fun j _ h => absurd h (by simp)⟩
    rintro (h | ⟨j, _, h, _⟩)
    · exact h
    · exact absurd h (by simp)

theorem szeros_spec (n : Usize) :
    setupcore.sc_zeros n ⦃ v => v.val = List.replicate n.val 0#u32 ⦄ := by
  unfold setupcore.sc_zeros setupcore.sc_zeros_loop
  apply loop.spec_decr_nat (fun v : alloc.vec.Vec U32 => n.val - v.val.length)
    (fun v => v.val = List.replicate v.val.length 0#u32 ∧ v.val.length ≤ n.val)
  · intro v ⟨hv, hle⟩
    have hmx : n.val ≤ Usize.max := by clear hv; scalar_tac
    unfold setupcore.sc_zeros_loop.body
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

/-! ### `sc_setup` -/

/-- What a `true` answer of `sc_setup` guarantees. -/
structure SetupOK (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (nf6 : Slice (Array U32 2#usize)) (nf7 : Slice (Array U32 3#usize))
    (refl cn : Slice U32) (n W : Nat) (cs : List U32) : Prop where
  w : WidthOK nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n W
  mem : ∀ y, Mem cs y ↔ Mem cn.val y ∨ y = TOP ∨ ∃ t ∈ nf3.val, fl t = y
  nb : ∀ t ∈ nf3.val, fl t ≠ BOT
  lt : ∀ c ∈ cs, c.val < W
  nd : (cs.map (·.val)).Nodup

theorem setup_spec (nf1 : Slice (Array U32 2#usize)) (nf2 nf3 nf4 : Slice (Array U32 3#usize))
    (nf5 : Slice U32) (nf6 : Slice (Array U32 2#usize)) (nf7 : Slice (Array U32 3#usize))
    (refl cn : Slice U32) (n : Usize) :
    setupcore.sc_setup nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n ⦃ r =>
      r.1 = true → SetupOK nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n.val r.2.1.val r.2.2.val ⦄ := by
  unfold setupcore.sc_setup
  apply WP.spec_bind (width_spec nf1 nf2 nf3 nf4 nf5 nf6 nf7 refl cn n)
  rintro ⟨ok1, w⟩ hw
  dsimp only at hw ⊢
  cases ok1
  · refine (WP.spec_ok _).mpr ?_; simp
  · 
    have hW := hw rfl
    apply WP.spec_bind (szeros_spec w); rintro seen hseen
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    have hD0 : DInv w.val (alloc.vec.Vec.new U32).val seen.slice.val := by
      have hsv : seen.slice.val = List.replicate w.val 0#u32 := hseen
      refine ⟨by rw [hsv]; simp, fun y hy => ?_, by simp, by simp⟩
      rw [hsv]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hy, Mem]
    apply WP.spec_bind (add_all_spec w.val _ seen.slice cn hD0 hW.ic)
    rintro ⟨c1, s1⟩ ⟨hD1, hM1⟩
    simp only at hD1 hM1 ⊢
    apply WP.spec_bind (add_spec w.val c1 s1 setupcore.SC_TOP hD1
      (by have := hW.hW; unfold setupcore.SC_TOP; simp; omega))
    rintro ⟨c2, s2⟩ ⟨hD2, hM2⟩
    simp only at hD2 hM2 ⊢
    apply WP.spec_bind (add_fillers_spec w.val c2 s2 nf3 hD2 (fun t ht => hW.i3 t ht 2 (by omega)))
    rintro ⟨ok2, c3, s3⟩ h3
    refine (WP.spec_ok _).mpr ?_
    intro hok2
    obtain ⟨hD3, hM3, hB3⟩ := h3 hok2
    have htop : (setupcore.SC_TOP).val = TOP := by unfold setupcore.SC_TOP; rfl
    refine ⟨hW, fun y => ?_, hB3, hD3.lt, hD3.nd⟩
    rw [hM3, hM2, hM1, htop]
    have e0 : ¬ Mem (alloc.vec.Vec.new U32).val y := by
      rintro ⟨c, hc, -⟩; simp at hc
    unfold Mem at e0 ⊢
    simp only [e0, false_or, or_assoc]

/-! ### The seeding hypotheses of `route_exact`, discharged -/

/-- `sc_setup` on the vectors of `nf_all`, as the Rust calls it in `to_nf`. -/
abbrev setupOf (o : nfcore.nfcore.NfOut) (n : Usize) :=
  setupcore.sc_setup (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) (dr o.nf6)
    (dr o.nf7) (dr o.refl) (dr o.cn) n

theorem routeHyp_of (o : nfcore.nfcore.NfOut) (n W : Nat) (cs : alloc.vec.Vec U32)
    (h : SetupOK (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) (dr o.nf6)
      (dr o.nf7) (dr o.refl) (dr o.cn) n W cs.val) :
    RouteHyp o W (dr cs) := by
  have hw := h.w
  have kw := hw.kw
  have hU : U32.max ≤ Usize.max := by scalar_tac
  have hU' : U32.max = 4294967295 := by scalar_tac
  have c1 := hw.c1
  have c234 := hw.c234
  have c7 := hw.c7
  have hcsv : (dr cs).val = cs.val := IdxCore.dv _
  refine ⟨⟨hw.i1, hw.i2, hw.i3, hw.i4, hw.i5, kw, by omega, c234, c1, by omega, by omega⟩,
    ⟨hw.i7, by omega, by simpa using c7⟩, ?_, ?_, hw.hW, hw.hNN, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ (dr o.nf6).val := by simpa using ha
    exact ⟨hw.i6 a ha' 0 (by omega), hw.i6 a ha' 1 (by omega)⟩
  · intro y hy; exact hw.ir y (by simpa using hy)
  · simpa using hw.h6c
  · simpa using hw.hrc
  · intro x hx; rw [hcsv] at hx; exact h.lt x hx
  · intro s r f hc
    obtain ⟨a, ha, -, -, rfl⟩ := (m3 o s r f).mp hc
    refine ⟨?_, h.nb a ha⟩
    obtain ⟨c, hc, e⟩ := (h.mem (IdxCore.g3 a 2)).mpr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
    exact ⟨c, by rw [hcsv]; exact hc, e⟩
  · obtain ⟨c, hc, e⟩ := (h.mem TOP).mpr (Or.inr (Or.inl rfl))
    exact ⟨c, by rw [hcsv]; exact hc, e⟩

/-- **The bare EL route from the interned clause rows to the published rows,
with the width and the context list computed by the proved `sc_setup`**:
`nf_all` returns; when it answers with no residual clause, `sc_setup` on its
vectors returns; when that answers `true` with width `w` and context list
`cs`, then for store trait impls meeting `LabelsOK w`/`LinksOK w`, `rest`
returns, and for every source concept `a` among the concept names `cn` of
`nf_all` the row `nf_row` of `a`'s label contains `b` or `⊥` exactly when
the source clauses entail `a ⊑ b` (every source concept `b ≠ a`), and
`nf_flag` on the label of `⊤` answers exactly when the source clauses have
no model. No seeding hypothesis is left. -/
theorem route_setup_exact {L K S : Type} (inst : nfcore.nfcore.NfAux S) (A : List Nat → Nat)
    (hA : NfCore.AuxOK inst A) (hAi : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p)
    (atoms : Slice NfCore.At) (cls : Slice NfCore.Cr)
    (hcls : ∀ c ∈ cls.val, NfCore.cb c 0 ≤ NfCore.cb c 1 ∧ NfCore.cb c 1 ≤ NfCore.cb c 2 ∧
      NfCore.cb c 2 ≤ atoms.val.length)
    (hcap : cls.val.length * (4 * atoms.val.length + 9) ≤ Usize.max)
    (hN : ∀ k < cls.val.length, ∀ it, classifyClause (NfCore.readK atoms.val cls.val k) = some it →
      ∀ c ∈ itemConcepts it, NfCore.Named A c)
    (width : Usize) (out : nfcore.nfcore.NfOut) (hout : NfCore.tot out = 0) (s : S) :
    WP.spec (nfcore.nfcore.nf_all inst atoms cls width out s) fun r =>
      r.1 = true → r.2.1.res.val = [] → ∀ (n : Usize),
      WP.spec (setupOf r.2.1 n) fun q => q.1 = true →
      ∀ {IL : elcore.elcore.CoreLabels L} {IK : elcore.elcore.CoreLinks K}
        {sub : L → Nat → Nat → Prop} {queue : L → List Item}
        {edge : K → Nat → Nat → Nat → Prop} {prop : K → Nat → Nat → Nat → Prop},
        LabelsOK q.2.1.val IL sub queue → LinksOK q.2.1.val IK edge prop →
        ∀ (seen : Slice U32), seen.length = q.2.1.val → ∀ (stack outb : alloc.vec.Vec U32) (l : L) (k : K),
        (∀ a b, ¬ sub l a b) → (∀ a r b, ¬ edge k a r b) → (∀ a r b, ¬ prop k a r b) →
        queue l = [] →
        WP.spec (rest IL IK r.2.1 q.2.1 seen stack outb l k (dr q.2.2)) fun p =>
          (∀ (cid : U32) (sl : Slice U32), NfCore.Named A cid.val → Mem r.2.1.cn.val cid.val →
            ELCore.Lists sl.val (sub p.1 cid.val) →
            WP.spec (nfcore.nfcore.nf_row sl cid (alloc.vec.Vec.new U32)) fun row =>
              ∀ b, NfCore.Named A b → b ≠ cid.val →
                ((∃ d ∈ row.val, d.val = b) ∨ (∃ d ∈ row.val, d.val = BOT) ↔
                  Entails (NfCore.srcOf atoms.val cls.val) cid.val b)) ∧
          (∀ (sl : Slice U32), ELCore.Lists sl.val (sub p.1 TOP) →
            WP.spec (nfcore.nfcore.nf_flag sl) fun f =>
              (f = true ↔ ∀ (D : Type) [Nonempty D] (M : TModel D),
                (∀ c ∈ NfCore.srcOf atoms.val cls.val, valid M c) → False)) := by
  apply WP.spec_mono (route_exact (L := L) (K := K) inst A hA hAi hA2 atoms cls hcls hcap hN width out hout s)
  rintro ⟨b, o, s'⟩ hx hb hres n
  apply WP.spec_mono (setup_spec (dr o.nf1) (dr o.nf2) (dr o.nf3) (dr o.nf4) (dr o.nf5) (dr o.nf6)
    (dr o.nf7) (dr o.refl) (dr o.cn) n)
  rintro ⟨ok, W, cs⟩ hq hok IL IK sub queue edge prop hL hK seen hseen stack outb l k hs he hp hqu
  have hS := hq hok
  have hR := routeHyp_of o n.val W.val cs hS
  apply WP.spec_mono (hx hb hres W (dr cs) hR hL hK seen hseen stack outb l k hs he hp hqu)
  rintro p ⟨hrow, hflag⟩
  refine ⟨fun cid sl hna hcn hsl => hrow cid sl hna ?_ hsl, hflag⟩
  have hcsv : (dr cs).val = cs.val := IdxCore.dv _
  obtain ⟨c, hc, e⟩ := (hS.mem cid.val).mpr (Or.inl (by simpa [Mem] using hcn))
  exact ⟨c, by rw [hcsv]; exact hc, e⟩

end Join
