import FlatCore.Sparse

/-!
# Seeding and emitting in `sparsecore.rs`

`seed_spec`: `sh_seed` pushes exactly the subjects of the existential edges
with the given role, a filler marked in `fill` and (when `fresh`) a subject
not marked in `t`. `emit_spec`: `sh_emit` appends exactly the pairs
`(x, head)` with `x` marked in `common` and not in `reach`.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical

/-- The values of a list of pairs. -/
def vals2 (l : List (U32 × U32)) : List (Nat × Nat) := l.map fun p => (p.1.val, p.2.val)

/-- The seed condition of `sh_seed` on one edge. -/
def SeedC (role : Nat) (fill t : Slice Bool) (fresh : Bool) (e : sparsecore.SparseExistential) : Prop :=
  e.role.val = role ∧ bm fill e.filler.val ∧ ¬ (fresh = true ∧ bm t e.sub.val)

theorem push1_spec (stack : alloc.vec.Vec U32) (sp : Usize) (x : U32)
    (hsp : sp.val ≤ stack.length) (hmax : sp.val + 1 ≤ Usize.max) :
    WP.spec (do let st ← flat_buf_put stack sp x; let sp2 ← sp + 1#usize; ok (st, sp2)) fun r =>
      r.2.val = sp.val + 1 ∧ r.2.val ≤ r.1.length ∧
      vals (r.1.val.take r.2.val) = vals (stack.val.take sp.val) ++ [x.val] := by
  apply WP.spec_bind (buf_put_spec stack sp x hsp (by omega))
  rintro st ⟨h1, h2, -⟩
  apply WP.spec_bind (Usize.add_spec (x := sp) (y := 1#usize) (by simp; omega))
  rintro sp2 hsp2
  replace hsp2 : sp2.val = sp.val + 1 := by simpa using hsp2
  rw [WP.spec_ok]
  simp only
  refine ⟨hsp2, by omega, ?_⟩
  rw [hsp2, h1, vals_append]; rfl

theorem seed_loop_spec (ex : Slice sparsecore.SparseExistential) (role : U32)
    (fill t : Slice Bool) (fresh : Bool) (stack : alloc.vec.Vec U32) (i sp : Usize)
    (hex : ∀ e ∈ ex.val, e.filler.val < fill.length ∧ e.sub.val < t.length)
    (hi : i.val ≤ ex.length) (hspi : sp.val ≤ i.val) (hsp : sp.val ≤ stack.length)
    (hmem : ∀ w, w ∈ vals (stack.val.take sp.val) ↔
      ∃ k, ∃ h : k < ex.val.length, k < i.val ∧ SeedC role.val fill t fresh ex.val[k] ∧
        ex.val[k].sub.val = w) :
    WP.spec (sparsecore.sh_seed_loop ex role fill t fresh stack i sp) fun r =>
      r.1.val ≤ r.2.length ∧ r.1.val ≤ ex.length ∧
      ∀ w, w ∈ vals (r.2.val.take r.1.val) ↔
        ∃ e ∈ ex.val, SeedC role.val fill t fresh e ∧ e.sub.val = w := by
  unfold sparsecore.sh_seed_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize × Usize => ex.length - p.2.1.val)
    (fun p => p.2.1.val ≤ ex.length ∧ p.2.2.val ≤ p.2.1.val ∧ p.2.2.val ≤ p.1.length ∧
      ∀ w, w ∈ vals (p.1.val.take p.2.2.val) ↔
        ∃ k, ∃ h : k < ex.val.length, k < p.2.1.val ∧ SeedC role.val fill t fresh ex.val[k] ∧
          ex.val[k].sub.val = w)
  · rintro ⟨st, j, q⟩ ⟨hj, hqj, hq, hm⟩
    simp only at hj hqj hq hm ⊢
    unfold sparsecore.sh_seed_loop.body
    by_cases hlt : j < Slice.len ex
    · have hlt' : j.val < ex.length := by
        have : j.val < (Slice.len ex).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec ex j hlt')
      rintro e he
      have hemem : e ∈ ex.val := by rw [he]; exact List.getElem_mem _
      have ⟨hef, hes⟩ := hex e hemem
      have hmaxq : q.val + 1 ≤ Usize.max := by
        have h1 := Slice.length_ineq ex; have h2 : j.val < ex.val.length := hlt'; omega
      -- the inner block: push `e.sub` exactly when `SeedC` holds
      have hinner : WP.spec
          (if e.role = role then do
              let i2 ← lift (UScalar.cast .Usize e.filler)
              let b ← Slice.index_usize fill i2
              if b then
                if fresh then do
                  let i3 ← lift (UScalar.cast .Usize e.sub)
                  let b1 ← Slice.index_usize t i3
                  if b1 then ok (st, q)
                  else do
                    let stack2 ← flat_buf_put st q e.sub
                    let sp2 ← q + 1#usize
                    ok (stack2, sp2)
                else do
                  let stack2 ← flat_buf_put st q e.sub
                  let sp2 ← q + 1#usize
                  ok (stack2, sp2)
              else ok (st, q)
            else ok (st, q)) fun r =>
          r.2.val ≤ q.val + 1 ∧ r.2.val ≤ r.1.length ∧
          vals (r.1.val.take r.2.val) = vals (st.val.take q.val) ++
            (if SeedC role.val fill t fresh e then [e.sub.val] else []) := by
        by_cases hr : e.role = role
        · rw [if_pos hr]
          apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize e.filler (idx_max fill hef))
          rintro i2 hi2
          have hi2l : i2.val < fill.length := by rw [hi2]; exact hef
          apply WP.spec_bind (Slice.index_usize_spec fill i2 hi2l)
          rintro b hb
          by_cases hbt : b = true
          · have hbm : bm fill e.filler.val := by
              rw [← hi2]; exact (bm_iff_get fill _ hi2l).mpr (hb ▸ hbt)
            rw [if_pos hbt]
            by_cases hfr : fresh = true
            · rw [if_pos hfr]
              apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize e.sub (idx_max t hes))
              rintro i3 hi3
              have hi3l : i3.val < t.length := by rw [hi3]; exact hes
              apply WP.spec_bind (Slice.index_usize_spec t i3 hi3l)
              rintro b1 hb1
              by_cases hb1t : b1 = true
              · have htm : bm t e.sub.val := by
                  rw [← hi3]; exact (bm_iff_get t _ hi3l).mpr (hb1 ▸ hb1t)
                rw [if_pos hb1t, WP.spec_ok]
                have : ¬ SeedC role.val fill t fresh e := fun h => h.2.2 ⟨hfr, htm⟩
                simp [this]; omega
              · have htm : ¬ bm t e.sub.val := by
                  rw [← hi3, bm_iff_get t _ hi3l, ← hb1]; exact hb1t
                rw [if_neg hb1t]
                apply WP.spec_mono (push1_spec st q e.sub hq hmaxq)
                rintro r ⟨h1, h2, h3⟩
                have : SeedC role.val fill t fresh e :=
                  ⟨by rw [hr], hbm, fun h => htm h.2⟩
                simp only [this, if_true]; exact ⟨by omega, h2, h3⟩
            · rw [if_neg hfr]
              apply WP.spec_mono (push1_spec st q e.sub hq hmaxq)
              rintro r ⟨h1, h2, h3⟩
              have : SeedC role.val fill t fresh e := ⟨by rw [hr], hbm, fun h => hfr h.1⟩
              simp only [this, if_true]; exact ⟨by omega, h2, h3⟩
          · have hbm : ¬ bm fill e.filler.val := by
              rw [← hi2, bm_iff_get fill _ hi2l, ← hb]; exact hbt
            rw [if_neg hbt, WP.spec_ok]
            have : ¬ SeedC role.val fill t fresh e := fun h => hbm h.2.1
            simp [this]; omega
        · rw [if_neg hr, WP.spec_ok]
          have : ¬ SeedC role.val fill t fresh e := fun h => hr (UScalar.eq_of_val_eq h.1)
          simp [this]; omega
      apply WP.spec_bind hinner
      rintro ⟨st1, q1⟩ ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
        have h1 := Slice.length_ineq ex; have h2 : j.val < ex.val.length := hlt'; simp; omega))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by omega, h2, ?_⟩, by omega⟩
      · intro w
        rw [h3, List.mem_append, hm]
        constructor
        · rintro (⟨k, hk, hkj, hc, hw⟩ | hw)
          · exact ⟨k, hk, by omega, hc, hw⟩
          · split at hw
            · simp at hw; subst hw
              exact ⟨j.val, by simpa [Slice.length] using hlt', by omega, by rw [← he]; assumption,
                by rw [← he]⟩
            · simp at hw
        · rintro ⟨k, hk, hkj, hc, hw⟩
          by_cases hkj' : k = j.val
          · subst hkj'
            right
            rw [← he] at hc hw
            simp [hc, hw]
          · exact Or.inl ⟨k, hk, by omega, hc, hw⟩
    · have hge : ¬ j.val < ex.length := by
        intro h; apply hlt
        show j.val < (Slice.len ex).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hq, by simp only; omega, fun w => ?_⟩
      rw [hm]
      constructor
      · rintro ⟨k, hk, -, hc, hw⟩; exact ⟨_, List.getElem_mem hk, hc, hw⟩
      · rintro ⟨e, he, hc, hw⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        exact ⟨k, hk, by simp [Slice.length] at hge; omega, hc, hw⟩
  · exact ⟨hi, hspi, hsp, hmem⟩

/-- **Seeding.** -/
theorem seed_spec (ex : Slice sparsecore.SparseExistential) (role : U32)
    (fill t : Slice Bool) (fresh : Bool) (stack : alloc.vec.Vec U32)
    (hex : ∀ e ∈ ex.val, e.filler.val < fill.length ∧ e.sub.val < t.length) :
    WP.spec (sparsecore.sh_seed ex role fill t fresh stack) fun r =>
      r.1.val ≤ r.2.length ∧ r.1.val ≤ ex.length ∧
      ∀ w, w ∈ vals (r.2.val.take r.1.val) ↔
        ∃ e ∈ ex.val, SeedC role.val fill t fresh e ∧ e.sub.val = w := by
  unfold sparsecore.sh_seed
  exact seed_loop_spec ex role fill t fresh stack 0#usize 0#usize hex (by simp) (by simp)
    (by simp) (fun w => by simp)

theorem emit_loop_spec (common reach : Slice Bool) (head : U32)
    (adds : alloc.vec.Vec (U32 × U32)) (x : Usize) (hx : x.val ≤ common.length)
    (hlen : reach.length = common.length) (hn : common.length ≤ U32.max + 1)
    (hcap : adds.length + (common.length - x.val) ≤ Usize.max) :
    WP.spec (sparsecore.sh_emit_loop common reach head adds x) fun r =>
      r.length ≤ adds.length + (common.length - x.val) ∧
      ∀ p, p ∈ vals2 r.val ↔ p ∈ vals2 adds.val ∨
        (x.val ≤ p.1 ∧ p.2 = head.val ∧ bm common p.1 ∧ ¬ bm reach p.1) := by
  unfold sparsecore.sh_emit_loop
  apply loop.spec_decr_nat
    (fun p : alloc.vec.Vec (U32 × U32) × Usize => common.length - p.2.val)
    (fun p => x.val ≤ p.2.val ∧ p.2.val ≤ common.length ∧
      p.1.length + (common.length - p.2.val) ≤ adds.length + (common.length - x.val) ∧
      ∀ q, q ∈ vals2 p.1.val ↔ q ∈ vals2 adds.val ∨
        (x.val ≤ q.1 ∧ q.1 < p.2.val ∧ q.2 = head.val ∧ bm common q.1 ∧ ¬ bm reach q.1))
  · rintro ⟨ad, j⟩ ⟨hxj, hj, hl, hm⟩
    simp only at hxj hj hl hm ⊢
    unfold sparsecore.sh_emit_loop.body
    by_cases hlt : j < Slice.len common
    · have hlt' : j.val < common.length := by
        have : j.val < (Slice.len common).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec common j hlt')
      rintro b hb
      have hinner : WP.spec
          (if b then do
              let b1 ← Slice.index_usize reach j
              if b1 then ok ad
              else do
                let i1 ← lift (UScalar.cast .U32 j)
                alloc.vec.Vec.push ad (i1, head)
            else ok ad) fun r =>
          r.length ≤ ad.length + 1 ∧
          ∀ q, q ∈ vals2 r.val ↔ q ∈ vals2 ad.val ∨
            (q.1 = j.val ∧ q.2 = head.val ∧ bm common j.val ∧ ¬ bm reach j.val) := by
        by_cases hbt : b = true
        · have hcm : bm common j.val := (bm_iff_get common _ hlt').mpr (hb ▸ hbt)
          rw [if_pos hbt]
          have hjr : j.val < reach.length := by omega
          apply WP.spec_bind (Slice.index_usize_spec reach j hjr)
          rintro b1 hb1
          by_cases hb1t : b1 = true
          · have hrm : bm reach j.val := (bm_iff_get reach _ hjr).mpr (hb1 ▸ hb1t)
            rw [if_pos hb1t, WP.spec_ok]
            refine ⟨by omega, fun q => ?_⟩
            simp [hrm]
          · have hrm : ¬ bm reach j.val := by
              rw [bm_iff_get reach _ hjr, ← hb1]; exact hb1t
            rw [if_neg hb1t]
            apply WP.spec_bind (UScalar.cast_inBounds_spec .U32 j (by
              have h2 : j.val < common.length := hlt'; rw [U32.max_eq] at hn
              simp [UScalar.max]; rw [U32.max_eq]; omega))
            rintro i1 hi1
            apply WP.spec_mono (alloc.vec.Vec.push_spec ad (i1, head) (by
              have e1 : ad.length = ad.val.length := rfl; omega))
            intro r hr
            refine ⟨by simp [alloc.vec.Vec.length, hr], fun q => ?_⟩
            rw [hr]
            simp only [vals2, List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            rw [hi1]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · subst h; exact Or.inr ⟨rfl, rfl, hcm, hrm⟩
            · rintro (h | ⟨h1, h2, -, -⟩)
              · exact Or.inl h
              · right; rcases q with ⟨q1, q2⟩; simp only at h1 h2; subst h1; subst h2; rfl
        · have hcm : ¬ bm common j.val := by
            rw [bm_iff_get common _ hlt', ← hb]; exact hbt
          rw [if_neg hbt, WP.spec_ok]
          refine ⟨by omega, fun q => ?_⟩
          simp [hcm]
      apply WP.spec_bind hinner
      rintro ad1 ⟨h1, h2⟩
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
        have h1 := Slice.length_ineq common; have h2 : j.val < common.val.length := hlt'; simp; omega))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by omega, by omega, by omega, fun q => ?_⟩, by omega⟩
      rw [h2, hm]
      constructor
      · rintro ((h | ⟨a1, a2, a3, a4, a5⟩) | ⟨a1, a2, a3, a4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a1, by omega, a3, a4, a5⟩
        · exact Or.inr ⟨by omega, by omega, a2, a1 ▸ a3, a1 ▸ a4⟩
      · rintro (h | ⟨a1, a2, a3, a4, a5⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hq : q.1 = j.val
          · exact Or.inr ⟨hq, a3, hq ▸ a4, hq ▸ a5⟩
          · exact Or.inl (Or.inr ⟨a1, by omega, a3, a4, a5⟩)
    · have hge : ¬ j.val < common.length := by
        intro h; apply hlt
        show j.val < (Slice.len common).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨by omega, fun q => ?_⟩
      rw [hm]
      constructor
      · rintro (h | ⟨a1, -, a3, a4, a5⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a1, a3, a4, a5⟩
      · rintro (h | ⟨a1, a3, a4, a5⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a1, by have := bm_lt a4; omega, a3, a4, a5⟩
  · exact ⟨le_refl _, hx, le_refl _, fun q => by
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨a1, a2, -⟩)
        · exact h
        · simp only at a2; omega⟩

/-- **Emitting.** -/
theorem emit_spec (common reach : Slice Bool) (head : U32) (adds : alloc.vec.Vec (U32 × U32))
    (hlen : reach.length = common.length) (hn : common.length ≤ U32.max + 1)
    (hcap : adds.length + common.length ≤ Usize.max) :
    WP.spec (sparsecore.sh_emit common reach head adds) fun r =>
      r.length ≤ adds.length + common.length ∧
      ∀ p, p ∈ vals2 r.val ↔ p ∈ vals2 adds.val ∨
        (p.2 = head.val ∧ bm common p.1 ∧ ¬ bm reach p.1) := by
  unfold sparsecore.sh_emit
  apply WP.spec_mono (emit_loop_spec common reach head adds 0#usize (by simp) hlen hn
    (by simpa using hcap))
  rintro r ⟨h1, h2⟩
  refine ⟨by simpa using h1, fun p => ?_⟩
  rw [h2]; simp

end FlatCore
