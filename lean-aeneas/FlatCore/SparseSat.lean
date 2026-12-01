import FlatCore.SparseRound

/-!
# The rounds and the saturation loop of `sparsecore.rs`

`round_spec`: one round on the reversed graph of `E`, started with an empty
`adds`, reports a clash or appends exactly the model's `additions sh E` and
then `clash sh E = false`. `saturate_spec`: if `sh_saturate` returns `true`,
the final graph `E` contains the start edges, its edges are entailed by the
rule set (sound in every model), and it is a fixpoint without clash:
`additions sh E = []`, `clash sh E = false` — the hypotheses of the model's
`canon_sat`.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {F : Type}

/-- Index bounds and sizes of the Rust rule data on classes `0..n`. -/
structure SRulesOK (n : Nat) (ex : Slice sparsecore.SparseExistential)
    (horn : Slice sparsecore.SparseHornRule) (exr : Slice sparsecore.SparseExistentialRule)
    (mixed : Slice sparsecore.SparseMixedRule) : Prop where
  exb : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n
  hornb : ∀ r ∈ horn.val, (∀ b ∈ vals r.body.val, b < n) ∧ ∀ hd, r.head = some hd → hd.val < n
  exrb : ∀ r ∈ exr.val, r.filler.val < n ∧ r.head.val < n
  mixedb : ∀ r ∈ mixed.val, (∀ b ∈ vals r.named.val, b < n) ∧
    (∀ q ∈ vals2 r.existential.val, q.2 < n) ∧ r.head.val < n
  n32 : n ≤ U32.max + 1
  cap : (horn.length + exr.length + mixed.length) * n ≤ Usize.max

section Specs

variable {IG : flatcore.FlatGraph F} {g : F} {n : Nat} {P : Nat → List Nat}
  {E : List (Nat × Nat)}

theorem round_exr_loop_spec (sh : SH) (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (ex : Slice sparsecore.SparseExistential) (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (hex : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n) (hsx : sh.ex = exL ex.val)
    (trans : Slice U32) (hst : sh.trans = vals trans.val) (hn : n ≤ U32.max + 1)
    (exr : Slice sparsecore.SparseExistentialRule)
    (hr : ∀ r ∈ exr.val, r.filler.val < n ∧ r.head.val < n)
    (adds0 : alloc.vec.Vec (U32 × U32)) (A0 : Nat) (hcap : A0 + exr.length * n ≤ Usize.max)
    (common tmp : Slice Bool) (stack : alloc.vec.Vec U32) (adds : alloc.vec.Vec (U32 × U32))
    (i : Usize) (hc : common.length = n) (ht : tmp.length = n) (hi : i.val ≤ exr.length)
    (hal : adds.length ≤ A0 + i.val * n)
    (ham : ∀ p, p ∈ vals2 adds.val ↔ p ∈ vals2 adds0.val ∨
      ∃ k, ∃ h : k < exr.val.length, k < i.val ∧ EAdd n sh E exr.val[k] p) :
    WP.spec (sparsecore.sh_round_exr_loop IG g ex trans exr common tmp stack adds i) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧ r.2.2.2.length ≤ A0 + exr.length * n ∧
      ∀ p, p ∈ vals2 r.2.2.2.val ↔ p ∈ vals2 adds0.val ∨ ∃ rr ∈ exr.val, EAdd n sh E rr p := by
  unfold sparsecore.sh_round_exr_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × Slice Bool × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32) × Usize =>
      exr.length - p.2.2.2.2.val)
    (fun p => p.1.length = n ∧ p.2.1.length = n ∧ p.2.2.2.2.val ≤ exr.length ∧
      p.2.2.2.1.length ≤ A0 + p.2.2.2.2.val * n ∧
      ∀ q, q ∈ vals2 p.2.2.2.1.val ↔ q ∈ vals2 adds0.val ∨
        ∃ k, ∃ h : k < exr.val.length, k < p.2.2.2.2.val ∧ EAdd n sh E exr.val[k] q)
  · rintro ⟨c, t, st, ad, j⟩ ⟨hc, ht, hj, hal, ham⟩
    simp only at hc ht hj hal ham ⊢
    unfold sparsecore.sh_round_exr_loop.body
    by_cases hlt : j < Slice.len exr
    · have hlt' : j.val < exr.length := by
        have : j.val < (Slice.len exr).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec exr j hlt')
      rintro rule hrule
      have hrmem : rule ∈ exr.val := by rw [hrule]; exact List.getElem_mem _
      obtain ⟨hfn, hhn⟩ := hr rule hrmem
      apply WP.spec_bind (has_target_spec sh ex rule.role rule.filler hG hP hE hex hsx trans hst
        hfn c t hc ht st)
      rintro ⟨c1, t1, st1⟩ ⟨hlc1, hlt1, hmc1⟩
      simp only at hlc1 hlt1 hmc1
      apply WP.spec_bind (reach_to_spec hG rule.head hhn t1 hlt1 st1 (by omega))
      rintro ⟨t2, st2⟩ ⟨hlt2, -, hmt2⟩
      simp only at hlt2 hmt2
      have hj1 : j.val + 1 ≤ exr.length := hlt'
      have hmul := Nat.mul_le_mul_right n hj1
      rw [Nat.add_mul, one_mul] at hmul
      apply WP.spec_bind (emit_spec c1 t2 rule.head ad (by rw [hlt2, hlc1]) (by rw [hlc1]; exact hn)
        (by rw [hlc1]; omega))
      rintro ad1 ⟨hal1, ham1⟩
      have hjmax : j.val + 1 ≤ Usize.max := by
        have := Slice.length_ineq exr; have : exr.length = exr.val.length := rfl; omega
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨hlc1, hlt2, by omega, by
        rw [hj', Nat.add_mul, one_mul]; rw [hlc1] at hal1; omega, fun q => ?_⟩, by omega⟩
      rw [ham1, ham]
      have hnow : (q.2 = rule.head.val ∧ bm c1 q.1 ∧ ¬ bm t2 q.1) ↔ EAdd n sh E rule q := by
        rw [hmc1, hmt2, reach0_flat hP hhn]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, ⟨h2, h3⟩, h4⟩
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
    · have hge : ¬ j.val < exr.length := by
        intro h; apply hlt
        show j.val < (Slice.len exr).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      have hjl : j.val = exr.length := by omega
      refine ⟨hc, ht, by rw [← hjl]; exact hal, fun q => ?_⟩
      rw [ham]
      refine or_congr Iff.rfl ⟨fun ⟨k, h, _, ha⟩ => ⟨_, List.getElem_mem h, ha⟩, ?_⟩
      rintro ⟨rr, hrr, ha⟩
      obtain ⟨k, h, rfl⟩ := List.getElem_of_mem hrr
      exact ⟨k, h, by rw [hjl]; exact h, ha⟩
  · exact ⟨hc, ht, hi, hal, ham⟩

theorem mixed_ex_loop_spec (sh : SH) (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (ex : Slice sparsecore.SparseExistential) (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (hex : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n) (hsx : sh.ex = exL ex.val)
    (trans : Slice U32) (hst : sh.trans = vals trans.val)
    (ops : Slice (U32 × U32)) (hops : ∀ q ∈ vals2 ops.val, q.2 < n)
    (c0 common tmp ft : Slice Bool) (stack : alloc.vec.Vec U32) (j : Usize)
    (hc : common.length = n) (ht : tmp.length = n) (hft : ft.length = n) (hj : j.val ≤ ops.length)
    (hm : ∀ x, bm common x ↔ bm c0 x ∧ ∀ k, ∀ h : k < ops.val.length, k < j.val →
      hasTarget sh E (ops.val[k]).1.val (ops.val[k]).2.val x = true) :
    WP.spec (sparsecore.sh_mixed_ex_loop IG g ex trans ops common tmp ft stack j) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧ r.2.2.1.length = n ∧
      ∀ x, bm r.1 x ↔ bm c0 x ∧ ∀ q ∈ vals2 ops.val, hasTarget sh E q.1 q.2 x = true := by
  unfold sparsecore.sh_mixed_ex_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × Slice Bool × Slice Bool × alloc.vec.Vec U32 × Usize =>
      ops.length - p.2.2.2.2.val)
    (fun p => p.1.length = n ∧ p.2.1.length = n ∧ p.2.2.1.length = n ∧ p.2.2.2.2.val ≤ ops.length ∧
      ∀ x, bm p.1 x ↔ bm c0 x ∧ ∀ k, ∀ h : k < ops.val.length, k < p.2.2.2.2.val →
        hasTarget sh E (ops.val[k]).1.val (ops.val[k]).2.val x = true)
  · rintro ⟨c, t, f, st, i⟩ ⟨hc, ht, hft, hi, hm⟩
    simp only at hc ht hft hi hm ⊢
    unfold sparsecore.sh_mixed_ex_loop.body
    by_cases hlt : i < Slice.len ops
    · have hlt' : i.val < ops.length := by
        have : i.val < (Slice.len ops).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec ops i hlt')
      rintro ⟨role, filler⟩ hp
      have hfn : filler.val < n := by
        have := hops (role.val, filler.val) (by
          rw [vals2]; exact List.mem_map.mpr ⟨(role, filler), by rw [hp]; exact List.getElem_mem hlt', rfl⟩)
        exact this
      apply WP.spec_bind (has_target_spec sh ex role filler hG hP hE hex hsx trans hst
        hfn t f ht hft st)
      rintro ⟨t1, f1, st1⟩ ⟨hlt1, hlf1, hmt1⟩
      simp only at hlt1 hlf1 hmt1
      apply WP.spec_bind (and_spec c t1 (by rw [hc, hlt1]))
      rintro c1 ⟨hlc1, hmc1⟩
      have himax : i.val + 1 ≤ Usize.max := by
        have := Slice.length_ineq ops; have : ops.length = ops.val.length := rfl; omega
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      rintro i' hi'
      replace hi' : i'.val = i.val + 1 := by simpa using hi'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by rw [hlc1, hc], hlt1, hlf1, by omega, fun x => ?_⟩, by omega⟩
      rw [hmc1, hm, hmt1]
      constructor
      · rintro ⟨⟨h0, hk⟩, -, ht'⟩
        refine ⟨h0, fun k h hk' => ?_⟩
        by_cases hki : k = i.val
        · subst hki; rw [← hp]; exact ht'
        · exact hk k h (by omega)
      · rintro ⟨h0, hk⟩
        have hxn : x < n := by
          have := bm_lt ((hm x).mpr ⟨h0, fun k h hk' => hk k h (by omega)⟩); omega
        refine ⟨⟨h0, fun k h hk' => hk k h (by omega)⟩, hxn, ?_⟩
        have := hk i.val hlt' (by omega); rw [← hp] at this; exact this
    · have hge : ¬ i.val < ops.length := by
        intro h; apply hlt
        show i.val < (Slice.len ops).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hc, ht, hft, fun x => ?_⟩
      rw [hm]
      refine and_congr Iff.rfl ⟨fun hk q hq => ?_, fun hk k h _ => ?_⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hq'
        exact hk k hk' (by simp [Slice.length] at hge; omega)
      · exact hk _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩)
  · exact ⟨hc, ht, hft, hj, hm⟩

theorem round_mixed_loop_spec (sh : SH) (hG : GraphOK IG g n P) (hP : PredOK n E P)
    (ex : Slice sparsecore.SparseExistential) (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (hex : ∀ e ∈ ex.val, e.sub.val < n ∧ e.filler.val < n) (hsx : sh.ex = exL ex.val)
    (trans : Slice U32) (hst : sh.trans = vals trans.val) (hn : n ≤ U32.max + 1)
    (mixed : Slice sparsecore.SparseMixedRule)
    (hr : ∀ r ∈ mixed.val, (∀ b ∈ vals r.named.val, b < n) ∧
      (∀ q ∈ vals2 r.existential.val, q.2 < n) ∧ r.head.val < n)
    (adds0 : alloc.vec.Vec (U32 × U32)) (A0 : Nat) (hcap : A0 + mixed.length * n ≤ Usize.max)
    (common tmp ft : Slice Bool) (stack : alloc.vec.Vec U32) (adds : alloc.vec.Vec (U32 × U32))
    (i : Usize) (hc : common.length = n) (ht : tmp.length = n) (hft : ft.length = n)
    (hi : i.val ≤ mixed.length) (hal : adds.length ≤ A0 + i.val * n)
    (ham : ∀ p, p ∈ vals2 adds.val ↔ p ∈ vals2 adds0.val ∨
      ∃ k, ∃ h : k < mixed.val.length, k < i.val ∧ MAdd n sh E mixed.val[k] p) :
    WP.spec (sparsecore.sh_round_mixed_loop IG g ex trans mixed common tmp ft stack adds i) fun r =>
      r.1.length = n ∧ r.2.1.length = n ∧ r.2.2.1.length = n ∧
      r.2.2.2.2.length ≤ A0 + mixed.length * n ∧
      ∀ p, p ∈ vals2 r.2.2.2.2.val ↔ p ∈ vals2 adds0.val ∨ ∃ rr ∈ mixed.val, MAdd n sh E rr p := by
  unfold sparsecore.sh_round_mixed_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × Slice Bool × Slice Bool × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × U32) × Usize => mixed.length - p.2.2.2.2.2.val)
    (fun p => p.1.length = n ∧ p.2.1.length = n ∧ p.2.2.1.length = n ∧
      p.2.2.2.2.2.val ≤ mixed.length ∧ p.2.2.2.2.1.length ≤ A0 + p.2.2.2.2.2.val * n ∧
      ∀ q, q ∈ vals2 p.2.2.2.2.1.val ↔ q ∈ vals2 adds0.val ∨
        ∃ k, ∃ h : k < mixed.val.length, k < p.2.2.2.2.2.val ∧ MAdd n sh E mixed.val[k] q)
  · rintro ⟨c, t, f, st, ad, j⟩ ⟨hc, ht, hft, hj, hal, ham⟩
    simp only at hc ht hft hj hal ham ⊢
    unfold sparsecore.sh_round_mixed_loop.body
    by_cases hlt : j < Slice.len mixed
    · have hlt' : j.val < mixed.length := by
        have : j.val < (Slice.len mixed).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec mixed j hlt')
      rintro rule hrule
      have hrmem : rule ∈ mixed.val := by rw [hrule]; exact List.getElem_mem _
      obtain ⟨hnam, hops, hhn⟩ := hr rule hrmem
      apply WP.spec_bind (reach_all_spec hG hP (by omega) (alloc.vec.Vec.deref rule.named)
        (by rw [deref_val]; exact hnam) c t st hc ht)
      rintro ⟨c1, t1, st1⟩ ⟨hlc1, hlt1, hmc1⟩
      simp only [deref_val] at hlc1 hlt1 hmc1
      apply WP.spec_bind (mixed_ex_loop_spec sh hG hP ex hE hex hsx trans hst
        (alloc.vec.Vec.deref rule.existential) (by rw [deref_val]; exact hops)
        c1 c1 t1 f st1 0#usize hlc1 hlt1 hft (by simp) (fun x => by simp))
      rintro ⟨c2, t2, f1, st2⟩ ⟨hlc2, hlt2, hlf2, hmc2⟩
      simp only [deref_val] at hlc2 hlt2 hlf2 hmc2
      apply WP.spec_bind (reach_to_spec hG rule.head hhn t2 hlt2 st2 (by omega))
      rintro ⟨t3, st3⟩ ⟨hlt3, -, hmt3⟩
      simp only at hlt3 hmt3
      have hj1 : j.val + 1 ≤ mixed.length := hlt'
      have hmul := Nat.mul_le_mul_right n hj1
      rw [Nat.add_mul, one_mul] at hmul
      apply WP.spec_bind (emit_spec c2 t3 rule.head ad (by rw [hlt3, hlc2]) (by rw [hlc2]; exact hn)
        (by rw [hlc2]; omega))
      rintro ad1 ⟨hal1, ham1⟩
      have hjmax : j.val + 1 ≤ Usize.max := by
        have := Slice.length_ineq mixed; have : mixed.length = mixed.val.length := rfl; omega
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨hlc2, hlt3, hlf2, by omega, by
        rw [hj', Nat.add_mul, one_mul]; rw [hlc2] at hal1; omega, fun q => ?_⟩, by omega⟩
      rw [ham1, ham]
      have hnow : (q.2 = rule.head.val ∧ bm c2 q.1 ∧ ¬ bm t3 q.1) ↔ MAdd n sh E rule q := by
        rw [hmc2, hmc1, hmt3, reach0_flat hP hhn]
        constructor
        · rintro ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩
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
    · have hge : ¬ j.val < mixed.length := by
        intro h; apply hlt
        show j.val < (Slice.len mixed).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      have hjl : j.val = mixed.length := by omega
      refine ⟨hc, ht, hft, by rw [← hjl]; exact hal, fun q => ?_⟩
      rw [ham]
      refine or_congr Iff.rfl ⟨fun ⟨k, h, _, ha⟩ => ⟨_, List.getElem_mem h, ha⟩, ?_⟩
      rintro ⟨rr, hrr, ha⟩
      obtain ⟨k, h, rfl⟩ := List.getElem_of_mem hrr
      exact ⟨k, h, by rw [hjl]; exact h, ha⟩
  · exact ⟨hc, ht, hft, hi, hal, ham⟩

/-- **One round.** -/
theorem round_spec (hG : GraphOK IG g n P) (hP : PredOK n E P) (E0 : List (Nat × Nat))
    (ex : Slice sparsecore.SparseExistential) (trans : Slice U32)
    (horn : Slice sparsecore.SparseHornRule) (exr : Slice sparsecore.SparseExistentialRule)
    (mixed : Slice sparsecore.SparseMixedRule) (hR : SRulesOK n ex horn exr mixed)
    (hE : ex.length + 1 + edges P n + n ≤ Usize.max)
    (common tmp ft : Slice Bool) (hc : common.length = n) (ht : tmp.length = n)
    (hft : ft.length = n) (stack : alloc.vec.Vec U32) (adds : alloc.vec.Vec (U32 × U32))
    (hadds : adds.val = []) :
    WP.spec (sparsecore.sh_round IG g ex trans horn exr mixed common tmp ft stack adds) fun r =>
      r.2.1.length = n ∧ r.2.2.1.length = n ∧ r.2.2.2.1.length = n ∧
      (r.1 = true → clash (shOf n E0 ex trans horn exr mixed) E = false ∧
        ∀ p, p ∈ vals2 r.2.2.2.2.2.val ↔ p ∈ additions (shOf n E0 ex trans horn exr mixed) E) := by
  unfold sparsecore.sh_round sparsecore.sh_round_horn sparsecore.sh_round_exr
    sparsecore.sh_round_mixed
  have hl0 : adds.length = 0 := by simp [alloc.vec.Vec.length, hadds]
  have hcap := hR.cap
  rw [Nat.add_mul, Nat.add_mul] at hcap
  apply WP.spec_bind (round_horn_loop_spec hG hP (by omega) hR.n32 horn hR.hornb adds
    (by rw [hl0]; omega) common tmp stack adds 0#usize hc ht (by simp) (by simp [hl0])
    (fun p => by simp) (fun k h hk => by simp at hk))
  rintro ⟨b, c1, t1, st1, ad1⟩ ⟨hlc1, hlt1, hb⟩
  simp only at hlc1 hlt1 hb
  show WP.spec (if b = true then _ else ok (false, c1, t1, ft, st1, ad1)) _
  by_cases hbt : b = true
  · obtain ⟨hal1, ham1, hnc1⟩ := hb hbt
    rw [if_pos hbt]
    apply WP.spec_bind (round_exr_loop_spec (shOf n E0 ex trans horn exr mixed) hG hP ex hE hR.exb
      rfl trans rfl hR.n32 exr hR.exrb ad1 (horn.length * n) (by omega) c1 t1 st1 ad1 0#usize
      hlc1 hlt1 (by simp) (by rw [hl0] at hal1; simpa using hal1)
      (fun p => by simp))
    rintro ⟨c2, t2, st2, ad2⟩ ⟨hlc2, hlt2, hal2, ham2⟩
    simp only at hlc2 hlt2 hal2 ham2
    apply WP.spec_bind (round_mixed_loop_spec (shOf n E0 ex trans horn exr mixed) hG hP ex hE hR.exb
      rfl trans rfl hR.n32 mixed hR.mixedb ad2 (horn.length * n + exr.length * n) (by omega)
      c2 t2 ft st2 ad2 0#usize hlc2 hlt2 hft (by simp) (by simpa using hal2)
      (fun p => by simp))
    rintro ⟨c3, t3, f3, st3, ad3⟩ ⟨hlc3, hlt3, hlf3, -, ham3⟩
    simp only at hlc3 hlt3 hlf3 ham3
    show WP.spec (ok (true, c3, t3, f3, st3, ad3)) _
    rw [WP.spec_ok]
    refine ⟨hlc3, hlt3, hlf3, fun _ => ⟨clash_shOf n E0 E ex trans horn exr mixed hnc1, fun p => ?_⟩⟩
    rw [ham3, ham2, ham1, mem_additions_shOf, hadds]
    simp only [vals2, List.map_nil, List.not_mem_nil, false_or]
  · rw [if_neg hbt, WP.spec_ok]
    exact ⟨hlc1, hlt1, hft, fun h => by simp at h⟩

end Specs

end FlatCore
