import FlatCore.SparseLink

/-!
# Termination of `sh_saturate`

`saturate_total_spec`: the saturation loop returns (it terminates and does
not panic) with the postcondition of `saturate_spec`. Measure: the number of
pairs of classes below `n` that are not connected in the presented graph;
every round that does not stop adds an edge `(x, h)` with `x` not reaching
`h` (the model's `additions` only proposes such pairs), so it drops.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical
open ContextCalculus.ELCompletion (FlatReach)
open ContextCalculus.ELSparseHorn

variable {G : Type}

/-- Unconnected pairs of classes below `n`. -/
noncomputable def nr (n : Nat) (E : List (Nat × Nat)) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter fun p => ¬ FlatReach E p.1 p.2).card

theorem nr_congr {n : Nat} {E E' : List (Nat × Nat)} (h : ∀ e, e ∈ E ↔ e ∈ E') : nr n E = nr n E' := by
  unfold nr
  congr 1
  apply Finset.filter_congr
  intro p _
  exact not_congr ⟨FlatReach.mono (fun e he => (h e).mp he), FlatReach.mono (fun e he => (h e).mpr he)⟩

theorem nr_lt {n : Nat} {E E' : List (Nat × Nat)} (hsub : ∀ e ∈ E, e ∈ E') {x y : Nat}
    (hx : x < n) (hy : y < n) (hn : ¬ FlatReach E x y) (hin : (x, y) ∈ E') : nr n E' < nr n E := by
  unfold nr
  apply Finset.card_lt_card
  refine ⟨fun p hp => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, fun h => hp.2 (FlatReach.mono hsub h)⟩
  · have : (x, y) ∈ (Finset.range n ×ˢ Finset.range n).filter fun p => ¬ FlatReach E' p.1 p.2 :=
      hs (by simp [hx, hy, hn])
    simp only [Finset.mem_filter] at this
    exact this.2 (.step (.refl _) hin)

theorem sgok_same {IS : sparsecore.SparseGraph G} {g : G} {n K : Nat}
    {E E' : List (Nat × Nat)} {P P' : Nat → List Nat}
    (h : SGOK IS g n K E P) (h' : SGOK IS g n K E' P') (hn : n ≤ U32.max + 1) :
    ∀ e, e ∈ E ↔ e ∈ E' := by
  have key : ∀ {E E' : List (Nat × Nat)} {P P' : Nat → List Nat},
      SGOK IS g n K E P → SGOK IS g n K E' P' → ∀ e ∈ E, e ∈ E' := by
    intro E E' P P' h h' e he
    rcases e with ⟨u, v⟩
    have hv : v < n := (h.pok.bnd _ he).2
    have hv32 : v < 2 ^ UScalarTy.U32.numBits := by
      rw [U32.max_eq] at hn; simp [UScalarTy.numBits]; omega
    let w : U32 := UScalar.ofNatCore v hv32
    have hw : w.val = v := by simp [w]
    obtain ⟨s, hs1, hs2⟩ := WP.spec_exists (WP.spec_and (h.pred w (by rw [hw]; exact hv))
      (h'.pred w (by rw [hw]; exact hv)))
    rw [hw] at hs1 hs2
    have hu : u ∈ P v := (h.pok.pred v hv u).mpr he
    rw [← hs1, hs2] at hu
    exact (h'.pok.pred v hv u).mp hu
  intro e
  exact ⟨key h h' e, key h' h e⟩

/-- The measure of a loop state. -/
noncomputable def nrOf (IS : sparsecore.SparseGraph G) (n K : Nat) (g : G) : Nat :=
  if h : ∃ E P, SGOK IS g n K E P then nr n (Classical.choose h) else 0

theorem nrOf_eq {IS : sparsecore.SparseGraph G} {g : G} {n K : Nat} {E : List (Nat × Nat)}
    {P : Nat → List Nat} (h : SGOK IS g n K E P) (hn : n ≤ U32.max + 1) :
    nrOf IS n K g = nr n E := by
  have hex : ∃ E P, SGOK IS g n K E P := ⟨E, P, h⟩
  unfold nrOf
  rw [dif_pos hex]
  obtain ⟨P', hP'⟩ := Classical.choose_spec hex
  exact nr_congr (sgok_same hP' h hn)

theorem additions_not_reach {n : Nat} {E0 E : List (Nat × Nat)}
    {ex : Slice sparsecore.SparseExistential} {trans : Slice U32}
    {horn : Slice sparsecore.SparseHornRule} {exr : Slice sparsecore.SparseExistentialRule}
    {mixed : Slice sparsecore.SparseMixedRule} {p : Nat × Nat}
    (h : p ∈ additions (shOf n E0 ex trans horn exr mixed) E) : ¬ FlatReach E p.1 p.2 := by
  rcases (mem_additions_shOf n E0 E ex trans horn exr mixed p).mp h with
    (⟨r, -, hd, -, h2, -, -, hn⟩ | ⟨r, -, h2, -, -, hn⟩) | ⟨r, -, h2, -, -, -, hn⟩ <;>
    rw [h2] <;> exact hn

/-- **The saturation loop, total.** -/
theorem saturate_total_spec (IS : sparsecore.SparseGraph G) (n : Nat) (E0 : List (Nat × Nat))
    (ex : Slice sparsecore.SparseExistential) (trans : Slice U32)
    (horn : Slice sparsecore.SparseHornRule) (exr : Slice sparsecore.SparseExistentialRule)
    (mixed : Slice sparsecore.SparseMixedRule) (hR : SRulesOK n ex horn exr mixed)
    (hC : CommitOK IS n ex.length)
    (g : G) (P0 : Nat → List Nat) (hS : SGOK IS g n ex.length E0 P0)
    (common tmp ft : Slice Bool) (hc : common.length = n) (ht : tmp.length = n)
    (hft : ft.length = n) (stack : alloc.vec.Vec U32) :
    WP.spec (sparsecore.sh_saturate IS g ex trans horn exr mixed common tmp ft stack) fun r =>
      SatPost IS n ex.length (shOf n E0 ex trans horn exr mixed) E0 r.1 r.2.1 := by
  unfold sparsecore.sh_saturate sparsecore.sh_saturate_loop
  apply loop.spec_decr_nat
    (fun s : G × Slice Bool × Slice Bool × Slice Bool × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × U32) => nrOf IS n ex.length s.1)
    (SatInv IS n ex.length (shOf n E0 ex trans horn exr mixed) E0)
  · rintro ⟨g, c, t, f, st, ad⟩ ⟨hc, ht, hf, had, E, P, hS, hsub, hsound⟩
    simp only at hc ht hf had ⊢
    unfold sparsecore.sh_saturate_loop.body
    apply WP.spec_bind (round_spec (preds_ok hS) hS.pok E0 ex trans horn exr
      mixed hR hS.size c t f hc ht hf st ad had)
    rintro ⟨ok1, c1, t1, f1, st1, ad1⟩ ⟨hlc, hlt, hlf, hok⟩
    simp only at hlc hlt hlf hok
    show WP.spec (if ok1 = true then _ else ok (done (false, g, c1, t1, f1, st1))) _
    by_cases hb : ok1 = true
    · obtain ⟨hcl, hmem⟩ := hok hb
      rw [if_pos hb]
      by_cases h0 : alloc.vec.Vec.len ad1 = 0#usize
      · rw [if_pos h0, WP.spec_ok]
        intro _
        have hnil : ad1.val = [] := by
          have : (alloc.vec.Vec.len ad1).val = 0 := by rw [h0]; rfl
          rw [alloc.vec.Vec.len_val] at this
          exact List.eq_nil_of_length_eq_zero this
        refine ⟨E, P, hS, hsub, hsound, ?_, hcl⟩
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        have := (hmem p).mpr hp
        rw [hnil] at this; simp [vals2] at this
      · rw [if_neg h0]
        apply WP.spec_bind (hC g E P ad1 hS (fun p hp => additions_bnd hR ((hmem p).mp hp)))
        rintro ⟨g1, ad2⟩ ⟨had2, E', P', hS', hE'⟩
        simp only at had2 hS' hE'
        show WP.spec (ok (cont (g1, c1, t1, f1, st1, ad2))) _
        rw [WP.spec_ok]
        refine ⟨⟨hlc, hlt, hlf, had2, E', P', hS', fun e he => (hE' e).mpr (Or.inr (hsub e he)),
          ?_⟩, ?_⟩
        · intro D M hM e he x hx
          rcases (hE' e).mp he with he | he
          · exact additions_sound hM (hsound D M hM) e ((hmem e).mp he) x hx
          · exact hsound D M hM e he x hx
        · -- the round added an unconnected pair
          have hne : ad1.val ≠ [] := by
            intro h; apply h0
            apply UScalar.eq_of_val_eq
            rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length, h]
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
          have hp : (q.1.val, q.2.val) ∈ vals2 ad1.val := List.mem_map.mpr ⟨q, hq, rfl⟩
          have hadd := (hmem _).mp hp
          obtain ⟨hx, hy⟩ := additions_bnd hR hadd
          simp only
          rw [nrOf_eq hS' hR.n32, nrOf_eq hS hR.n32]
          exact nr_lt (fun e he => (hE' e).mpr (Or.inr he)) hx hy (additions_not_reach hadd)
            ((hE' _).mpr (Or.inl hp))
    · rw [if_neg hb, WP.spec_ok]
      intro h; simp at h
  · exact ⟨hc, ht, hft, rfl, E0, P0, hS, fun e he => he, fun D M hM e he x hx => hM.edge e he x hx⟩

end FlatCore
