import FlatCore.Search

/-!
# One published row, and the disjointness screen

* `search_spec`: `flat_search` from an unmarked table.
* `next_gen_spec`: `flat_next_gen` returns a generation above every mark.
* `reach_row_spec`: **`flat_reach_row`** returns `k` with `out[..k]` exactly
  the classes strictly reachable from the source other than the source, each
  once, and keeps the table invariant "every mark at most the generation".
* `common_reach_spec`: **`flat_common_reach`** answers `true` exactly when
  some class is reachable in zero or more steps from both classes.

All statements are total (`WP.spec`: the function returns, no panic).
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical

variable {G : Type} {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}

/-- Every mark is at most `gen`. -/
def MarksLe (seen : Slice U32) (gen : U32) : Prop :=
  ∀ (v : Nat) (x : U32), seen.val[v]? = some x → x.val ≤ gen.val

theorem search_spec (hG : GraphOK IG g n S) (hE : edges S n + n ≤ Usize.max)
    (source : U32) (hs : source.val < n) (seen : Slice U32) (hn : seen.length = n) (gen : U32)
    (hnone : ∀ x, ¬ mk seen gen x) (hle : MarksLe seen gen)
    (stack out : alloc.vec.Vec U32) :
    WP.spec (flat_search IG g source seen gen stack out) fun r =>
      r.2.1.length = n ∧ MarksLe r.2.1 gen ∧
      (∀ x, x < n → (mk r.2.1 gen x ↔ x = source.val ∨ Reach S source.val x)) ∧
      r.1.val ≤ r.2.2.2.length ∧ (vals (r.2.2.2.val.take r.1.val)).Nodup ∧
      ∀ x, x ∈ vals (r.2.2.2.val.take r.1.val) ↔ (x ≠ source.val ∧ Reach S source.val x) := by
  unfold flat_search
  have hmax : source.val ≤ UScalar.max .Usize := by
    have := Slice.length_ineq seen
    simp [Slice.length] at hn; simp [UScalar.max]; scalar_tac
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize source hmax)
  rintro i hi
  have hil : i.val < seen.length := by rw [hi, hn]; exact hs
  apply WP.spec_bind (Slice.update_spec seen i gen hil)
  rintro s rfl
  have hdeg : (S source.val).length ≤ edges S n := by
    unfold edges
    exact Finset.single_le_sum (f := fun v => (S v).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
  apply WP.spec_bind (push_succ_spec hG source hs stack 0#usize (by simp) (by simp; omega))
  rintro ⟨sp, stack1⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have hmk : ∀ y, mk (seen.set i gen) gen y ↔ y = source.val := by
    intro y; rw [mk_set seen gen i hil, hi]; simp [hnone]
  have hbm := bud_mark S n seen gen i hil (by rw [hi]; exact hs) (by rw [hi]; exact hnone _)
  rw [bud_none S n seen gen hnone, hi] at hbm
  have hI : SInv S n source.val gen (seen.set i gen) stack1 out sp 0#usize := by
    refine ⟨by rw [Slice.set_length]; exact hn, ?_, (hmk _).mpr rfl, h2, by simp, ?_, by simp,
      ?_, by simp, ?_, by simp at h1; omega⟩
    · intro y z hz
      rw [Slice.set_val_eq, List.getElem?_set] at hz
      split_ifs at hz with hy
      · simp at hz; rw [← hz]
      · exact hle y z hz
    · intro w hw
      have h3' : vals (stack1.val.take sp.val) = S source.val := by simpa using h3
      rw [h3'] at hw
      exact ⟨hG.bnd _ hs _ hw, Relation.TransGen.single hw⟩
    · intro x; simp [hmk]
    · intro u hu hmu w hw
      rw [(hmk u)] at hmu; subst hmu
      have h3' : vals (stack1.val.take sp.val) = S source.val := by simpa using h3
      rw [h3']; exact Or.inr hw
  apply WP.spec_mono (search_loop_spec hG hE source.val hs gen _ _ _ _ _ hI)
  rintro ⟨k, seen', stack', out'⟩ hJ
  simp only at hJ ⊢
  have hcl : ∀ u, u < n → mk seen' gen u → ∀ w ∈ S u, mk seen' gen w := by
    intro u hu hmu w hw
    rcases hJ.clos u hu hmu w hw with h | h
    · exact h
    · simp at h
  have hreach : ∀ {x}, Reach S source.val x → x < n ∧ mk seen' gen x :=
    fun h => reach_closed hJ.srcm hs hG.bnd hcl h
  refine ⟨hJ.len, hJ.le, ?_, hJ.k_le, hJ.nodup, ?_⟩
  · intro x hx
    constructor
    · intro hm
      by_cases hxs : x = source.val
      · exact Or.inl hxs
      · exact Or.inr (hJ.recR x ((hJ.recd x).mpr ⟨hx, hm, hxs⟩))
    · rintro (rfl | h)
      · exact hJ.srcm
      · exact (hreach h).2
  · intro x
    constructor
    · intro hx
      exact ⟨((hJ.recd x).mp hx).2.2, hJ.recR x hx⟩
    · rintro ⟨hne, h⟩
      exact (hJ.recd x).mpr ⟨(hreach h).1, (hreach h).2, hne⟩

theorem next_gen_spec (seen : Slice U32) (gen : U32) (hle : MarksLe seen gen) :
    WP.spec (flat_next_gen seen gen) fun r =>
      r.2.length = seen.length ∧ ∀ (v : Nat) (x : U32), r.2.val[v]? = some x → x.val < r.1.val := by
  unfold flat_next_gen
  by_cases hg : gen = core.num.U32.MAX
  · rw [if_pos hg]
    unfold flat_next_gen_loop
    apply WP.spec_bind (loop.spec_decr_nat (fun p : Slice U32 × Usize => p.1.length - p.2.val)
      (fun p => p.1.length = seen.length ∧ p.2.val ≤ p.1.length ∧
        ∀ (v : Nat) (x : U32), p.1.val[v]? = some x → v < p.2.val → x.val = 0)
      (fun s => s.length = seen.length ∧ ∀ (v : Nat) (x : U32), s.val[v]? = some x → x.val = 0)
      _ (seen, 0#usize) ?_ ⟨rfl, by simp, by simp⟩)
    · rintro s ⟨hs1, hs2⟩
      rw [WP.spec_ok]
      exact ⟨hs1, fun v x h => by rw [hs2 v x h]; simp⟩
    · rintro ⟨s, j⟩ ⟨hl, hj, hz⟩
      simp only at hl hj hz ⊢
      unfold flat_next_gen_loop.body
      by_cases hlt : j < Slice.len s
      · have hlt' : j.val < s.length := by
          have : j.val < (Slice.len s).val := hlt
          rwa [Slice.len_val] at this
        rw [if_pos hlt]
        apply WP.spec_bind (Slice.update_spec s j 0#u32 hlt')
        rintro s' rfl
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize)
          (by have := Slice.length_ineq s; simp [Slice.length] at hlt'; simp; omega))
        rintro j' hj'
        replace hj' : j'.val = j.val + 1 := by simpa using hj'
        rw [WP.spec_ok]
        simp only
        refine ⟨⟨by rw [Slice.set_length, hl], by rw [Slice.set_length]; omega, ?_⟩,
          by rw [Slice.set_length]; omega⟩
        intro v x hx hv
        rw [Slice.set_val_eq, List.getElem?_set] at hx
        split_ifs at hx with hvj
        · simp at hx; rw [← hx]; simp
        · exact hz v x hx (by omega)
      · have hge : ¬ j.val < s.length := by
          intro h; apply hlt
          show j.val < (Slice.len s).val; rw [Slice.len_val]; exact h
        rw [if_neg hlt, WP.spec_ok]
        refine ⟨hl, fun v x hx => hz v x hx ?_⟩
        have := mk_lt (seen := s) (gen := x) (x := v) hx
        omega
  · rw [if_neg hg]
    have hmv : (core.num.U32.MAX).val = 4294967295 := by
      simp [core.num.U32.MAX, U32.rMax, U32.max_eq]
    have h2 : gen.val ≠ 4294967295 := by
      intro h; apply hg; apply UScalar.eq_of_val_eq; rw [h, hmv]
    have h1 : gen.val ≤ 4294967295 := by scalar_tac
    apply WP.spec_bind (UScalar.add_spec (x := gen) (y := 1#u32) (by scalar_tac))
    rintro g' hg'
    replace hg' : g'.val = gen.val + 1 := by simpa using hg'
    rw [WP.spec_ok]
    refine ⟨rfl, fun v x hx => ?_⟩
    have := hle v x hx
    show x.val < g'.val
    omega

/-- **One row.** -/
theorem reach_row_spec (hG : GraphOK IG g n S) (hE : edges S n + n ≤ Usize.max)
    (source : U32) (hs : source.val < n) (seen : Slice U32) (hn : seen.length = n) (gen : U32)
    (hle : MarksLe seen gen) (stack out : alloc.vec.Vec U32) :
    WP.spec (flat_reach_row IG g source seen gen stack out) fun r =>
      r.2.1.length = n ∧ MarksLe r.2.1 r.1.1 ∧
      (∀ x, x < n → (mk r.2.1 r.1.1 x ↔ x = source.val ∨ Reach S source.val x)) ∧
      r.1.2.val ≤ r.2.2.2.length ∧ (vals (r.2.2.2.val.take r.1.2.val)).Nodup ∧
      ∀ x, x ∈ vals (r.2.2.2.val.take r.1.2.val) ↔ (x ≠ source.val ∧ Reach S source.val x) := by
  unfold flat_reach_row
  apply WP.spec_bind (next_gen_spec seen gen hle)
  rintro ⟨g1, seen1⟩ ⟨hl1, hlt1⟩
  simp only at hl1 hlt1
  have hnone : ∀ x, ¬ mk seen1 g1 x := fun x h => by have := hlt1 x g1 h; omega
  have hle1 : MarksLe seen1 g1 := fun v x h => Nat.le_of_lt (hlt1 v x h)
  apply WP.spec_bind (search_spec hG hE source hs seen1 (by rw [hl1, hn]) g1 hnone hle1 stack out)
  rintro ⟨k, seen2, stack2, out2⟩ h
  show WP.spec (ok ((g1, k), seen2, stack2, out2)) _
  rw [WP.spec_ok]
  exact h

theorem reach_lt {S : Nat → List Nat} {n a : Nat} (hb : ∀ v, v < n → ∀ w ∈ S v, w < n)
    (ha : a < n) {x : Nat} (h : Reach S a x) : x < n :=
  (reach_closed (M := fun _ => True) trivial ha hb (fun _ _ _ _ _ => trivial) h).1

/-- Reachability in zero or more steps. -/
def Reach0 (S : Nat → List Nat) (a x : Nat) : Prop := x = a ∨ Reach S a x

/-- **The disjointness screen.** -/
theorem common_reach_spec (hG : GraphOK IG g n S) (hE : edges S n + n ≤ Usize.max)
    (a b : U32) (ha : a.val < n) (hb : b.val < n)
    (seen_a : Slice U32) (hna : seen_a.length = n) (gen_a : U32) (hla : MarksLe seen_a gen_a)
    (seen_b : Slice U32) (hnb : seen_b.length = n) (gen_b : U32) (hlb : MarksLe seen_b gen_b)
    (stack out : alloc.vec.Vec U32) :
    WP.spec (flat_common_reach IG g a b seen_a gen_a seen_b gen_b stack out) fun r =>
      r.2.1.length = n ∧ MarksLe r.2.1 r.1.1 ∧ r.2.2.1.length = n ∧ MarksLe r.2.2.1 r.1.2.1 ∧
      (r.1.2.2 = true ↔ ∃ x, Reach0 S a.val x ∧ Reach0 S b.val x) := by
  unfold flat_common_reach
  apply WP.spec_bind (reach_row_spec hG hE a ha seen_a hna gen_a hla stack out)
  rintro ⟨⟨ga, ka⟩, seen_a1, stack1, out1⟩ ⟨hla1, hlea1, hmka, -⟩
  simp only at hla1 hlea1 hmka
  apply WP.spec_bind (reach_row_spec hG hE b hb seen_b hnb gen_b hlb stack1 out1)
  rintro ⟨⟨gb, kb⟩, seen_b1, stack2, out2⟩ ⟨hlb1, hleb1, -, hkb, -, hrowb⟩
  simp only at hlb1 hleb1 hkb hrowb
  have hmaxb : b.val ≤ UScalar.max .Usize := by
    have := Slice.length_ineq seen_a
    simp [Slice.length] at hna; simp [UScalar.max]; scalar_tac
  apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize b hmaxb)
  rintro i hi
  have hil : i.val < seen_a1.length := by rw [hi, hla1]; exact hb
  apply WP.spec_bind (Slice.index_usize_spec seen_a1 i hil)
  rintro x hx
  -- membership of a class in `a`'s marks
  have hmkA : ∀ y, y < n → (mk seen_a1 ga y ↔ Reach0 S a.val y) := hmka
  by_cases hxg : x = ga
  · simp only [hxg, if_true, WP.spec_ok]
    refine ⟨hla1, hlea1, hlb1, hleb1, ?_⟩
    simp only [true_iff]
    have hm : mk seen_a1 ga b.val := by
      unfold mk; rw [← hi, List.getElem?_eq_getElem hil, ← hx, hxg]
    exact ⟨b.val, (hmkA _ hb).mp hm, Or.inl rfl⟩
  · have hnm : ¬ mk seen_a1 ga b.val := by
      unfold mk; rw [← hi, List.getElem?_eq_getElem hil, ← hx]
      intro h; exact hxg (Option.some.inj h)
    simp only [hxg, if_false]
    -- the scan of `b`'s row
    have hkl : kb.val ≤ out2.val.length := hkb
    apply WP.spec_bind (loop.spec_decr_nat (fun j : Usize => kb.val - j.val)
      (fun j => j.val ≤ kb.val ∧ ∀ y ∈ vals (out2.val.take j.val), ¬ mk seen_a1 ga y)
      (fun r : Bool => r = true ↔ ∃ y ∈ vals (out2.val.take kb.val), mk seen_a1 ga y)
      _ 0#usize ?_ ⟨by simp, fun y hy => by simp at hy⟩)
    · rintro r hr
      rw [WP.spec_ok]
      refine ⟨hla1, hlea1, hlb1, hleb1, ?_⟩
      rw [hr]
      constructor
      · rintro ⟨y, hy, hm⟩
        obtain ⟨-, hR⟩ := (hrowb y).mp hy
        exact ⟨y, (hmkA _ (reach_lt hG.bnd hb hR)).mp hm, Or.inr hR⟩
      · rintro ⟨y, hya, hyb⟩
        rcases hyb with rfl | hyb
        · exact absurd ((hmkA _ hb).mpr hya) hnm
        · have hyn := reach_lt hG.bnd hb hyb
          have hyne : y ≠ b.val := fun h => hnm (h ▸ (hmkA _ hyn).mpr hya)
          exact ⟨y, (hrowb y).mpr ⟨hyne, hyb⟩, (hmkA _ hyn).mpr hya⟩
    · rintro j ⟨hj, hno⟩
      unfold flat_common_reach_loop.body
      by_cases hjk : j < kb
      · have hjk' : j.val < kb.val := hjk
        have hjl : j.val < out2.length := by simp [alloc.vec.Vec.length]; omega
        rw [if_pos hjk, alloc.vec.Vec.index_slice_index]
        apply WP.spec_bind (alloc.vec.Vec.index_usize_spec out2 j hjl)
        rintro y rfl
        have hyn : (out2.val[j.val]'hjl).val < n := by
          have hmem : (out2.val[j.val]'hjl).val ∈ vals (out2.val.take kb.val) := by
            unfold vals; rw [List.mem_map]
            exact ⟨_, List.mem_iff_getElem.mpr ⟨j.val, by simp; omega, by simp⟩, rfl⟩
          exact reach_lt hG.bnd hb ((hrowb _).mp hmem).2
        have hmaxy : (out2.val[j.val]'hjl).val ≤ UScalar.max .Usize := by
          have := Slice.length_ineq seen_a1
          have h' : seen_a1.val.length = n := hla1
          simp [UScalar.max]; scalar_tac
        apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize _ hmaxy)
        rintro i2 hi2
        have hi2l : i2.val < seen_a1.length := by rw [hi2, hla1]; exact hyn
        apply WP.spec_bind (Slice.index_usize_spec seen_a1 i2 hi2l)
        rintro z hz
        have hmem : (out2.val[j.val]'hjl).val ∈ vals (out2.val.take kb.val) := by
          unfold vals; rw [List.mem_map]
          exact ⟨_, List.mem_iff_getElem.mpr ⟨j.val, by simp; omega, by simp⟩, rfl⟩
        by_cases hzg : z = ga
        · simp only [hzg, if_true, WP.spec_ok]
          simp only [true_iff]
          refine ⟨_, hmem, ?_⟩
          unfold mk; rw [← hi2, List.getElem?_eq_getElem hi2l, ← hz, hzg]
        · simp only [hzg, if_false]
          apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize)
            (by have := Slice.length_ineq seen_a1; simp; scalar_tac))
          rintro j' hj'
          replace hj' : j'.val = j.val + 1 := by simpa using hj'
          rw [WP.spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro w hw
          rw [hj', vals_take_succ _ _ hjl] at hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hno w hw
          · simp at hw; subst hw
            unfold mk; rw [← hi2, List.getElem?_eq_getElem hi2l, ← hz]
            intro h; exact hzg (Option.some.inj h)
      · have hjk' : ¬ j.val < kb.val := hjk
        rw [if_neg hjk, WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        have : j.val = kb.val := by omega
        rw [← this]
        exact hno
