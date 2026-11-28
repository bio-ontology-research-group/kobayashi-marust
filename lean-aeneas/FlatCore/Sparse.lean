import FlatCore.Row

/-!
# Tables and the downward closure of `sparsecore.rs`

The sparse-Horn rounds keep class sets in `bool` tables of length `n`
(`bm t x`: entry `x` is set). `close_spec`: from a table closed under the
graph, `sh_close` marks exactly the old marks plus every class reachable
from the start stack. `reach_to_spec`: `sh_reach_to` marks exactly the
classes reachable from the target (on the reversed graph: the classes that
reach it).
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical

variable {G : Type}

/-- Entry `x` of the table is set. -/
def bm (t : Slice Bool) (x : Nat) : Prop := t.val[x]? = some true

theorem bm_lt {t : Slice Bool} {x : Nat} (h : bm t x) : x < t.length := by
  unfold bm at h
  by_contra hc
  rw [List.getElem?_eq_none (by simp [Slice.length] at hc ⊢; omega)] at h
  simp at h

theorem bm_iff_get (t : Slice Bool) (i : Nat) (h : i < t.length) :
    bm t i ↔ t.val[i]'h = true := by
  unfold bm; rw [List.getElem?_eq_getElem h]; simp

theorem bm_set_true (t : Slice Bool) (i : Usize) (hi : i.val < t.length) (x : Nat) :
    bm (t.set i true) x ↔ bm t x ∨ x = i.val := by
  unfold bm
  rw [Slice.set_val_eq, List.getElem?_set]
  by_cases h : i.val = x
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem idx_max {α : Type} (t : Slice α) {x : Nat} (h : x < t.length) : x ≤ UScalar.max .Usize := by
  have := Slice.length_ineq t
  simp [Slice.length] at h; simp [UScalar.max]; scalar_tac

/-! ## Fill, and, membership, any -/

theorem fill_loop_spec (t : Slice Bool) (b : Bool) (i : Usize) (hi : i.val ≤ t.length) :
    WP.spec (sparsecore.sh_fill_loop t b i) fun r =>
      r.length = t.length ∧ (∀ x, x < i.val → r.val[x]? = t.val[x]?) ∧
      ∀ x, i.val ≤ x → x < t.length → r.val[x]? = some b := by
  unfold sparsecore.sh_fill_loop
  apply loop.spec_decr_nat (fun p : Slice Bool × Usize => t.length - p.2.val)
    (fun p => p.1.length = t.length ∧ i.val ≤ p.2.val ∧ p.2.val ≤ t.length ∧
      (∀ x, x < i.val → p.1.val[x]? = t.val[x]?) ∧
      ∀ x, i.val ≤ x → x < p.2.val → p.1.val[x]? = some b)
  · rintro ⟨s, j⟩ ⟨hl, hij, hj, hlo, hmid⟩
    simp only at hl hij hj hlo hmid ⊢
    unfold sparsecore.sh_fill_loop.body
    by_cases hlt : j < Slice.len s
    · have hlt' : j.val < s.length := by
        have : j.val < (Slice.len s).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.update_spec s j b hlt')
      rintro s' rfl
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
        have := Slice.length_ineq s; simp [Slice.length] at hlt' ⊢; scalar_tac))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      refine ⟨⟨by rw [Slice.set_length]; exact hl, by omega, by omega, ?_, ?_⟩, by omega⟩
      · intro x hx
        rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]
        exact hlo x hx
      · intro x hx1 hx2
        rw [Slice.set_val_eq, List.getElem?_set]
        by_cases hxj : j.val = x
        · subst hxj; simp [hlt']
        · simp [Ne.symm hxj, hxj]; exact hmid x hx1 (by omega)
    · have hge : ¬ j.val < s.length := by
        intro h; apply hlt
        show j.val < (Slice.len s).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hl, hlo, fun x hx1 hx2 => hmid x hx1 (by omega)⟩
  · exact ⟨rfl, le_refl _, hi, fun _ _ => rfl, fun x h1 h2 => by simp only at h1 h2 ⊢; omega⟩

theorem fill_spec (t : Slice Bool) (b : Bool) :
    WP.spec (sparsecore.sh_fill t b) fun r =>
      r.length = t.length ∧ ∀ x, x < t.length → r.val[x]? = some b := by
  unfold sparsecore.sh_fill
  apply WP.spec_mono (fill_loop_spec t b 0#usize (by simp))
  rintro r ⟨h1, -, h3⟩
  exact ⟨h1, fun x hx => h3 x (by simp) hx⟩

theorem fill_false_spec (t : Slice Bool) :
    WP.spec (sparsecore.sh_fill t false) fun r => r.length = t.length ∧ ∀ x, ¬ bm r x := by
  apply WP.spec_mono (fill_spec t false)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, fun x hx => ?_⟩
  have hlt := bm_lt hx
  unfold bm at hx; rw [h2 x (by rw [← h1]; exact hlt)] at hx; simp at hx

theorem fill_true_spec (t : Slice Bool) :
    WP.spec (sparsecore.sh_fill t true) fun r =>
      r.length = t.length ∧ ∀ x, bm r x ↔ x < t.length := by
  apply WP.spec_mono (fill_spec t true)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, fun x => ⟨fun hx => h1 ▸ bm_lt hx, fun hx => h2 x hx⟩⟩

theorem and_loop_spec (a b : Slice Bool) (hab : a.length = b.length) (i : Usize)
    (hi : i.val ≤ a.length) :
    WP.spec (sparsecore.sh_and_loop a b i) fun r =>
      r.length = a.length ∧ (∀ x, x < i.val → (bm r x ↔ bm a x)) ∧
      ∀ x, i.val ≤ x → (bm r x ↔ bm a x ∧ bm b x) := by
  unfold sparsecore.sh_and_loop
  apply loop.spec_decr_nat (fun p : Slice Bool × Usize => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ i.val ≤ p.2.val ∧ p.2.val ≤ a.length ∧
      (∀ x, x < i.val → (bm p.1 x ↔ bm a x)) ∧
      (∀ x, i.val ≤ x → x < p.2.val → (bm p.1 x ↔ bm a x ∧ bm b x)) ∧
      ∀ x, p.2.val ≤ x → (bm p.1 x ↔ bm a x))
  · rintro ⟨s, j⟩ ⟨hl, hij, hj, hlo, hmid, hhi⟩
    simp only at hl hij hj hlo hmid hhi ⊢
    unfold sparsecore.sh_and_loop.body
    by_cases hlt : j < Slice.len s
    · have hlt' : j.val < s.length := by
        have : j.val < (Slice.len s).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec s j hlt')
      rintro x1 hx1
      have hjb : j.val < b.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec b j hjb)
      rintro x2 hx2
      apply WP.spec_bind (Slice.update_spec s j (x1 && x2) hlt')
      rintro s' rfl
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
        have := Slice.length_ineq s; simp [Slice.length] at hlt' ⊢; scalar_tac))
      rintro j' hj'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      rw [WP.spec_ok]
      simp only
      have hset : ∀ y, bm (s.set j (x1 && x2)) y ↔
          (y = j.val ∧ bm a y ∧ bm b y) ∨ (y ≠ j.val ∧ bm s y) := by
        intro y
        by_cases hyj : y = j.val
        · subst hyj
          have hs1 : (s.set j (x1 && x2)).val[j.val]? = some (x1 && x2) := by
            rw [Slice.set_val_eq, List.getElem?_set_self (by simpa [Slice.length] using hlt')]
          have ha := hhi j.val (le_refl _)
          have hx1' : x1 = true ↔ bm s j.val := by rw [hx1]; exact (bm_iff_get s _ hlt').symm
          have hx2' : x2 = true ↔ bm b j.val := by rw [hx2]; exact (bm_iff_get b _ hjb).symm
          show (s.set j (x1 && x2)).val[j.val]? = some true ↔ _
          rw [hs1]
          simp only [Option.some.injEq, Bool.and_eq_true, true_and, ne_eq, not_true_eq_false,
            false_and, or_false]
          rw [hx1', hx2', ha]
        · have : bm (s.set j (x1 && x2)) y ↔ bm s y := by
            unfold bm; rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hyj)]
          rw [this]; simp [hyj]
      refine ⟨⟨by rw [Slice.set_length]; exact hl, by omega, by omega, ?_, ?_, ?_⟩, by omega⟩
      · intro y hy; rw [hset]
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · omega
          · exact (hlo y hy).mp h2
        · intro h; exact Or.inr ⟨by omega, (hlo y hy).mpr h⟩
      · intro y hy1 hy2; rw [hset]
        by_cases hyj : y = j.val
        · subst hyj; simp
        · have := hmid y hy1 (by omega)
          constructor
          · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
            · exact absurd h1 hyj
            · exact this.mp h2
          · intro h; exact Or.inr ⟨hyj, this.mpr h⟩
      · intro y hy; rw [hset]
        have := hhi y (by omega)
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
          · omega
          · exact this.mp h2
        · intro h; exact Or.inr ⟨by omega, this.mpr h⟩
    · have hge : ¬ j.val < s.length := by
        intro h; apply hlt
        show j.val < (Slice.len s).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      refine ⟨hl, hlo, fun x hx => ?_⟩
      by_cases hxj : x < j.val
      · exact hmid x hx hxj
      · have h1 := hhi x (by omega)
        have hxa : ¬ x < a.length := by omega
        constructor
        · intro h; exact absurd (hl ▸ bm_lt h) hxa
        · rintro ⟨h, -⟩; exact absurd (bm_lt h) hxa
  · exact ⟨rfl, le_refl _, hi, fun _ _ => Iff.rfl, fun x h1 h2 => by simp only at h1 h2 ⊢; omega,
    fun _ _ => Iff.rfl⟩

theorem and_spec (a b : Slice Bool) (hab : a.length = b.length) :
    WP.spec (sparsecore.sh_and a b) fun r =>
      r.length = a.length ∧ ∀ x, bm r x ↔ bm a x ∧ bm b x := by
  unfold sparsecore.sh_and
  apply WP.spec_mono (and_loop_spec a b hab 0#usize (by simp))
  rintro r ⟨h1, -, h3⟩
  exact ⟨h1, fun x => h3 x (by simp)⟩

theorem mem_loop_spec (l : Slice U32) (x : U32) (i : Usize) (hi : i.val ≤ l.length)
    (hpre : ∀ j, j < i.val → ∀ h : j < l.val.length, l.val[j] ≠ x) :
    WP.spec (sparsecore.sh_mem_loop l x i) fun r => (r = true ↔ x.val ∈ vals l.val) := by
  unfold sparsecore.sh_mem_loop
  apply loop.spec_decr_nat (fun j : Usize => l.length - j.val)
    (fun j => i.val ≤ j.val ∧ j.val ≤ l.length ∧ ∀ k, k < j.val → ∀ h : k < l.val.length, l.val[k] ≠ x)
  · rintro j ⟨hij, hj, hlo⟩
    unfold sparsecore.sh_mem_loop.body
    by_cases hlt : j < Slice.len l
    · have hlt' : j.val < l.length := by
        have : j.val < (Slice.len l).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec l j hlt')
      rintro y rfl
      by_cases hyx : l.val[j.val] = x
      · simp only [hyx, if_true, WP.spec_ok, true_iff]
        refine List.mem_map.mpr ⟨x, ?_, rfl⟩
        rw [← hyx]; exact List.getElem_mem _
      · simp only [hyx, if_false]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
          have := Slice.length_ineq l; simp [Slice.length] at hlt' ⊢; scalar_tac))
        rintro j' hj'
        replace hj' : j'.val = j.val + 1 := by simpa using hj'
        rw [WP.spec_ok]
        refine ⟨⟨by omega, by omega, fun k hk h => ?_⟩, by omega⟩
        by_cases hkj : k = j.val
        · subst hkj; exact hyx
        · exact hlo k (by omega) h
    · have hge : ¬ j.val < l.length := by
        intro h; apply hlt
        show j.val < (Slice.len l).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      intro hm
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact hlo k (by simp [Slice.length] at hge; omega) hk (by
        apply UScalar.eq_of_val_eq; exact hyx)
  · exact ⟨le_refl _, hi, hpre⟩

theorem mem_spec (l : Slice U32) (x : U32) :
    WP.spec (sparsecore.sh_mem l x) fun r => (r = true ↔ x.val ∈ vals l.val) := by
  unfold sparsecore.sh_mem
  exact mem_loop_spec l x 0#usize (by simp) (fun j hj => by simp at hj)

theorem any_loop_spec (t : Slice Bool) (i : Usize) (hi : i.val ≤ t.length)
    (hpre : ∀ x, x < i.val → ¬ bm t x) :
    WP.spec (sparsecore.sh_any_loop t i) fun r => (r = true ↔ ∃ x, bm t x) := by
  unfold sparsecore.sh_any_loop
  apply loop.spec_decr_nat (fun j : Usize => t.length - j.val)
    (fun j => j.val ≤ t.length ∧ ∀ x, x < j.val → ¬ bm t x)
  · rintro j ⟨hj, hlo⟩
    unfold sparsecore.sh_any_loop.body
    by_cases hlt : j < Slice.len t
    · have hlt' : j.val < t.length := by
        have : j.val < (Slice.len t).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec t j hlt')
      rintro y rfl
      by_cases hy : t.val[j.val] = true
      · simp only [hy, if_true, WP.spec_ok, true_iff]
        exact ⟨j.val, (bm_iff_get t j.val hlt').mpr hy⟩
      · simp only [hy, Bool.false_eq_true, if_false]
        apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by
          have := Slice.length_ineq t; simp [Slice.length] at hlt' ⊢; scalar_tac))
        rintro j' hj'
        replace hj' : j'.val = j.val + 1 := by simpa using hj'
        rw [WP.spec_ok]
        refine ⟨⟨by omega, fun x hx => ?_⟩, by omega⟩
        by_cases hxj : x = j.val
        · subst hxj; exact fun h => hy ((bm_iff_get t _ hlt').mp h)
        · exact hlo x (by omega)
    · have hge : ¬ j.val < t.length := by
        intro h; apply hlt
        show j.val < (Slice.len t).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro x hx
      exact hlo x (by have := bm_lt hx; omega) hx
  · exact ⟨hi, hpre⟩

theorem any_spec (t : Slice Bool) :
    WP.spec (sparsecore.sh_any t) fun r => (r = true ↔ ∃ x, bm t x) := by
  unfold sparsecore.sh_any
  exact any_loop_spec t 0#usize (by simp) (fun x hx => by simp at hx)

/-! ## The downward closure -/

/-- Unmarked budget of a table: successors plus one per unmarked class. -/
noncomputable def bbud (S : Nat → List Nat) (n : Nat) (t : Slice Bool) : Nat :=
  ∑ v ∈ Finset.range n, if bm t v then 0 else (S v).length + 1

theorem bbud_le (S : Nat → List Nat) (n : Nat) (t : Slice Bool) : bbud S n t ≤ edges S n + n := by
  unfold bbud edges
  have h : ∀ v ∈ Finset.range n, (if bm t v then 0 else (S v).length + 1) ≤ (S v).length + 1 :=
    fun v _ => by split <;> omega
  calc _ ≤ ∑ v ∈ Finset.range n, ((S v).length + 1) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem bbud_mark (S : Nat → List Nat) (n : Nat) (t : Slice Bool) (i : Usize)
    (hi : i.val < t.length) (hn : i.val < n) (hm : ¬ bm t i.val) :
    bbud S n (t.set i true) + ((S i.val).length + 1) = bbud S n t := by
  unfold bbud
  have hmem : i.val ∈ Finset.range n := Finset.mem_range.mpr hn
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ (Finset.range n).erase i.val,
        (if bm (t.set i true) x then 0 else (S x).length + 1) =
      ∑ x ∈ (Finset.range n).erase i.val, (if bm t x then 0 else (S x).length + 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ i.val := Finset.ne_of_mem_erase hx
    have : bm (t.set i true) x ↔ bm t x := by
      rw [bm_set_true t i hi]; simp [hne]
    simp [this]
  rw [hrest]
  have h1 : bm (t.set i true) i.val := (bm_set_true t i hi _).mpr (Or.inr rfl)
  simp [h1, hm]; omega

/-- The marks of `t0` are closed under the graph. -/
def Closed (S : Nat → List Nat) (n : Nat) (t : Slice Bool) : Prop :=
  ∀ u, u < n → bm t u → ∀ w ∈ S u, bm t w

/-- Reachable (in zero or more steps) from some class of the list. -/
def FromL (S : Nat → List Nat) (l : List Nat) (x : Nat) : Prop := ∃ s ∈ l, Reach0 S s x

structure CInv (S : Nat → List Nat) (n : Nat) (t0 : Slice Bool) (l0 : List Nat) (sp0 : Nat)
    (t : Slice Bool) (stack : alloc.vec.Vec U32) (sp : Usize) : Prop where
  len : t.length = n
  sound : ∀ x, bm t x → bm t0 x ∨ FromL S l0 x
  mono : ∀ x, bm t0 x → bm t x
  stk : ∀ w ∈ vals (stack.val.take sp.val), w < n ∧ FromL S l0 w
  cover : ∀ s ∈ l0, bm t s ∨ s ∈ vals (stack.val.take sp.val)
  clos : ∀ u, u < n → bm t u → ∀ w ∈ S u, bm t w ∨ w ∈ vals (stack.val.take sp.val)
  sp_le : sp.val ≤ stack.length
  budget : sp.val + bbud S n t ≤ sp0 + edges S n + n

theorem fromL_step {S : Nat → List Nat} {l : List Nat} {x w : Nat} (h : FromL S l x)
    (hw : w ∈ S x) : FromL S l w := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, Or.inr ?_⟩
  rcases h with rfl | h
  · exact Relation.TransGen.single hw
  · exact Relation.TransGen.tail h hw

theorem close_loop_spec {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (t0 : Slice Bool) (l0 : List Nat) (sp0 : Nat)
    (hE : sp0 + edges S n + n ≤ Usize.max)
    (t : Slice Bool) (stack : alloc.vec.Vec U32) (sp : Usize)
    (hI : CInv S n t0 l0 sp0 t stack sp) :
    WP.spec (sparsecore.sh_close_loop IG g t stack sp) fun r =>
      CInv S n t0 l0 sp0 r.1 r.2 0#usize := by
  unfold sparsecore.sh_close_loop
  apply loop.spec_decr_nat
    (fun p : Slice Bool × alloc.vec.Vec U32 × Usize => 2 * p.2.2.val + 2 * bbud S n p.1)
    (fun p => CInv S n t0 l0 sp0 p.1 p.2.1 p.2.2)
  · rintro ⟨t, stack, sp⟩ hI
    simp only at hI ⊢
    unfold sparsecore.sh_close_loop.body
    by_cases hsp : sp > 0#usize
    · have hsp' : 0 < sp.val := hsp
      rw [if_pos hsp]
      apply WP.spec_bind (UScalar.sub_spec (x := sp) (y := 1#usize) (by simp; omega))
      rintro sp1 ⟨hsp1, -⟩
      replace hsp1 : sp1.val = sp.val - 1 := by simpa using hsp1
      have hlt : sp1.val < stack.length := by have := hI.sp_le; omega
      rw [alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec stack sp1 hlt)
      rintro v hv
      have hst : vals (stack.val.take sp.val) = vals (stack.val.take sp1.val) ++ [v.val] := by
        have : sp.val = sp1.val + 1 := by omega
        rw [this, vals_take_succ _ _ hlt, hv]
      have hvn : v.val < n ∧ FromL S l0 v.val := hI.stk _ (by rw [hst]; simp)
      have hvlen : v.val < t.length := by rw [hI.len]; exact hvn.1
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize v (idx_max t hvlen))
      rintro i hi
      have hilen : i.val < t.length := by rw [hi]; exact hvlen
      apply WP.spec_bind (Slice.index_usize_spec t i hilen)
      rintro x hx
      by_cases hxt : x = true
      · have hm : bm t v.val := by
          rw [← hi]; exact (bm_iff_get t i.val hilen).mpr (hx ▸ hxt)
        simp only [hxt, if_true, WP.spec_ok]
        refine ⟨⟨hI.len, hI.sound, hI.mono, ?_, ?_, ?_, by omega,
          by have := hI.budget; omega⟩, by omega⟩
        · intro w hw; exact hI.stk w (by rw [hst]; simp [hw])
        · intro s hs
          rcases hI.cover s hs with h | h
          · exact Or.inl h
          · rw [hst] at h
            rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp at h; subst h; exact Or.inl hm
        · intro u hu hmu w hw
          rcases hI.clos u hu hmu w hw with h | h
          · exact Or.inl h
          · rw [hst] at h
            rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp at h; subst h; exact Or.inl hm
      · have hnm : ¬ bm t v.val := by
          rw [← hi, bm_iff_get t i.val hilen, ← hx]; exact hxt
        have hxf : x = false := by simpa using hxt
        simp only [hxf, Bool.false_eq_true, if_false]
        apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize v (idx_max t hvlen))
        rintro i2 hi2
        have hi2len : i2.val < t.length := by rw [hi2]; exact hvlen
        apply WP.spec_bind (Slice.update_spec t i2 true hi2len)
        rintro s rfl
        have hbm := bbud_mark S n t i2 hi2len (by rw [hi2]; exact hvn.1) (by rw [hi2]; exact hnm)
        have hbud := hI.budget
        apply WP.spec_bind (push_succ_spec hG v hvn.1 stack sp1 (by omega) (by
          rw [hi2] at hbm; omega))
        rintro ⟨sp2, stack1⟩ ⟨h1, h2, h3⟩
        simp only at h1 h2 h3
        show WP.spec (ok (cont (t.set i2 true, stack1, sp2))) _
        rw [WP.spec_ok]
        simp only
        have hmk : ∀ y, bm (t.set i2 true) y ↔ bm t y ∨ y = v.val := by
          intro y; rw [bm_set_true t i2 hi2len, hi2]
        refine ⟨⟨by rw [Slice.set_length]; exact hI.len, ?_, ?_, ?_, ?_, ?_, h2, ?_⟩, ?_⟩
        · intro y hy
          rcases (hmk y).mp hy with hy | rfl
          · exact hI.sound y hy
          · exact Or.inr hvn.2
        · intro y hy; exact (hmk y).mpr (Or.inl (hI.mono y hy))
        · intro w hw
          rw [h3] at hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hI.stk w (by rw [hst]; simp [hw])
          · exact ⟨hG.bnd _ hvn.1 _ hw, fromL_step hvn.2 hw⟩
        · intro s hs
          rcases hI.cover s hs with h | h
          · exact Or.inl ((hmk s).mpr (Or.inl h))
          · rw [hst] at h
            rcases List.mem_append.mp h with h | h
            · exact Or.inr (by rw [h3]; exact List.mem_append_left _ h)
            · simp at h; exact Or.inl ((hmk s).mpr (Or.inr h))
        · intro u hu hmu w hw
          rw [h3]
          rcases (hmk u).mp hmu with hmu | hmu
          · rcases hI.clos u hu hmu w hw with h | h
            · exact Or.inl ((hmk w).mpr (Or.inl h))
            · rw [hst] at h
              rcases List.mem_append.mp h with h | h
              · exact Or.inr (List.mem_append_left _ h)
              · simp at h; exact Or.inl ((hmk w).mpr (Or.inr h))
          · subst hmu; exact Or.inr (List.mem_append_right _ hw)
        · rw [hi2] at hbm; omega
        · rw [hi2] at hbm; omega
    · have hsp0 : sp.val = 0 := by
        have : ¬ 0 < sp.val := hsp
        omega
      rw [if_neg hsp, WP.spec_ok]
      have : sp = 0#usize := by
        apply UScalar.eq_of_val_eq; simp [hsp0]
      subst this
      exact hI
  · exact hI

/-- **The closure.** From a table of length `n` whose marks are closed and a
start stack `stack[..sp]` of classes below `n`, `sh_close` returns the table
whose marks are exactly the old marks and the classes reachable (in zero or
more steps) from the start stack; it is closed again. -/
theorem close_spec {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (t : Slice Bool) (ht : t.length = n) (hcl : Closed S n t)
    (stack : alloc.vec.Vec U32) (sp : Usize) (hsp : sp.val ≤ stack.length)
    (hst : ∀ w ∈ vals (stack.val.take sp.val), w < n)
    (hE : sp.val + edges S n + n ≤ Usize.max) :
    WP.spec (sparsecore.sh_close IG g t stack sp) fun r =>
      r.1.length = n ∧ Closed S n r.1 ∧
      ∀ x, bm r.1 x ↔ bm t x ∨ FromL S (vals (stack.val.take sp.val)) x := by
  unfold sparsecore.sh_close
  have hI : CInv S n t (vals (stack.val.take sp.val)) sp.val t stack sp := by
    refine ⟨ht, fun x hx => Or.inl hx, fun x hx => hx, ?_, fun s hs => Or.inr hs, ?_, hsp, ?_⟩
    · intro w hw; exact ⟨hst w hw, w, hw, Or.inl rfl⟩
    · intro u hu hmu w hw; exact Or.inl (hcl u hu hmu w hw)
    · have := bbud_le S n t; omega
  apply WP.spec_mono (close_loop_spec hG t _ sp.val hE t stack sp hI)
  rintro ⟨t', stack'⟩ hJ
  simp only at hJ ⊢
  have hcl' : Closed S n t' := by
    intro u hu hmu w hw
    rcases hJ.clos u hu hmu w hw with h | h
    · exact h
    · simp at h
  refine ⟨hJ.len, hcl', fun x => ⟨hJ.sound x, ?_⟩⟩
  rintro (h | ⟨s, hs, hr⟩)
  · exact hJ.mono x h
  · have hms : bm t' s := by
      rcases hJ.cover s hs with h | h
      · exact h
      · simp at h
    have hsn : s < n := hJ.len ▸ bm_lt hms
    rcases hr with rfl | hr
    · exact hms
    · exact (reach_closed (M := bm t') hms hsn hG.bnd hcl' hr).2

/-- **Classes reachable from the target.** -/
theorem reach_to_spec {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (target : U32) (htn : target.val < n)
    (t : Slice Bool) (ht : t.length = n) (stack : alloc.vec.Vec U32)
    (hE : 1 + edges S n + n ≤ Usize.max) :
    WP.spec (sparsecore.sh_reach_to IG g target t stack) fun r =>
      r.1.length = n ∧ Closed S n r.1 ∧ ∀ x, bm r.1 x ↔ Reach0 S target.val x := by
  unfold sparsecore.sh_reach_to
  apply WP.spec_bind (fill_false_spec t)
  rintro t1 ⟨hl1, hf1⟩
  apply WP.spec_bind (buf_put_spec stack 0#usize target (by simp) (by simp; omega))
  rintro st1 ⟨htk, hlen, -⟩
  simp at htk
  apply WP.spec_mono (close_spec hG t1 (by rw [hl1, ht]) (fun u _ hu => absurd hu (hf1 u))
    st1 1#usize (by simpa using hlen) (by
      intro w hw; simp [htk] at hw; omega) (by simpa using hE))
  rintro r ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun x => ?_⟩
  rw [h3]
  have : vals (st1.val.take (1#usize : Usize).val) = [target.val] := by simp [htk]
  rw [this]
  simp [hf1, FromL]

end FlatCore
