import FlatCore.Basic

/-!
# The depth-first search of `flatcore.rs`

`GraphOK` is the contract of the `FlatGraph` trait: on `0..n` the trait's
`succ` returns the successor list `S v`, whose members are below `n`.
`search_spec`: from a mark table without a mark `gen`, `flat_search`
returns (it terminates and does not panic) with the source and exactly the
classes reachable from it marked, and records exactly the classes strictly
reachable from the source other than the source, each once.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore
open Classical

variable {G : Type}

/-- The contract of the `FlatGraph` trait instance on `0..n`. -/
structure GraphOK (IG : flatcore.FlatGraph G) (g : G) (n : Nat) (S : Nat → List Nat) : Prop where
  succ : ∀ v : U32, v.val < n → WP.spec (IG.succ g v) fun s => vals s.val = S v.val
  bnd : ∀ v, v < n → ∀ w ∈ S v, w < n

/-- Reachability in one or more steps. -/
def Reach (S : Nat → List Nat) : Nat → Nat → Prop := Relation.TransGen (fun u w => w ∈ S u)

/-- `v` carries the mark `gen`. -/
def mk (seen : Slice U32) (gen : U32) (v : Nat) : Prop := seen.val[v]? = some gen

/-- Edge count of `0..n`. -/
noncomputable def edges (S : Nat → List Nat) (n : Nat) : Nat := ∑ v ∈ Finset.range n, (S v).length

/-- Unmarked budget: successors plus one for every unmarked class. -/
noncomputable def bud (S : Nat → List Nat) (n : Nat) (seen : Slice U32) (gen : U32) : Nat :=
  ∑ v ∈ Finset.range n, if mk seen gen v then 0 else (S v).length + 1

theorem mk_set (seen : Slice U32) (gen : U32) (i : Usize) (hi : i.val < seen.length) (x : Nat) :
    mk (seen.set i gen) gen x ↔ mk seen gen x ∨ x = i.val := by
  unfold mk
  rw [Slice.set_val_eq, List.getElem?_set]
  by_cases h : i.val = x
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem bud_mark (S : Nat → List Nat) (n : Nat) (seen : Slice U32) (gen : U32) (i : Usize)
    (hi : i.val < seen.length) (hn : i.val < n) (hm : ¬ mk seen gen i.val) :
    bud S n (seen.set i gen) gen + ((S i.val).length + 1) = bud S n seen gen := by
  unfold bud
  have hmem : i.val ∈ Finset.range n := Finset.mem_range.mpr hn
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ (Finset.range n).erase i.val,
        (if mk (seen.set i gen) gen x then 0 else (S x).length + 1) =
      ∑ x ∈ (Finset.range n).erase i.val, (if mk seen gen x then 0 else (S x).length + 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ i.val := Finset.ne_of_mem_erase hx
    have : mk (seen.set i gen) gen x ↔ mk seen gen x := by
      rw [mk_set seen gen i hi]; simp [hne]
    simp [this]
  rw [hrest]
  have h1 : mk (seen.set i gen) gen i.val := (mk_set seen gen i hi _).mpr (Or.inr rfl)
  simp [h1, hm]; omega

theorem bud_none (S : Nat → List Nat) (n : Nat) (seen : Slice U32) (gen : U32)
    (h : ∀ x, ¬ mk seen gen x) : bud S n seen gen = edges S n + n := by
  unfold bud edges
  simp [h, Finset.sum_add_distrib]

theorem mk_lt {seen : Slice U32} {gen : U32} {x : Nat} (h : mk seen gen x) : x < seen.length := by
  unfold mk at h
  by_contra hc
  rw [List.getElem?_eq_none (by simp [Slice.length] at hc ⊢; omega)] at h
  simp at h

/-- **Push a successor list.** -/
theorem push_succ_spec {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (v : U32) (hv : v.val < n) (stack : alloc.vec.Vec U32) (sp : Usize)
    (hsp : sp.val ≤ stack.length) (hmax : sp.val + (S v.val).length ≤ Usize.max) :
    WP.spec (flat_push_succ IG g v stack sp) fun r =>
      r.1.val = sp.val + (S v.val).length ∧ r.1.val ≤ r.2.length ∧
      vals (r.2.val.take r.1.val) = vals (stack.val.take sp.val) ++ S v.val := by
  unfold flat_push_succ
  apply WP.spec_bind (hG.succ v hv)
  intro s hs
  have hlen : s.val.length = (S v.val).length := by
    rw [← hs]; simp [vals]
  apply WP.spec_mono (push_succ_loop_spec s stack 0#usize sp (by simp) hsp (by simp [Slice.length]; omega))
  rintro ⟨sp', st'⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3 ⊢
  refine ⟨by simp [Slice.length] at h1; omega, h2, ?_⟩
  rw [h3, vals_append, ← hs]
  simp

/-- The search loop's invariant (`st`: the stack list, `ol`: the recorded list). -/
structure SInv (S : Nat → List Nat) (n : Nat) (src : Nat) (gen : U32)
    (seen : Slice U32) (stack out : alloc.vec.Vec U32) (sp k : Usize) : Prop where
  len : seen.length = n
  le : ∀ (v : Nat) (x : U32), seen.val[v]? = some x → x.val ≤ gen.val
  srcm : mk seen gen src
  sp_le : sp.val ≤ stack.length
  k_le : k.val ≤ out.length
  stk : ∀ w ∈ vals (stack.val.take sp.val), w < n ∧ Reach S src w
  nodup : (vals (out.val.take k.val)).Nodup
  recd : ∀ x, x ∈ vals (out.val.take k.val) ↔ (x < n ∧ mk seen gen x ∧ x ≠ src)
  recR : ∀ x ∈ vals (out.val.take k.val), Reach S src x
  clos : ∀ u, u < n → mk seen gen u → ∀ w ∈ S u, mk seen gen w ∨ w ∈ vals (stack.val.take sp.val)
  budget : sp.val + bud S n seen gen ≤ edges S n + n

theorem reach_closed {S : Nat → List Nat} {n src : Nat} {M : Nat → Prop}
    (hsrc : M src) (hs : src < n) (hb : ∀ v, v < n → ∀ w ∈ S v, w < n)
    (hcl : ∀ u, u < n → M u → ∀ w ∈ S u, M w) {x : Nat} (h : Reach S src x) : x < n ∧ M x := by
  induction h with
  | single hw => exact ⟨hb _ hs _ hw, hcl _ hs hsrc _ hw⟩
  | tail _ hw ih => exact ⟨hb _ ih.1 _ hw, hcl _ ih.1 ih.2 _ hw⟩

theorem vals_take_succ (l : List U32) (i : Nat) (h : i < l.length) :
    vals (l.take (i + 1)) = vals (l.take i) ++ [(l[i]).val] := by
  rw [take_succ_of_lt l i h, vals_append]; rfl

theorem nodup_len_le {l : List Nat} {n src : Nat} (hl : l.Nodup) (hs : src < n)
    (h : ∀ x ∈ l, x < n ∧ x ≠ src) : l.length + 1 ≤ n := by
  have hsub : l ⊆ (List.range n).erase src := by
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    exact (List.mem_erase_of_ne h2).mpr (List.mem_range.mpr h1)
  have := (hl.subperm hsub).length_le
  rw [List.length_erase_of_mem (List.mem_range.mpr hs), List.length_range] at this
  omega

/-- **The search loop.** -/
theorem search_loop_spec {IG : flatcore.FlatGraph G} {g : G} {n : Nat} {S : Nat → List Nat}
    (hG : GraphOK IG g n S) (hE : edges S n + n ≤ Usize.max) (src : Nat) (hs : src < n) (gen : U32)
    (seen : Slice U32) (stack out : alloc.vec.Vec U32) (sp k : Usize)
    (hI : SInv S n src gen seen stack out sp k) :
    WP.spec (flat_search_loop IG g seen gen stack out sp k) fun r =>
      SInv S n src gen r.2.1 r.2.2.1 r.2.2.2 0#usize r.1 := by
  unfold flat_search_loop
  apply loop.spec_decr_nat
    (fun p : Slice U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize × Usize =>
      p.2.2.2.1.val + bud S n p.1 gen)
    (fun p => SInv S n src gen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  · rintro ⟨seen, stack, out, sp, k⟩ hI
    simp only at hI ⊢
    unfold flat_search_loop.body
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
      have hvn : v.val < n ∧ Reach S src v.val := hI.stk _ (by rw [hst]; simp)
      have hvlen : v.val < seen.length := by rw [hI.len]; exact hvn.1
      have hvmax : v.val ≤ UScalar.max .Usize := by
        have := Slice.length_ineq seen
        simp [Slice.length] at hvlen; simp [UScalar.max]; scalar_tac
      apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize v hvmax)
      rintro i hi
      have hilen : i.val < seen.length := by rw [hi]; exact hvlen
      apply WP.spec_bind (Slice.index_usize_spec seen i hilen)
      rintro x hx
      by_cases hxg : x = gen
      · -- already marked: drop it
        have hm : mk seen gen v.val := by
          unfold mk; rw [← hi, List.getElem?_eq_getElem hilen, ← hx, hxg]
        simp only [hxg, bne_self_eq_false, Bool.false_eq_true, if_false, WP.spec_ok]
        refine ⟨⟨hI.len, hI.le, hI.srcm, by omega, hI.k_le, ?_, hI.nodup, hI.recd, hI.recR, ?_,
          by have := hI.budget; omega⟩, by omega⟩
        · intro w hw; exact hI.stk w (by rw [hst]; simp [hw])
        · intro u hu hmu w hw
          rcases hI.clos u hu hmu w hw with h | h
          · exact Or.inl h
          · rw [hst] at h
            rcases List.mem_append.mp h with h | h
            · exact Or.inr h
            · simp at h; subst h; exact Or.inl hm
      · have hnm : ¬ mk seen gen v.val := by
          unfold mk; rw [← hi, List.getElem?_eq_getElem hilen, ← hx]
          intro h; exact hxg (Option.some.inj h)
        have hne : (x != gen) = true := by simpa using hxg
        simp only [hne, if_true]
        apply WP.spec_bind (UScalar.cast_inBounds_spec .Usize v hvmax)
        rintro i2 hi2
        have hi2len : i2.val < seen.length := by rw [hi2]; exact hvlen
        apply WP.spec_bind (Slice.update_spec seen i2 gen hi2len)
        rintro s rfl
        -- the recorded list has room
        have hkn : k.val + 1 ≤ n := by
          have h := nodup_len_le hI.nodup hs (fun x hx => by
            obtain ⟨h1, -, h3⟩ := (hI.recd x).mp hx; exact ⟨h1, h3⟩)
          have hk : (vals (out.val.take k.val)).length = k.val := by
            simp only [vals, List.length_map, List.length_take]
            have := hI.k_le; simp only [alloc.vec.Vec.length] at this; omega
          omega
        have hnmax : n ≤ Usize.max := by rw [← hI.len]; exact Slice.length_ineq seen
        apply WP.spec_bind (buf_put_spec out k v hI.k_le (by omega))
        rintro out1 ⟨hot, hol1, hol2⟩
        apply WP.spec_bind (Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
        rintro k1 hk1
        replace hk1 : k1.val = k.val + 1 := by simpa using hk1
        have hbm := bud_mark S n seen gen i2 hi2len (by rw [hi2]; exact hvn.1) (by rw [hi2]; exact hnm)
        have hbud := hI.budget
        apply WP.spec_bind (push_succ_spec hG v hvn.1 stack sp1 (by omega) (by
          rw [hi2] at hbm; omega))
        rintro ⟨sp2, stack1⟩ ⟨h1, h2, h3⟩
        simp only at h1 h2 h3
        show WP.spec (ok (cont (seen.set i2 gen, stack1, out1, sp2, k1))) _
        rw [WP.spec_ok]
        simp only
        have hmk : ∀ y, mk (seen.set i2 gen) gen y ↔ mk seen gen y ∨ y = v.val := by
          intro y; rw [mk_set seen gen i2 hi2len, hi2]
        have hol : vals (out1.val.take k1.val) = vals (out.val.take k.val) ++ [v.val] := by
          rw [hk1, hot]; simp
        have hvsrc : v.val ≠ src := fun h => hnm (h ▸ hI.srcm)
        refine ⟨⟨by rw [Slice.set_length]; exact hI.len, ?_, (hmk src).mpr (Or.inl hI.srcm),
          h2, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro y z hz
          rw [Slice.set_val_eq, List.getElem?_set] at hz
          split_ifs at hz with hy
          · simp at hz; rw [← hz]
          · exact hI.le y z hz
        · intro w hw
          rw [h3] at hw
          rcases List.mem_append.mp hw with hw | hw
          · exact hI.stk w (by rw [hst]; simp [hw])
          · exact ⟨hG.bnd _ hvn.1 _ hw, Relation.TransGen.tail hvn.2 hw⟩
        · rw [hol, List.nodup_append]
          refine ⟨hI.nodup, by simp, ?_⟩
          intro a ha b hb; simp at hb; subst hb
          intro hab; subst hab
          exact hnm ((hI.recd _).mp ha).2.1
        · intro y
          rw [hol, List.mem_append, hI.recd, hmk]
          constructor
          · rintro (⟨h1, h2, h3⟩ | h)
            · exact ⟨h1, Or.inl h2, h3⟩
            · simp at h; subst h; exact ⟨hvn.1, Or.inr rfl, hvsrc⟩
          · rintro ⟨h1, h2 | h2, h3⟩
            · exact Or.inl ⟨h1, h2, h3⟩
            · subst h2; exact Or.inr (by simp)
        · intro y hy
          rw [hol] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hI.recR y hy
          · simp at hy; subst hy; exact hvn.2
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

end FlatCore
