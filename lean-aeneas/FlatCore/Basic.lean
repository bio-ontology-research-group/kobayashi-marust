import FlatCore.Gen.Flatcore
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Buffers and pushes of `flatcore.rs`

The searches keep their stack and their result in reused buffers with an
explicit depth: the abstract value of a buffer `b` at depth `i` is the list
`b.val.take i`. `buf_put_spec` and `push_succ_spec` say what one write and one
push of a successor list do to that list.
-/

namespace FlatCore

open Aeneas Aeneas.Std Result ControlFlow
open flatcore flatcore.flatcore

/-- The values of a list of `u32`. -/
def vals (l : List U32) : List Nat := l.map (·.val)

@[simp] theorem vals_nil : vals [] = [] := rfl
@[simp] theorem vals_append (a b : List U32) : vals (a ++ b) = vals a ++ vals b := by
  simp [vals]
@[simp] theorem vals_cons (x : U32) (b : List U32) : vals (x :: b) = x.val :: vals b := by
  simp [vals]

theorem take_succ_of_lt {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; rfl

/-- **One buffer write.** Writing `x` at depth `i ≤ len` gives the list
`take i ++ [x]` at depth `i + 1`; the buffer does not shrink. -/
theorem buf_put_spec (buf : alloc.vec.Vec U32) (i : Usize) (x : U32)
    (hi : i.val ≤ buf.length) (hmax : i.val < Usize.max) :
    WP.spec (flat_buf_put buf i x) fun b' =>
      b'.val.take (i.val + 1) = buf.val.take i.val ++ [x] ∧ i.val + 1 ≤ b'.length ∧
      buf.length ≤ b'.length := by
  unfold flat_buf_put
  by_cases h : i < alloc.vec.Vec.len buf
  · have h' : i.val < buf.length := by
      have : i.val < (alloc.vec.Vec.len buf).val := h
      rwa [alloc.vec.Vec.len_val] at this
    rw [if_pos h, alloc.vec.Vec.index_mut_slice_index]
    apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec buf i h')
    rintro ⟨y, back⟩ ⟨-, rfl⟩
    show WP.spec (ok (buf.set i x)) _
    rw [WP.spec_ok]
    have hl : (buf.set i x).val = buf.val.set i.val x := by simp [alloc.vec.Vec.set_val_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hl]
      have hlen : i.val < (buf.val.set i.val x).length := by simpa using h'
      rw [take_succ_of_lt _ _ hlen]
      simp [List.take_set, List.set_eq_of_length_le]
    · simp [hl]; omega
    · simp [hl]
  · have h' : i.val = buf.length := by
      have : ¬ i.val < (alloc.vec.Vec.len buf).val := h
      rw [alloc.vec.Vec.len_val] at this; omega
    rw [if_neg h]
    apply WP.spec_mono (alloc.vec.Vec.push_spec buf x (by have : buf.val.length = buf.length := rfl; omega))
    intro b' hb'
    have hlen : b'.length = buf.length + 1 := by
      show b'.val.length = _; rw [hb']; simp
    refine ⟨?_, by omega, by omega⟩
    rw [hb', h']
    simp

/-- **Push a successor list.** From index `i` of the slice `s` and depth
`sp`, the loop of `flat_push_succ` appends `s[i..]` to the stack list. -/
theorem push_succ_loop_spec (s : Slice U32) (stack : alloc.vec.Vec U32) (i sp : Usize)
    (hi : i.val ≤ s.length) (hsp : sp.val ≤ stack.length)
    (hmax : sp.val + (s.length - i.val) ≤ Usize.max) :
    WP.spec (flat_push_succ_loop stack s i sp) fun r =>
      r.1.val = sp.val + (s.length - i.val) ∧ r.1.val ≤ r.2.length ∧
      r.2.val.take r.1.val = stack.val.take sp.val ++ s.val.drop i.val := by
  unfold flat_push_succ_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize × Usize => s.length - p.2.1)
    (fun p => p.2.1.val ≤ s.length ∧ p.2.2.val ≤ p.1.length ∧
      p.2.2.val + (s.length - p.2.1.val) = sp.val + (s.length - i.val) ∧
      p.1.val.take p.2.2.val ++ s.val.drop p.2.1.val = stack.val.take sp.val ++ s.val.drop i.val)
  · rintro ⟨st, j, q⟩ ⟨hj, hq, hsum, hlist⟩
    simp only at hj hq hsum hlist ⊢
    unfold flat_push_succ_loop.body
    by_cases hlt : j < Slice.len s
    · have hlt' : j.val < s.length := by
        have : j.val < (Slice.len s).val := hlt
        rwa [Slice.len_val] at this
      rw [if_pos hlt]
      apply WP.spec_bind (Slice.index_usize_spec s j hlt')
      rintro x rfl
      apply WP.spec_bind (buf_put_spec st q _ hq (by omega))
      rintro st' ⟨htake, hlen, -⟩
      apply WP.spec_bind (Usize.add_spec (x := q) (y := 1#usize) (by simp; omega))
      rintro q' hq'
      apply WP.spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; scalar_tac))
      rintro j' hj'
      rw [WP.spec_ok]
      replace hq' : q'.val = q.val + 1 := by simpa using hq'
      replace hj' : j'.val = j.val + 1 := by simpa using hj'
      dsimp only
      simp only [alloc.vec.Vec.length, Slice.length] at *
      have hlt2 : j.val < s.val.length := hlt'
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      rw [hq', hj', htake, ← hlist, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hlt']
      rfl
    · have hge : ¬ j.val < s.length := by
        intro h; apply hlt
        show j.val < (Slice.len s).val; rw [Slice.len_val]; exact h
      rw [if_neg hlt, WP.spec_ok]
      have hj' : j.val = s.length := by omega
      simp only
      refine ⟨by omega, by omega, ?_⟩
      have : s.val.drop j.val = [] := by simp [hj']
      rw [this, List.append_nil] at hlist
      exact hlist
  · exact ⟨hi, hsp, rfl, rfl⟩

end FlatCore
