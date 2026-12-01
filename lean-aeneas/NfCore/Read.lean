import NfCore.Gen.Nfcore
import NfCore.Exact

/-!
# The source clauses of the interned atoms (`nfcore`'s input boundary)

`readC atoms b0 b1 h1` is the common-source clause (`FCL`) that the atom
rows `atoms[b0..b1] → atoms[b1..h1]` stand for (module note of
`engine/src/nfcore.rs`): a variable `v` is `FTerm.var v`, `f(v)` is
`FTerm.app f (.var v)`, any other term `FTerm.const 0`, an atom of another
kind `FLit.eq (.const 0) (.const 0)`. Only clauses the recogniser accepts
matter below, and those contain neither of the two fallbacks.
-/

namespace NfCore

open Aeneas Aeneas.Std Result ControlFlow
open nfcore nfcore.nfcore
open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy

abbrev At := Array U32 8#usize

/-- Column `j` of an atom row, as a number. -/
def g (a : At) (j : Nat) : Nat := (a.val.getD j 0#u32).val

def readT (k x y : Nat) : FTerm :=
  if k = 0 then .var (x : Int) else if k = 1 then .app x (.var (y : Int)) else .const 0

def readA (a : At) : FLit :=
  if g a 0 = 0 then .P (.concept (g a 1) (readT (g a 2) (g a 3) (g a 4)))
  else if g a 0 = 1 then
    .P (.role (g a 1) (readT (g a 2) (g a 3) (g a 4)) (readT (g a 5) (g a 6) (g a 7)))
  else .eq (.const 0) (.const 0)

/-- The rows `lo..hi`. -/
def seg {α : Type} (l : List α) (lo hi : Nat) : List α := (l.drop lo).take (hi - lo)

def readC (atoms : List At) (b0 b1 h1 : Nat) : FCL :=
  ⟨(seg atoms b0 b1).map readA, (seg atoms b1 h1).map readA⟩

/-- The concepts of a conjunction body. -/
def bodyIds (atoms : List At) (b0 b1 : Nat) : List Nat := (seg atoms b0 b1).map (g · 1)

theorem a8_get (a : At) (j : Usize) (n : Nat) (hjn : j.val = n) (hj : n < 8) :
    Array.index_usize a j ⦃ x => x.val = g a n ⦄ := by
  have hl : j.val < a.length := by have := a.property; simp [Array.length] at *; omega
  apply WP.spec_mono (Array.index_usize_spec a j hl)
  intro x hx; subst hjn; rw [hx, g, List.getD_eq_getElem]

@[step]
theorem nf_cv_spec (a : At) : nf_cv a ⦃ b => (b = true ↔ g a 0 = 0 ∧ g a 2 = 0) ⦄ := by
  unfold nf_cv
  apply WP.spec_bind (a8_get a 0#usize 0 rfl (by decide))
  intro i hi
  by_cases h : i = 0#u32
  · rw [if_pos h]
    apply WP.spec_bind (a8_get a 2#usize 2 rfl (by decide))
    intro i1 hi1
    rw [WP.spec_ok]
    have : i.val = 0 := by rw [h]; rfl
    simp only [decide_eq_true_eq]
    constructor
    · intro e; subst e; exact ⟨by rw [← hi]; exact this, by rw [← hi1]; rfl⟩
    · intro ⟨_, h2⟩; apply UScalar.eq_of_val_eq; rw [hi1]; exact h2
  · rw [if_neg h, WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h0; exact absurd (UScalar.eq_of_val_eq (by rw [hi]; exact h0)) h

end NfCore
