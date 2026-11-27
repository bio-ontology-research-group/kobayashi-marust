import ContextCalculus.SRIQN.Procedure

/-!
# Streaming finite search

Core sizes and assignments are tried in order without materialising the
entire bounded range or the list of all functions on a core. The size
bound appears only in a proof argument; runtime uses the supplied guard.
-/
namespace ContextCalculus.SRIQN.Proc

def funsAny {α : Type} (L : List α) : (k : Nat) → ((Fin k → α) → Bool) → Bool
  | 0, accept => accept Fin.elim0
  | k + 1, accept => funsAny L k fun f => L.any fun x => accept (Fin.cons x f)

theorem funsAny_eq {α : Type} (L : List α) (k : Nat) (accept : (Fin k → α) → Bool) :
    funsAny L k accept = (funsL L k).any accept := by
  induction k with
  | zero => simp [funsAny, funsL]
  | succ k ih => simp [funsAny, funsL, ih, List.any_flatMap, List.any_map, Function.comp_def]

/-- The finite-bound witness is a proof and is erased from executable
code. In particular, callers can supply a bound too large to construct. -/
def streamSearch (guard accept : Nat → Bool)
    (hfinite : ∃ bound, ∀ j, guard j = true ↔ j < bound) (j : Nat) : Bool :=
  if hg : guard j = true then
    if accept j = true then true else streamSearch guard accept hfinite (j + 1)
  else false
termination_by hfinite.choose - j
decreasing_by
  have hlt := (hfinite.choose_spec j).1 hg
  omega

theorem streamSearch_iff (guard accept : Nat → Bool)
    (hfinite : ∃ bound, ∀ j, guard j = true ↔ j < bound) (j : Nat) :
    streamSearch guard accept hfinite j = true ↔
      ∃ k, j ≤ k ∧ guard k = true ∧ accept k = true := by
  rw [streamSearch]
  by_cases hg : guard j = true
  · rw [dif_pos hg]
    by_cases ha : accept j = true
    · simp only [if_pos ha, Bool.true_eq, true_iff]
      exact ⟨j, Nat.le_refl _, hg, ha⟩
    · rw [if_neg ha, streamSearch_iff guard accept hfinite (j + 1)]
      constructor
      · rintro ⟨k, hk, hgk, hak⟩
        exact ⟨k, by omega, hgk, hak⟩
      · rintro ⟨k, hk, hgk, hak⟩
        have hne : k ≠ j := by intro h; subst k; exact ha hak
        exact ⟨k, by omega, hgk, hak⟩
  · rw [dif_neg hg]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro k hk
    have hj : ¬ j < hfinite.choose := fun h => hg ((hfinite.choose_spec j).2 h)
    have hkg := (hfinite.choose_spec k).1 hk.2.1
    omega
termination_by hfinite.choose - j
decreasing_by
  have hlt := (hfinite.choose_spec j).1 hg
  omega

end ContextCalculus.SRIQN.Proc

#print axioms ContextCalculus.SRIQN.Proc.streamSearch_iff
