import ContextCalculus.CBAlg.ReadoutK

/-!
# Non-vacuity of `readout_of_rank`

Atoms `0 = A(x)` (the core), `1 = B(x)`, `2 = G(o)` (ground), ranked by
value.  The query context holds `→ A(x)`, `A(x) → B(x)`,
`A(x) ∧ G(o) → B(x)` (Hyper with a copied ground premise) and `→ G(o)`.
The body part of the old convention `hB` fails (the third clause has `B(x)`
maximal and the body `{A(x), G(o)}`), while `readout_of_rank` applies: the
candidate model makes `A(x)` and `B(x)` true, and the producing clause is
`A(x) → B(x)`.
-/

namespace ContextCalculus.CBAlg.NVReadoutK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.ReadoutK

abbrev rk : Fin 3 → ℕ := fun a => a.val
abbrev lt : Fin 3 → Fin 3 → Prop := fun a b => rk a < rk b

def cQ : PClause (Fin 3) := ⟨∅, {0}⟩
def cQB : PClause (Fin 3) := ⟨{0}, {1}⟩
def cQGB : PClause (Fin 3) := ⟨{0, 2}, {1}⟩
def cG : PClause (Fin 3) := ⟨∅, {2}⟩
def SQ : Finset (PClause (Fin 3)) := {cQ, cQB, cQGB, cG}


theorem vQ : ItrueOver rk SQ (fun _ => False) (fun _ => False) 0 := by
  rw [ItrueOver_def]
  refine Or.inr ⟨not_false, cQ, by simp [SQ], ⟨by simp [cQ], by simp [cQ], fun b hb hne => ?_⟩,
    by simp [cQ], fun b hb hne => ?_⟩
  · simp [cQ, lits] at hb; exact absurd hb hne
  · simp [cQ] at hb; exact absurd hb hne

theorem vB : ItrueOver rk SQ (fun _ => False) (fun _ => False) 1 := by
  rw [ItrueOver_def]
  refine Or.inr ⟨not_false, cQB, by simp [SQ], ⟨by simp [cQB], by simp [cQB], fun b hb hne => ?_⟩,
    fun b hb => ?_, fun b hb hne => ?_⟩
  · simp [cQB, lits] at hb; rcases hb with rfl | rfl
    · decide
    · exact absurd rfl hne
  · simp [cQB] at hb; subst hb; exact vQ
  · simp [cQB] at hb; exact absurd hb hne

/-- The old convention's body part fails, `readout_of_rank` gives the
readout clause. -/
theorem nv_readout_rank :
    (∃ c ∈ SQ, MaxA lt c 1 ∧ ¬ c.neg ⊆ {0}) ∧ ∃ c ∈ SQ, c.neg ⊆ {0} ∧ c.pos ⊆ {1} := by
  refine ⟨⟨cQGB, by simp [SQ], ⟨by simp [cQGB], fun b hb => ?_⟩, fun h => ?_⟩,
    readout_of_rank rk SQ (fun _ => False) (fun b hb => ?_) vQ vB⟩
  · simp [cQGB] at hb; subst hb; decide
  · have := h (show (2 : Fin 3) ∈ cQGB.neg by simp [cQGB]); simp at this
  · ext; simp only [rk] at hb; simp; omega

end ContextCalculus.CBAlg.NVReadoutK
