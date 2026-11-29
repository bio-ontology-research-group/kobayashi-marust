import ContextCalculus.CBAlg.ProvSuppK

/-!
# Non-vacuity of `provSupp_of_rpred`

Atoms `0 = A(x)`, `1 = C(o)`, `2 = B(o)` (ground), KM's order (`A(x)` below
the ground atoms, ground atoms incomparable).  The ground context holds
`→ C(o)` and `C(o) → B(o)`; the receiver provides both ground atoms
(`A(x) → C(o)`, `A(x) → B(o)`) and holds the r-Pred results `→ C(o)`,
`→ B(o)`.  `A(x)` is false, `C(o)` and `B(o)` true.  The support of `B(o)`
needs the induction: its ground support has the provided body atom `C(o)`.
-/

namespace ContextCalculus.CBAlg.NVProvSuppK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.ProvSuppK

abbrev isG : Fin 3 → Prop := fun a => a ≠ 0
abbrev lt : Fin 3 → Fin 3 → Prop := fun a b => a = 0 ∧ b ≠ 0
abbrev V : Fin 3 → Prop := fun a => a ≠ 0
abbrev eqA : Fin 3 → Prop := fun _ => False
abbrev rk : Fin 3 → ℕ := fun a => a.val

def pAC : PClause (Fin 3) := ⟨{0}, {1}⟩
def pAB : PClause (Fin 3) := ⟨{0}, {2}⟩
def pC : PClause (Fin 3) := ⟨∅, {1}⟩
def pB : PClause (Fin 3) := ⟨∅, {2}⟩
def S : Finset (PClause (Fin 3)) := {pAC, pAB, pC, pB}

def gCB : PClause (Fin 3) := ⟨{1}, {2}⟩
def Sr : Finset (PClause (Fin 3)) := {pC, gCB}

theorem hsat : ∀ c ∈ S, c.sat V := by
  intro c hc _
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [pAC], by decide⟩
  · exact ⟨2, by simp [pAB], by decide⟩
  · exact ⟨1, by simp [pC], by decide⟩
  · exact ⟨2, by simp [pB], by decide⟩

theorem head_sub {free : Fin 3 → Prop} [DecidablePred free] {body head : Finset (Fin 3)}
    {prem : Fin 3 → PClause (Fin 3)} : head ⊆ (resA free body head prem).pos :=
  Finset.subset_union_right

theorem hrp : RPredCl (FreeK isG lt S) lt eqA S Sr := by
  intro d hd prem _
  simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact ⟨pC, by simp [S], by simp [pC], fun x hx => head_sub (by simpa [pC] using hx)⟩
  · exact ⟨pB, by simp [S], by simp [pB], fun x hx => head_sub (by simpa [pB, gCB] using hx)⟩

/-- `provSupp_of_rpred` applies (both supports rank-decreasing ground
supports, the one of `B(o)` with the provided body atom `C(o)`), the
receiver provides true ground atoms, and `ProvSupp` holds. -/
theorem nv_provSupp_rpred :
    ProvSupp isG lt S V ∧ (∃ a, isG a ∧ V a ∧ ∃ d ∈ S, MaxA lt d a ∧ d.neg.Nonempty) ∧
      GSuppR isG rk Sr V 2 ∧ ¬ FreeK isG lt S 1 := by
  refine ⟨provSupp_of_rpred (eqA := eqA) rk hsat (fun _ h => h.elim) (fun a b ha _ h => ha h.1)
    (fun a _ _ ha _ h => absurd h.1 ha) hrp (fun a ha _ _ => Or.inr ?_), ⟨2, by decide, by decide,
      pAB, by simp [S], ⟨by simp [pAB], fun b _ h => absurd h.1 (by decide)⟩, ⟨0, by simp [pAB]⟩⟩,
    ⟨gCB, by simp [Sr], by simp [gCB], fun b hb => ?_, fun b hb => ?_, fun b hb hb2 => ?_⟩,
    fun hf => hf.2 pAC (by simp [S]) ⟨by simp [pAC], fun b _ h => absurd h.1 (by decide)⟩⟩
  · -- the two ground atoms
    match a, ha with
    | 1, _ => exact ⟨pC, by simp [Sr], by simp [pC], fun b hb => by
        simp [pC, lits] at hb; subst hb; decide, by simp [pC], fun b hb h => by
        simp [pC] at hb; exact absurd hb h⟩
    | 2, _ => exact ⟨gCB, by simp [Sr], by simp [gCB], fun b hb => by
        simp [gCB, lits] at hb; rcases hb with rfl | rfl <;> decide, fun b hb => by
        simp [gCB] at hb; subst hb; exact ⟨by decide, by decide⟩, fun b hb h => by
        simp [gCB] at hb; exact absurd hb h⟩
  · simp [gCB, lits] at hb; rcases hb with rfl | rfl <;> decide
  · simp [gCB] at hb; subst hb; exact ⟨by decide, by decide⟩
  · simp [gCB] at hb; exact absurd hb hb2

end ContextCalculus.CBAlg.NVProvSuppK
