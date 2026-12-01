import ContextCalculus.CBAlg.FrontNom

/-!
# Query-relative nominal check (`FrontNomQ`)

`FrontNom` reads the names `τ n` of a proxy from the contexts whose core is
`{n(x)}` or empty and asks the run to be closed for `O` plus the uniformity
clauses `n(x) ∧ P(x) → ⊥` (`P ∉ τ n`).  That fails as soon as one context
holds `n(x)` with a further name, e.g. the successor `{n(x), W(x)}` of
`Q ⊑ ∃r.({o} ⊓ W)`, although `W(o)` holds in every model where `Q` is
nonempty.

Here `τ` is any choice of names, and `Op` holds, for every proxy `n` and
name `P`, the *forcing* clause `n(x) → P(x)` when `τ n P` and the uniformity
clause otherwise.  Every model of `Op` is then uniform on each proxy
(`unif_of_forcing`), so `NomOK` holds as soon as the clauses are merge-safe
and each proxy is satisfiable in `Op` (`NomOK.of_forcing`), and the readouts
`front_entailsNom`, `front_unsatNom`, `front_consistentNom` apply to this
`Op`.  No entailment of `τ` is needed.  The checker picks `τ` per query `A`
from the contexts reachable from `A`'s root and checks closure for that
`Op_A` on those contexts only (plus a root copy of a context of each proxy):
by `check_entails` for that snapshot, an entailment of the source is a unit
of `A`'s root, which is `A`'s published row.
-/

namespace ContextCalculus.CBAlg.FrontNom

open ContextCalculus.CBAlg

variable {F Con Rol : Type}

/-- The forcing clause `n(x) → P(x)`. -/
def fCl (n P : Con) : OClause F Con Rol := ⟨[.cx n], [.cx P]⟩

/-- **Uniformity from forcing and uniformity clauses.** -/
theorem unif_of_forcing {Op : List (OClause F Con Rol)} {n : Con} {τ : Con → Bool}
    (hF : ∀ P, τ P = true → fCl n P ∈ Op) (hU : ∀ P, τ P = false → uCl n P ∈ Op)
    {D : Type} (I : Interp F Con Rol D) (hI : Model I Op) : Unif I n τ := by
  intro d hd B
  cases hB : τ B with
  | true =>
    simp only [iff_true]
    obtain ⟨a, ha, hh⟩ := hI _ (hF B hB) d (fun _ => d) (by
      intro a ha
      simp only [fCl, List.mem_singleton] at ha
      subst ha
      exact hd)
    simp only [fCl, List.mem_singleton] at ha
    subst ha
    exact hh
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro hBd
    obtain ⟨a, ha, -⟩ := hI _ (hU B hB) d (fun _ => d) (by
      intro a ha
      simp only [uCl, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hd
      · exact hBd)
    simp [uCl] at ha

/-- `NomOK` for a clause set with forcing and uniformity clauses. -/
theorem NomOK.of_forcing (O0 Op : List (OClause F Con Rol)) (noms : List Con)
    (τ : Con → Con → Bool) (hsub : ∀ oc ∈ O0, oc ∈ Op) (hms : ∀ oc ∈ Op, msB oc = true)
    (hF : ∀ n ∈ noms, ∀ P, τ n P = true → fCl n P ∈ Op)
    (hU : ∀ n ∈ noms, ∀ P, τ n P = false → uCl n P ∈ Op)
    (hne : ∀ n ∈ noms, ¬ Unsat Op n) : NomOK O0 Op noms τ :=
  ⟨hsub, hms, fun _ I hI n hn => unif_of_forcing (hF n hn) (hU n hn) I hI, hne⟩

end ContextCalculus.CBAlg.FrontNom
