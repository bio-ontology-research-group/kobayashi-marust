import ContextCalculus.CBAlg.FrontNom

/-!
# An inconsistency certificate for nominals

KM writes `{o}` as the proxy name `n` = `__nom__o`; the source semantics
(`FrontNom.NomS`) gives `n` exactly one element.  The soundness half of the
frontend check alone (`FrontCheck.model_of_dmodel`: a source model gives a
model of the clauses, the proxy keeping its extension) shows: if the clauses
make a proxy unsatisfiable, the source has no model.

* **`front_inconsistentNom`**: `frontOK`, a proxy `n` of `noms` without a
  definer and `Unsat O n` give `¬ DConsistentN S noms`; then every
  subsumption holds and the answer is "inconsistent".
* `front_inconsistentTNom`: the same over `FrontCheckT` (equality,
  transitivity).
* Non-vacuity: `nv_inconsistent` (the source `{o} ⊑ ⊥` with KM's clause
  `n(x) → ⊥`).
-/

namespace ContextCalculus.CBAlg.FrontNom

open ContextCalculus.CBAlg FrontCheck EqGlobal EqProc

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

theorem front_inconsistentNom {fi : FIn F Con Rol} (h : frontOK fi = true) {noms : List Con} {n : Con}
    (hn : n ∈ noms) (hpsi : fi.psi n = none) (hU : Unsat fi.O.toList n) :
    ¬ DConsistentN fi.S.toList noms := by
  rintro ⟨D, I, -, hI, hN⟩
  obtain ⟨d, hd, -⟩ := hN n hn
  exact hU D (jOf fi I) (model_of_dmodel fi h hI) d ((jOf_name fi I hpsi d).2 hd)

theorem front_inconsistentTNom {x : FInT F Con Rol} (h : frontOKT x = true) {noms : List Con} {n : Con}
    (hn : n ∈ noms) (hpsi : x.fi.psi n = none) (hU : UnsatE x.OE n) :
    ¬ ∃ (D : Type) (I : DI Con Rol D), Nonempty D ∧ DModelT I x.fi.S.toList x.Fs x.Ts ∧ NomS I noms := by
  rintro ⟨D, I, -, hI, hN⟩
  obtain ⟨d, hd, -⟩ := hN n hn
  exact hU D (jOf x.fi I) (modelT_of_dmodelT h hI) d ((jOf_name x.fi I hpsi d).2 hd)

namespace NVI

/-- `{o} ⊑ ⊥`: the proxy `n` = 0 and KM's clause `n(x) → ⊥`. -/
def nvI : FIn (Fin 1) (Fin 1) (Fin 1) where
  S := #[.sub (.atom 0) .bot]
  O := #[⟨[.cx 0], []⟩]
  psi := fun _ => none
  owner := fun _ => none
  shint := #[[0]]
  chint := #[[.cl 0]]
  fuel := 4

theorem nv_frontOK : frontOK nvI = true := by decide +kernel

theorem nv_unsat : Unsat nvI.O.toList 0 := by
  intro D I hI d hd
  obtain ⟨a, ha, -⟩ := hI ⟨[.cx 0], []⟩ (by simp [nvI]) d (fun _ => d) (by simpa [nvI, holdsO] using hd)
  simp at ha

theorem nv_inconsistent : ¬ DConsistentN nvI.S.toList [0] :=
  front_inconsistentNom nv_frontOK List.mem_cons_self rfl nv_unsat

end NVI

end ContextCalculus.CBAlg.FrontNom
