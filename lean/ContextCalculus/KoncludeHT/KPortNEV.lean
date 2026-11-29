import ContextCalculus.KoncludeHT.KPortNE
import ContextCalculus.KoncludeHT.NRExactNV

/-!
# Non-vacuity of the exactness theorems of the port search with nominals

The blocking `nkBV` (Konclude's test against an ancestor, without c-path
blocking by the parent) meets `NBAnc` and `NBValid` for every input
(`nkBV_anc`, `nkBV_valid`), and the input of `NRExactNV` (`A₀ ⊑ ≤1 R.A₁`,
`A₀(a₀)`) meets the side conditions, so `owl_kportN_exact` and
`owl_kportN_subsumption` apply there.
-/

namespace ContextCalculus.KoncludeHT

variable {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
  (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Non-vacuity of `owl_kportN_exact`.** -/
theorem kportN_exact_nonvacuous :
    Acc (fun S' S => BNextC (xtop oCnt) (KPStepN (nkBV (xtop oCnt)) (xtop oCnt)
      (nclFrag oCnt aEx [0] [])) S S') (NS.init aEx [0]) ∧
    (BCloses (xtop oCnt) (KPStepN (nkBV (xtop oCnt)) (xtop oCnt) (nclFrag oCnt aEx [0] []))
        (NS.init aEx [0]) ↔ OWL.Inconsistent (oCnt.toOWL cn rn inm aEx)) :=
  owl_kportN_exact (E := []) hcn hrn hinm (nkBV_anc _) (nkBV_valid _ _ _ _) (oCnt_frag [0])
    (aEx_ok [0]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) (i₀ := 0) (by simp)

include hcn hrn hinm in
/-- **Non-vacuity of `owl_kportN_subsumption`** (test individual `1`). -/
theorem kportN_subsumption_nonvacuous :
    Acc (fun S' S => BNextC (xtop oCnt) (KPStepN (nkBV (xtop oCnt)) (xtop oCnt)
      (nclFrag oCnt (aAdd aEx 1 (subT 0 1)) [0, 1] [])) S S')
      (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ∧
    (BCloses (xtop oCnt) (KPStepN (nkBV (xtop oCnt)) (xtop oCnt)
        (nclFrag oCnt (aAdd aEx 1 (subT 0 1)) [0, 1] []))
        (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ↔
      OWL.EntailsSub (oCnt.toOWL cn rn inm aEx) (cn 0) (cn 1)) := by
  have hfresh : ∀ g ∈ oCnt.gcis, g.lhs.NoNom 1 ∧ g.rhs.NoNom 1 := by
    intro g hg; simp [oCnt] at hg; subst hg; simp [XC.NoNom]
  have hAj : aEx.FreshInd 1 := ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
  exact owl_kportN_subsumption hcn hrn hinm (nkBV_anc _) (nkBV_valid _ _ _ _) (oCnt_frag [0, 1])
    (by simp) hfresh hAj (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx])

end ContextCalculus.KoncludeHT
