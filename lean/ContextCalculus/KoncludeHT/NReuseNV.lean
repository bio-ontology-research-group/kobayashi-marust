import ContextCalculus.KoncludeHT.NReuse
import ContextCalculus.KoncludeHT.NRExactNV

/-!
# Non-vacuity of the answer with told subsumers and model reuse

On the input of `NRExactNV` (TBox `A₀ ⊑ ≤1 R.A₁`, ABox `A₀(a₀)`, test
individual `1`), the answer with told subsumers and reuse of every
subject's model exists and every hypothesis of `rkanswer_reuse_exact`
holds.
-/

namespace ContextCalculus.KoncludeHT

variable {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
  (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem rkanswer_nonvacuous :
    ∃ u subs, RKAnswer oCnt [0, 1] aEx [] 1 [0, 1] (Refuted oCnt [0, 1] aEx [] 1) 0 u subs ∧
      (u = true ↔ OWL.Unsatisfiable (oCnt.toOWL cn rn inm aEx) (cn 0)) ∧
      (u = false → ∀ b ∈ [0, 1], subs b ↔ OWL.EntailsSub (oCnt.toOWL cn rn inm aEx) (cn 0) (cn b)) := by
  have hfresh : ∀ g ∈ oCnt.gcis, g.lhs.NoNom 1 ∧ g.rhs.NoNom 1 := by
    intro g hg; simp [oCnt] at hg; subst hg; simp [XC.NoNom]
  have hAj : aEx.FreshInd 1 := ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
  obtain ⟨u, subs, h⟩ := rkanswer_exists (a := 0) (E := []) (oCnt_frag [0, 1]) (j := 1) (by simp)
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) [0, 1]
    (Refuted oCnt [0, 1] aEx [] 1)
  exact ⟨u, subs, h, rkanswer_reuse_exact hcn hrn hinm (oCnt_frag [0, 1]) (by simp) hfresh hAj
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) h⟩

end ContextCalculus.KoncludeHT
