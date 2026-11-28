import ContextCalculus.KoncludeHT.RDisj
import ContextCalculus.KoncludeHT.NRExactNV

/-!
# Non-vacuity of the role-disjointness theorems

* `rdisj_nonvacuous`: TBox `A₀ ⊑ ≤1 R.A₁`, ABox `A₀(a₀)`, `Disjoint(R, S)`:
  every hypothesis of `owl_rdisj_exact` and `owl_rdisj_subsumption` holds.
* `rasym_closes`: ABox `R(a, b)`, `R(b, a)` with `Asymmetric(R)`, i.e. the
  pair `(R, R⁻)`: every hypothesis of `owl_rdisj_exact` holds, the search
  closes at once by the disjointness clash, so the OWL translation is
  inconsistent.
-/

namespace ContextCalculus.KoncludeHT

def rR : Role := ⟨0, false⟩
def rS : Role := ⟨1, false⟩

theorem simple_oCnt (r : Role) : Simple (xtop oCnt) r := by
  intro R hR; simp [xtop, oCnt] at hR

def aAsym : XABox := ⟨[], [(rR, 0, 1), (rR, 1, 0)], []⟩

variable {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
  (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Non-vacuity of `owl_rdisj_exact` and `owl_rdisj_subsumption`** with a
number restriction and a disjoint pair. -/
theorem rdisj_nonvacuous :
    (Acc (fun S' S => RNextD (xtop oCnt) (nclFrag oCnt aEx [0] []) [(rR, rS)] S S')
        (NS.init aEx [0]) ∧
      (RClosesD (xtop oCnt) (nclFrag oCnt aEx [0] []) [(rR, rS)] (NS.init aEx [0]) ↔
        OWL.Inconsistent (oCnt.toOWLRD cn rn inm aEx [(rR, rS)]))) ∧
    (RClosesD (xtop oCnt) (nclFrag oCnt (aAdd aEx 1 (subT 0 1)) [0, 1] []) [(rR, rS)]
        (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ↔
      OWL.EntailsSub (oCnt.toOWLRD cn rn inm aEx [(rR, rS)]) (cn 0) (cn 1)) := by
  have hs : ∀ p ∈ [(rR, rS)], Simple (xtop oCnt) p.1 ∧ Simple (xtop oCnt) p.2 :=
    fun p _ => ⟨simple_oCnt _, simple_oCnt _⟩
  obtain ⟨h1, -, h3⟩ := owl_rdisj_exact (E := []) hcn hrn hinm (oCnt_frag [0]) (aEx_ok [0])
    (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) (i₀ := 0) (by simp) hs
  have hfresh : ∀ g ∈ oCnt.gcis, g.lhs.NoNom 1 ∧ g.rhs.NoNom 1 := by
    intro g hg; simp [oCnt] at hg; subst hg; simp [XC.NoNom]
  have hAj : aEx.FreshInd 1 := ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
  obtain ⟨-, -, h4⟩ := owl_rdisj_subsumption hcn hrn hinm (oCnt_frag [0, 1]) (by simp) hfresh hAj
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) hs
  exact ⟨⟨h1, h3⟩, h4⟩

theorem indPos_ne : indPos 0 ≠ indPos 1 := by
  simp [indPos]

include hcn hrn hinm in
/-- **Asymmetry closes the search**: `R(a, b)`, `R(b, a)` and the pair
`(R, R⁻)`; the theorem applies and the OWL translation is inconsistent. -/
theorem rasym_closes :
    RClosesD (xtop oCnt) (nclFrag oCnt aAsym [0, 1] []) [(rR, rR.inverse)] (NS.init aAsym [0, 1]) ∧
      OWL.Inconsistent (oCnt.toOWLRD cn rn inm aAsym [(rR, rR.inverse)]) := by
  have hs : ∀ p ∈ [(rR, rR.inverse)], Simple (xtop oCnt) p.1 ∧ Simple (xtop oCnt) p.2 :=
    fun p _ => ⟨simple_oCnt _, simple_oCnt _⟩
  have hE : ∀ e ∈ aAsym.types.map (·.2) ++ [], ∀ d ∈ e.xsubs oCnt.trans,
      d.ShoiqOK (xtop oCnt) [0, 1] := by simp [aAsym]
  obtain ⟨-, -, h3⟩ := owl_rdisj_exact (E := []) hcn hrn hinm (oCnt_frag [0, 1]) hE
    (by simp [aAsym]) (by simp [aAsym]) (by simp [aAsym]) (i₀ := 0) (by simp) hs
  have hcl : RClosesD (xtop oCnt) (nclFrag oCnt aAsym [0, 1] []) [(rR, rR.inverse)]
      (NS.init aAsym [0, 1]) := by
    refine RClosesD.clash (Or.inr ⟨(rR, rR.inverse), by simp, indPos 0, indPos 1, ?_, ?_⟩)
    · refine ⟨by simp [NS.init], by simp [NS.init], Or.inr (Or.inr (Or.inl ⟨rR, ?_, .refl _⟩))⟩
      simp [NS.init, aAsym, indPos_ne]
    · refine ⟨by simp [NS.init], by simp [NS.init], Or.inr (Or.inr (Or.inl ⟨rR.inverse, ?_, .refl _⟩))⟩
      simp [NS.init, aAsym, indPos_ne, indPos_ne.symm]
  exact ⟨hcl, h3.1 hcl⟩

end ContextCalculus.KoncludeHT
