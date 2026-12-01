import ContextCalculus.KoncludeHT.NRKPSet
import ContextCalculus.KoncludeHT.NonVacuity

/-!
# Non-vacuity of the unconditional restricted-search theorems

The TBox `A₀ ⊑ ≤1 R.A₁` (a number restriction, so the earlier
`_noCount` theorems do not apply) with the ABox `A₀(a₀)`: every hypothesis
of `owl_rport_exact_full`, `owl_r_subsumption_exact` and `ranswer_exact`
holds, so the restricted search provably terminates there and decides
consistency and `A₀ ⊑ A₁` against OWL, and the KP-set answer for `A₀`
exists and is exact.
-/

namespace ContextCalculus.KoncludeHT

def oCnt : XTBox := ⟨[⟨.atom 0, .atMost 1 ⟨0, false⟩ (.atom 1)⟩], [], [], []⟩

theorem oCnt_ok (inds : List Nat) :
    ∀ d ∈ (XC.atom 0).xsubs oCnt.trans ++ (XC.atMost 1 ⟨0, false⟩ (.atom 1)).xsubs oCnt.trans,
      d.ShoiqOK (xtop oCnt) inds := by
  intro d hd
  simp [XC.xsubs] at hd
  rcases hd with rfl | rfl | rfl <;>
    exact ⟨trivial, fun _ _ _ _ R hR => by simp [xtop, oCnt] at hR, by simp, by simp⟩

theorem oCnt_frag (inds : List Nat) : oCnt.ShoiqFrag inds := ⟨rfl, by
  intro g hg d hd; simp [oCnt] at hg; subst hg; exact oCnt_ok inds d hd⟩

theorem aEx_ok (inds : List Nat) :
    ∀ e ∈ aEx.types.map (·.2) ++ [], ∀ d ∈ e.xsubs oCnt.trans, d.ShoiqOK (xtop oCnt) inds := by
  intro e he d hd
  simp [aEx] at he; subst he
  simp [XC.xsubs] at hd; subst hd
  exact ⟨trivial, by simp, by simp, by simp⟩

variable {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
  (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Non-vacuity of `owl_rport_exact_full`** with a number restriction. -/
theorem rport_exact_nonvacuous :
    Acc (fun S' S => RNextC (xtop oCnt) (nclFrag oCnt aEx [0] []) S S') (NS.init aEx [0]) ∧
    (RCloses (xtop oCnt) (nclFrag oCnt aEx [0] []) (NS.init aEx [0]) ↔
      OWL.Inconsistent (oCnt.toOWL cn rn inm aEx)) := by
  obtain ⟨h1, -, h3⟩ := owl_rport_exact_full (E := []) hcn hrn hinm (oCnt_frag [0]) (aEx_ok [0])
    (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) (i₀ := 0) (by simp)
  exact ⟨h1, h3⟩

include hcn hrn hinm in
/-- **Non-vacuity of `owl_r_subsumption_exact` and `ranswer_exact`** with a
number restriction (test individual `1`). -/
theorem r_subsumption_nonvacuous :
    (Acc (fun S' S => RNextC (xtop oCnt) (nclFrag oCnt (aAdd aEx 1 (subT 0 1)) [0, 1] []) S S')
      (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ∧
    (RCloses (xtop oCnt) (nclFrag oCnt (aAdd aEx 1 (subT 0 1)) [0, 1] [])
        (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ↔
      OWL.EntailsSub (oCnt.toOWL cn rn inm aEx) (cn 0) (cn 1))) ∧
    ∃ u subs, RAnswer oCnt [0, 1] aEx [] 1 [0, 1] 0 u subs ∧
      (u = true ↔ OWL.Unsatisfiable (oCnt.toOWL cn rn inm aEx) (cn 0)) ∧
      (u = false → ∀ b ∈ [0, 1], subs b ↔ OWL.EntailsSub (oCnt.toOWL cn rn inm aEx) (cn 0) (cn b)) := by
  have hfresh : ∀ g ∈ oCnt.gcis, g.lhs.NoNom 1 ∧ g.rhs.NoNom 1 := by
    intro g hg; simp [oCnt] at hg; subst hg; simp [XC.NoNom]
  have hAj : aEx.FreshInd 1 := ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
  refine ⟨owl_r_subsumption_exact hcn hrn hinm (oCnt_frag [0, 1]) (by simp) hfresh hAj
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]), ?_⟩
  obtain ⟨u, subs, h⟩ := ranswer_exists (a := 0) (E := []) (oCnt_frag [0, 1]) (j := 1) (by simp)
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) [0, 1]
  exact ⟨u, subs, h, ranswer_exact hcn hrn hinm (oCnt_frag [0, 1]) (by simp) hfresh hAj
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) h⟩

end ContextCalculus.KoncludeHT
