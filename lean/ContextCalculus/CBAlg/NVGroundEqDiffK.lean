import ContextCalculus.CBAlg.GroundEqDiffK
import ContextCalculus.CBAlg.ComposedXJ

/-!
# Non-vacuity of `GroundEqDiffK`

The probe of `ComposedXJ.NV` (the SRIQ probe with `D ⊑ ≤ 1 s.C`, no role
assertions, `DifferentIndividuals(a, c)`): every hypothesis of
`km_eqDK_consistent_iff` and `km_eqDK_entails_iff` holds (the run condition
by `noind_of_noRas`), so both theorems instantiate on KM's run with the
clause `a ≈ c → ⊥`.
-/

namespace ContextCalculus.CBAlg.GroundEqDiffK.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV
  ComposedXH.NV ComposedXJ.NV GroundEqDiff GroundEqSRI Front

set_option maxRecDepth 100000

attribute [local irreducible] Ground.gsaturate Ground.grun

theorem nv_diff : ∀ p ∈ xj.src.base.diffs, p.1 ≠ p.2 := by
  intro p hp; simp only [xj, List.mem_singleton] at hp; subst hp; decide

/-- **`km_eqDK_consistent_iff` instantiates on the probe.** -/
theorem nv_eqDK_consistent :
    (∃ (D : Type) (I : DInterp N3 N3 D) (ind : Fin 3 → D),
      DiffModel I ind xj.src.base.O xj.src.base.X xj.src.base.Rb xj.src.base.Ab xj.src.base.diffs) ↔
      PClause.bot ∉ (ksatDS (intro := sIntro) (rs := sRs) (encs := sEncs) xj.src.base.O xj.src.base.X
        xj.src.base.Ab tJ xj.src.base.diffs).1 :=
  km_eqDK_consistent_iff nv_sriJ nv_diff nv_tuneJ (noind_of_noRas nv_tuneJ rfl)

/-- **`km_eqDK_entails_iff` instantiates on the probe.** -/
theorem nv_eqDK_entails (A B : N3) :
    (∀ (D : Type) (I : DInterp N3 N3 D) (ind : Fin 3 → D),
      DiffModel I ind xj.src.base.O xj.src.base.X xj.src.base.Rb xj.src.base.Ab xj.src.base.diffs →
        ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatDS (intro := sIntro) (rs := sRs) (encs := sEncs) xj.src.base.O xj.src.base.X
          xj.src.base.Ab tJ xj.src.base.diffs).1 ∨
        PClause.bot ∈ (ksatDS (intro := sIntro) (rs := sRs) (encs := sEncs) xj.src.base.O xj.src.base.X
          xj.src.base.Ab tJ xj.src.base.diffs).2
          (.inl (some (sname sIntro sRs sEncs xj.src.base.O xj.src.base.X xj.src.base.Ab A))) ∨
        EqGlobal.unitG (.p (.c (sname sIntro sRs sEncs xj.src.base.O xj.src.base.X xj.src.base.Ab B)) none) ∈
          (ksatDS (intro := sIntro) (rs := sRs) (encs := sEncs) xj.src.base.O xj.src.base.X
            xj.src.base.Ab tJ xj.src.base.diffs).2
            (.inl (some (sname sIntro sRs sEncs xj.src.base.O xj.src.base.X xj.src.base.Ab A)))) :=
  km_eqDK_entails_iff nv_sriJ nv_diff nv_tuneJ (noind_of_noRas nv_tuneJ rfl) A B

end ContextCalculus.CBAlg.GroundEqDiffK.NV
