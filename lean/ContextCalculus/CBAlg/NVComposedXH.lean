import ContextCalculus.CBAlg.ComposedXH
import ContextCalculus.CBAlg.NVAtLeastSRI

/-!
# Non-vacuity of the route with at-most restrictions and an RBox

The SRIQ probe of `AtLeastSRI.NV` (`A ⊑ ∃t.∃t.C`, `Trans(t)`, `t ⊑ r`,
`∃r.C ⊑ D`, KM's `__trans__` and `__ria__` families, ABox `t(a, b)`,
`t(b, c)`, `C(c)`, `A(a)`) with the at-most restriction `D ⊑ ≤ 1 s.C` in
place of the at-least one.

* `nv_eqSOK`, `nv_routeI`, **`nv_routeXH`**: the router sends `xh` to the
  new route; **`nv_gap`**: `routeXD` declined it.
* **`nv_sriHyp`**, **`nv_eqSHyp`**: every hypothesis of the route holds,
  with KM's owner-major ranks as the tune (`tuneO`, `tuneOKN_O`).
* **`nv_eqS_entails`**: KM's ground run with equality on `kmSG` and the
  facts reports `A ⊑ D` (which needs the transitivity of `t`).
* **`nv_composedXH`**: `km_composedXH_entails` applies to `xh` with only the
  new route's hypotheses (the other routes' statement `hC` is discharged
  because the route is `.eqS`), and the published answer is `A ⊑ D`.
-/

namespace ContextCalculus.CBAlg.ComposedXH.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround FrontSRIQ.NV GroundSRI.NV
  AtLeastSRI AtLeastSRI.NV GroundEqRoute GroundEqSRI Composed ComposedI ComposedX ComposedXD

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

attribute [local irreducible] Ground.gsaturate Ground.grun

/-- `D ⊑ ≤ 1 s.C` on the third role. -/
def hX : List (CAxG N3 N3) := [.atMost 1 (.atom 2) (.name 2) (.atom 1)]

def xh : SrcX N3 N3 (Fin 3) := ⟨⟨⟨sO, hX, sRb, tAb, [], [], []⟩, []⟩, []⟩

theorem h_trG : trG sIntro sO sRs hX = Front.tr sIntro sO sRs := by
  simp [trG, hX, axDefs, defs]

theorem nv_eqSOK : EqSOK xh := by
  refine ⟨rfl, by simp [xh, hX], fun h => ?_, by simp [xh, sRb], rfl, rfl, rfl, rfl, t_ab.1⟩
  obtain ⟨n, A, r, C, h⟩ := h _ (List.mem_singleton_self _)
  cases h

theorem nv_routeI : routeI xh.src = .ground := by
  have h1 : ¬ (TBoxOnly xh.src.base ∧ xh.src.sames = []) := fun h => by
    have := h.1.1; simp [xh, tAb] at this
  have h2 : ¬ PosOK xh.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_eqSRoute : EqSRoute xh := ⟨nv_routeI, nv_eqSOK⟩

/-- **The router sends `xh` to the new route.** -/
theorem nv_routeXH (nom : Fin 3 → N3) : routeXH nom xh = .eqS := routeXH_eqS nom nv_eqSRoute

/-- **`routeXD` declined `xh`.** -/
theorem nv_gap : GapRoute xh := gap_of_eqS nv_eqSRoute

/-- **Every hypothesis of `km_eqS_*` holds for `xh`.** -/
theorem nv_sriHyp : SRIHyp sIntro sRs sEncs sO hX sRb tAb := by
  refine ⟨s_cov, s_neg, ?_, ?_, ?_, ?_, s_mirror, s_subT, ?_, s_inv, t_ab⟩
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax
    exact ⟨trivial, trivial, trivial⟩
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩
  · rw [h_trG]; exact s_trAdm
  · rw [h_trG]; exact s_enc
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax; exact s_simple

/-- KM's owner-major ranks as the route's tune. -/
noncomputable abbrev tH : ComposedXH.TuneXH sIntro sRs sEncs xh := tuneO

theorem nv_tuneH : TuneOKN tH := tuneOKN_O

theorem nv_sriHypX :
    SRIHyp sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Rb xh.src.base.Ab := nv_sriHyp

theorem nv_eqSHyp : EqSHyp (intro := sIntro) (rs := sRs) (encs := sEncs) xh tH :=
  EqSHyp.mk nv_sriHypX nv_tuneH

/-- `A ⊑ D` with the RBox, the at-most restriction and the ABox. -/
theorem h_entails : SGEntailsA sO hX sRb tAb [] 0 2 := by
  intro D I ind hI d hA
  exact t_entails D I ind ⟨⟨⟨hI.1.1.1, fun _ h => by cases h⟩, hI.1.2⟩, hI.2⟩ d hA

/-- **KM's ground run with equality reports `A ⊑ D`.** -/
theorem nv_eqS_entails :
    PClause.bot ∈ (GroundEqRun.ksat (kmS sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab tH)).1 ∨
      PClause.bot ∈ (GroundEqRun.ksat (kmS sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab tH)).2
        (.inl (some (sname sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab 0))) ∨
      EqGlobal.unitG (.p (.c (sname sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab 2)) none) ∈
        (GroundEqRun.ksat (kmS sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab tH)).2
          (.inl (some (sname sIntro sRs sEncs xh.src.base.O xh.src.base.X xh.src.base.Ab 0))) :=
  (km_eqS_entails_iffN nv_sriHypX nv_tuneH 0 2).1 h_entails

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xh` with only the new route's
hypotheses**, for any tunes of the other routes, and publishes `A ⊑ D`. -/
theorem nv_composedXH (nom : Fin 3 → N3) (ρ : Fin 3 → Fin 3)
    (t : Tune nom sIntro sRs sEncs (renS ρ xh.src.base)) (P : PosTune N3 N3 (Fin 3))
    (tq : TuneXQ sIntro sRs sEncs xh) (ta : TuneA sIntro sRs xh) (tr : TuneR sIntro sRs sEncs xh)
    (tn : TuneN sIntro sRs xh) (ts : TuneS sIntro sRs sEncs xh) (tc : TuneSC sIntro sRs sEncs xh)
    (te : TuneXE sIntro sRs xh) :
    (FEntailsX nom xh 0 2 ↔ kmEntailsXH xh ρ t P tq ta tr tn ts tc te tH 0 2) ∧
      kmEntailsXH xh ρ t P tq ta tr tn ts tc te tH 0 2 := by
  have h := km_composedXH_entails xh ρ t P tq ta tr tn ts tc te tH (A := 0) (B := 2)
    (fun h => absurd nv_eqSRoute h) (fun _ => nv_eqSHyp)
  exact ⟨h, h.1 ((fentailsX_eqS nom nv_eqSOK 0 2).2 h_entails)⟩

end ContextCalculus.CBAlg.ComposedXH.NV
