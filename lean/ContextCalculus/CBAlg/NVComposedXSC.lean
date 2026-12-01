import ContextCalculus.CBAlg.ComposedXSC
import ContextCalculus.CBAlg.NVAtLeastSRIC

/-!
# Non-vacuity of the router with complex class assertions

`nv_routeXSC`: the source of `AtLeastSRIC.NV` (the TBox, RBox and at-least
restriction of `AtLeastSRI.NV` with the ABox `t(a, b)`, `(∃t.C)(b)`,
`(¬D)(a)`) is sent to the new route `.atlSC` (`routeXS` would not send it to
`.atlS`: its class assertions are complex); `nv_atlSCHyp`: every hypothesis
of that route holds for any interning and strict ground order, so
`km_composedXSC_entails` speaks about it.  The run's verdict on this
instance (the empty clause in the ground context) is
`AtLeastSRIC.NV.nv_atlSC_bot`, for a fixed interning.
-/

namespace ContextCalculus.CBAlg.ComposedXSC.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep
  Ground GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC FrontSRIQ.NV AtLeastSRI.NV AtLeastSRIC.NV

set_option maxRecDepth 100000

attribute [local irreducible] Ground.gsaturate Ground.grun

def xsc : SrcX N3 N3 (Fin 2) := ⟨⟨⟨sO, aX, sRb, kAb, [], [], []⟩, []⟩, []⟩

theorem xsc_O : xsc.src.base.O = sO := rfl
theorem xsc_X : xsc.src.base.X = aX := rfl
theorem xsc_Rb : xsc.src.base.Rb = sRb := rfl
theorem xsc_Ab : xsc.src.base.Ab = kAb := rfl

theorem nv_atlSCOK : AtlSCOK xsc := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [xsc_X]; simp [aX]
  · rw [xsc_X]; exact a_atl
  · rw [xsc_Rb]; simp [sRb]

theorem nv_routeI : routeI xsc.src = .ground := by
  have h1 : ¬ (TBoxOnly xsc.src.base ∧ xsc.src.sames = []) := fun h => by
    have := h.1.1; rw [xsc_Ab] at this; simp [kAb] at this
  have h2 : ¬ PosOK xsc.src := fun h => by
    have := h.2.2.2.2.1
    rw [xsc_X] at this
    exact this _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

/-- `routeXS` does not take this source to `.atlS` (complex assertions). -/
theorem nv_not_atlS : ¬ AtlSRoute xsc := by
  rintro ⟨-, -, -, -, -, -, -, -, -, h⟩
  obtain ⟨A, hA⟩ := h (.ex (.name 0) (.atom 1), 1) (by simp [xsc_Ab, kAb])
  cases hA

/-- **The router sends the source to the new route.** -/
theorem nv_routeXSC : routeXSC xsc = .atlSC :=
  routeXSC_atlSC ⟨nv_routeI, nv_atlSCOK, nv_not_atlS⟩

variable (tc : TuneSC sIntro sRs sEncs xsc)

/-- **Every hypothesis of the new route holds** (for any interning and any
strict ground order). -/
theorem nv_atlSCHyp (hirr : ∀ a, ¬ tc.ordG a a)
    (htr : ∀ a b c, tc.ordG a b → tc.ordG b c → tc.ordG a c) : AtlSCHyp xsc tc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hirr, htr⟩ <;>
    simp only [xsc_O, xsc_X, xsc_Rb, xsc_Ab]
  exacts [s_cov, s_neg, a_cg, a_ng, k_trAdm, k_enc, s_mirror, s_subT, s_inv, k_ab]


open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN in
/-- **The composed theorem applies to `xsc` with only the new route's
hypotheses** (the other routes' hypotheses are guarded by `¬ AtlSCRoute`),
for any tunes of the other routes. -/
theorem nv_composedXSC (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2) (hq : RepOK ρ xsc.src)
    (t : Tune nom sIntro sRs sEncs (renS ρ xsc.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xsc) (ta : TuneA sIntro sRs xsc) (tr : TuneR sIntro sRs sEncs xsc)
    (tn : TuneN sIntro sRs xsc) (ts : TuneS sIntro sRs sEncs xsc)
    (hirr : ∀ a, ¬ tc.ordG a a) (htr : ∀ a b c, tc.ordG a b → tc.ordG b c → tc.ordG a c) :
    FConsistentX nom xsc ↔ kmConsistentXSC xsc ρ t P tq ta tr tn ts tc := by
  have hne : ∀ {p : Prop}, ¬ AtlSCRoute xsc → p := fun h =>
    absurd ⟨nv_routeI, nv_atlSCOK, nv_not_atlS⟩ h
  exact km_composedXSC_consistent xsc ρ hq t P tq ta tr tn ts tc
    (by rw [nv_routeXSC]; exact fun h => RouteXSC.noConfusion h) hne hne hne hne hne hne hne hne hne
    hne (fun _ => nv_atlSCHyp tc hirr htr)

end ContextCalculus.CBAlg.ComposedXSC.NV
