import ContextCalculus.CBAlg.ComposedXS
import ContextCalculus.CBAlg.NVAtLeastSRI

/-!
# Non-vacuity of the router with at-least restrictions and an RBox

`nv_routeXS`: the source of `AtLeastSRI.NV` (`A ⊑ ∃t.∃t.C`, `Trans(t)`,
`t ⊑ r`, `∃r.C ⊑ D`, `D ⊑ ≥ 2 s.C`, ABox `t(a,b)`, `t(b,c)`, `C(c)`, `A(a)`)
is sent to the new route; `nv_atlSHyp`: every hypothesis of that route
holds, so `km_composedXS_entails` speaks about it.  That the run of the
route reports `A ⊑ D` on this instance is `AtLeastSRI.NV.nv_atlS_entails`
(stated there for a fixed interning; instantiating it through the router's
`TuneS` made the kernel run out of memory).
-/

namespace ContextCalculus.CBAlg.ComposedXS.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep
  Ground GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN AtLeastSRI ComposedXS
  FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV

set_option maxRecDepth 100000

attribute [local irreducible] Ground.gsaturate Ground.grun

def xs : SrcX N3 N3 (Fin 3) := ⟨⟨⟨sO, aX, sRb, tAb, [], [], []⟩, []⟩, []⟩

theorem xs_O : xs.src.base.O = sO := rfl
theorem xs_X : xs.src.base.X = aX := rfl
theorem xs_Rb : xs.src.base.Rb = sRb := rfl
theorem xs_Ab : xs.src.base.Ab = tAb := rfl

theorem nv_atlSOK : AtlSOK xs := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [xs_X]; simp [aX]
  · rw [xs_X]; exact a_atl
  · rw [xs_Rb]; simp [sRb]
  · rw [xs_Ab]; exact t_ab.1

theorem nv_routeI : routeI xs.src = .ground := by
  have h1 : ¬ (TBoxOnly xs.src.base ∧ xs.src.sames = []) := fun h => by
    have := h.1.1; rw [xs_Ab] at this; simp [tAb] at this
  have h2 : ¬ PosOK xs.src := fun h => by
    have := h.2.2.2.2.1
    rw [xs_X] at this
    exact this _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_routeXS : routeXS xs = .atlS := routeXS_atlS ⟨nv_routeI, nv_atlSOK⟩

variable (ts : TuneS sIntro sRs sEncs xs)

/-- **Every hypothesis of the new route holds** (for any interning and any
strict ground order). -/
theorem nv_atlSHyp (hirr : ∀ a, ¬ ts.ordG a a)
    (htr : ∀ a b c, ts.ordG a b → ts.ordG b c → ts.ordG a c) : AtlSHyp xs ts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hirr, htr⟩ <;>
    simp only [xs_O, xs_X, xs_Rb, xs_Ab]
  exacts [s_cov, s_neg, a_cg, a_ng, a_trAdm, a_enc, s_mirror, s_subT, s_inv, t_ab]


open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN in
/-- **The composed theorem applies to `xs` with only the new route's
hypotheses** (the other routes' hypotheses are guarded by `¬ AtlSRoute`),
for any tunes of the other routes. -/
theorem nv_composedXS (nom : Fin 3 → N3) (ρ : Fin 3 → Fin 3) (hq : RepOK ρ xs.src)
    (t : Tune nom sIntro sRs sEncs (renS ρ xs.src.base)) (P : PosTune N3 N3 (Fin 3))
    (tq : TuneXQ sIntro sRs sEncs xs) (ta : TuneA sIntro sRs xs) (tr : TuneR sIntro sRs sEncs xs)
    (tn : TuneN sIntro sRs xs)
    (hirr : ∀ a, ¬ ts.ordG a a) (htr : ∀ a b c, ts.ordG a b → ts.ordG b c → ts.ordG a c) :
    FConsistentX nom xs ↔ kmConsistentXS xs ρ t P tq ta tr tn ts := by
  have hne : ∀ {p : Prop}, ¬ AtlSRoute xs → p := fun h => absurd ⟨nv_routeI, nv_atlSOK⟩ h
  exact km_composedXS_consistent xs ρ hq t P tq ta tr tn ts
    (by rw [nv_routeXS]; exact fun h => RouteXS.noConfusion h) hne hne hne hne hne hne hne hne hne
    (fun _ => nv_atlSHyp ts hirr htr)

end ContextCalculus.CBAlg.ComposedXS.NV
