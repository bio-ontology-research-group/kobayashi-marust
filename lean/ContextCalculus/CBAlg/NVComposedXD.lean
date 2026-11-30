import ContextCalculus.CBAlg.ComposedXD
import ContextCalculus.CBAlg.NVGroundEqRoute

/-!
# Non-vacuity of the router with the gap declined

* `xg`: the source `xe` of `NVGroundEqRoute` (`A ⊑ ∃r.B`, `A ⊑ ∃r.C`,
  `A ⊑ ≤ 1 r.⊤`, `A(a)`) with `DifferentIndividuals(a, a)` added.
  **`nv_gap`**, **`nv_routeXD_decline`**: the router declines it (before,
  it went to `.ground`, whose hypothesis cannot hold for it).
* `xg0`: the ABox `A(a)` and `DifferentIndividuals(a, a)` without number
  restrictions; **`nv_routeXD_ground`**: the router sends it to `.ground`,
  so `routeXD_ground_noX` has a source to speak about.
* **`nv_composedXD`**: `km_composedXD_consistent` applies to `xe` with only
  the H5 route's hypotheses and publishes "consistent".
-/

namespace ContextCalculus.CBAlg.ComposedXD.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep
  Ground GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC EqRust GroundEqRoute FrontRIA FrontSRIQG NomNeg NomSRI NomSRIDiff FrontTrans
  EqProc ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE
  FrontSRIQX FrontSRIQXL ComposedXL GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI
  ComposedXR GroundEqRoute.NV ComposedXD

def xg : SrcX N3 N1 N1 := ⟨⟨⟨xO, GroundEqRoute.NV.xX, ⟨[], []⟩, GroundEqRoute.NV.xAb, [], [], [(0, 0)]⟩, []⟩, []⟩

def xg0 : SrcX N3 N1 N1 := ⟨⟨⟨[], [], ⟨[], []⟩, GroundEqRoute.NV.xAb, [], [], [(0, 0)]⟩, []⟩, []⟩

theorem nv_routeI_g : routeI xg.src = .ground := by
  have h1 : ¬ (TBoxOnly xg.src.base ∧ xg.src.sames = []) := fun h => by
    have := h.1.1; simp [xg, GroundEqRoute.NV.xAb] at this
  have h2 : ¬ PosOK xg.src := fun h => by have := h.2.2.1; simp [xg] at this
  unfold routeI; rw [if_neg h1, if_neg h2]

/-- **`xg` is in the gap.** -/
theorem nv_gap : GapRoute xg :=
  (gapRoute_iff xg).2 ⟨rfl, nv_routeI_g, by simp [xg, GroundEqRoute.NV.xX], Or.inr (Or.inr (Or.inl (by simp [xg])))⟩

/-- **The router declines `xg`.** -/
theorem nv_routeXD_decline : routeXD xg = .decline := routeXD_decline nv_gap

theorem nv_routeI_g0 : routeI xg0.src = .ground := by
  have h1 : ¬ (TBoxOnly xg0.src.base ∧ xg0.src.sames = []) := fun h => by
    have := h.1.1; simp [xg0, GroundEqRoute.NV.xAb] at this
  have h2 : ¬ PosOK xg0.src := fun h => by have := h.2.2.1; simp [xg0] at this
  unfold routeI; rw [if_neg h1, if_neg h2]

/-- **The router sends `xg0` to the ground run.** -/
theorem nv_routeXD_ground : routeXD xg0 = .xe (.xsc (.xs (.xn (.xr (.xa (.x .ground)))))) := by
  have hng : ¬ GapRoute xg0 := fun h => h.2.2.1 rfl
  have he : ¬ EqRoute xg0 := fun h => h.2.2.1 rfl
  have hc : ¬ AtlSCRoute xg0 := fun h => h.2.1.2.1 rfl
  have hs : ¬ AtlSRoute xg0 := fun h => h.2.2.1 rfl
  have ha : ¬ AtlRoute xg0 := fun h => h.2.2.1 rfl
  have hsa : ¬ SelfARoute xg0 := fun h => h.1 rfl
  have hsr : ¬ SelfRRoute xg0 := fun h => h.1 rfl
  have hpr : ¬ PosRoute xg0.src := fun h => by have := h.2.2.1; simp [xg0] at this
  rw [routeXD_xe hng]
  unfold routeXE routeXSC routeXS routeXN routeXR routeX routeP
  rw [if_neg he, if_neg hc, if_neg hs, if_neg ha, if_neg hsa, if_neg hsr, if_pos (show xg0.selfs = [] from rfl), nv_routeI_g0]
  simp [hpr]

/-- **`xe` is not declined, and the composed theorem applies to it.** -/
theorem nv_composedXD (ρ : N1 → N1) (hq : RepOK ρ xe.src) {encs : List (Enc N3 N1)}
    (t : Tune (fun _ => (0 : N3)) xIntro xRs encs (renS ρ xe.src.base)) (P : PosTune N3 N1 N1)
    (tq : TuneXQ xIntro xRs encs xe) (ta : TuneA xIntro xRs xe) (tr : TuneR xIntro xRs encs xe)
    (tn : TuneN xIntro xRs xe) (ts : TuneS xIntro xRs encs xe) (tc : TuneSC xIntro xRs encs xe) :
    (FConsistentX (fun _ => (0 : N3)) xe ↔ kmConsistentXD xe ρ t P tq ta tr tn ts tc tE) ∧
      kmConsistentXD xe ρ t P tq ta tr tn ts tc tE := by
  have hE : EqRoute xe := ⟨nv_routeI, nv_eqOK⟩
  have hng : ¬ GapRoute xe := fun h => h.2.2.2.2.2.2 hE
  have hne : ∀ {p : Prop}, ¬ EqRoute xe → p := fun h => absurd hE h
  have h := km_composedXD_consistent xe ρ hq t P tq ta tr tn ts tc tE
    (by rw [routeXD_xe hng]; exact fun h => RouteXD.noConfusion h)
    (by rw [routeXD_xe hng, nv_routeXE]; exact fun h => by cases h)
    hne (fun _ => hne) hne hne hne hne hne hne hne hne hne (fun _ => nv_eqHyp)
  exact ⟨h, h.1 nv_consistent⟩

end ContextCalculus.CBAlg.ComposedXD.NV
