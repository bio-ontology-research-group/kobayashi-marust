import ContextCalculus.CBAlg.GroundEqRouteN
import ContextCalculus.CBAlg.NVGroundEqRoute

/-!
# Non-vacuity of the H5 route with merged individuals

The source `xm`: the ontology of `NVGroundEqRoute.xe` (`A ⊑ ∃r.B`,
`A ⊑ ∃r.C`, `A ⊑ ≤ 1 r.⊤`) with the class assertion `A(a)` and the **role
assertions** `r(a, b)`, `r(a, c)`: `b` and `c` must be merged (and with the
two successors of `a`), so this is a source where `GroundEqRoute.EqHyp.run`
asked for a run without merges.

* `nv_routeXE_m`: the router sends `xm` to the new route `.eq`;
* `tM := tuneO`, **`nv_eqHypN`**: every hypothesis of the new route without
  a run hypothesis holds, with KM's owner-major ranks (`tuneOKN_O`);
* `nv_consistent_m` (a two-element model: `a` in `A`, `b`, `c` and the
  successors one element in `B` and `C`), **`nv_eq_run_m`**: KM's saturated
  ground state for `xm` has no empty clause;
* **`nv_composedXEN`**: `km_composedXEN_consistent` applies to `xm` (which
  has role assertions) with only the new route's hypotheses, and publishes
  "consistent".
-/

namespace ContextCalculus.CBAlg.GroundEqRoute.NVM

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep
  Ground GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC EqRust GroundEqRoute FrontRIA FrontSRIQG NomNeg NomSRI NomSRIDiff FrontTrans
  EqProc ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE
  FrontSRIQX FrontSRIQXL ComposedXL GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI
  ComposedXR GroundEqRoute.NV

def xmAb : ABox N3 N1 N3 := ⟨[(.atom 0, 0)], [(.name 0, 0, 1), (.name 0, 0, 2)]⟩

def xm : SrcX N3 N1 N3 := ⟨⟨⟨NV.xO, NV.xX, ⟨[], []⟩, xmAb, [], [], []⟩, []⟩, []⟩

theorem xm_ras : xm.src.base.Ab.ras ≠ [] := by simp [xm, xmAb]

theorem nv_eqOK_m : EqOK xm := by
  refine ⟨rfl, by simp [xm, NV.xX], fun h => ?_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n, A, r, C, h⟩ := h _ (List.mem_singleton_self _)
  cases h

theorem nv_routeI_m : routeI xm.src = .ground := by
  have h1 : ¬ (TBoxOnly xm.src.base ∧ xm.src.sames = []) := fun h => by
    have := h.1.1; simp [xm, xmAb] at this
  have h2 : ¬ PosOK xm.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

/-- **The router sends `xm` to the new route.** -/
theorem nv_routeXE_m : routeXE xm = .eq := routeXE_eq ⟨nv_routeI_m, nv_eqOK_m⟩

/-- The tune: KM's owner-major ranks. -/
noncomputable def tM : TuneXE NV.xIntro NV.xRs xm := tuneO

/-- **Every hypothesis of the new route (without a run hypothesis) holds for
`xm`.** -/
theorem nv_eqHypN : EqHypN xm tM := by
  refine ⟨?_, ?_, ?_, ?_, ?_, tuneOKN_O⟩
  · intro ax hax
    simp only [xm, NV.xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, ConOK, RoleOK]
  · intro ax hax
    simp only [xm, NV.xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, Front.NegOK]
  · intro ax hax
    simp only [xm, NV.xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax; simp [CovG, ConOK, RoleOK]
  · intro ax hax
    simp only [xm, NV.xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax; simp [NegG, Front.NegOK]
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [xm, xmAb, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; simp [nnf, ConOK]
    · simp only [xm, xmAb, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [RoleOK]

/-- `a` is `false`, `b`, `c` are `true`. -/
def xmInd : N3 → Bool := fun i => decide (i ≠ 0)

theorem nv_consistent_m : FConsistentX (fun _ => (0 : N3)) xm := by
  rw [fconsistentX_eq _ ⟨nv_routeI_m, nv_eqOK_m⟩]
  refine ⟨Bool, NV.xI, xmInd, ⟨⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, rmodel_nil _⟩,
    fun p hp => ?_, fun p hp => ?_, fun t ht => by cases ht⟩⟩
  · simp only [xm, NV.xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · intro d hd
      have hd' : d = false := by revert hd; simp [gext, NV.xI]
      exact ⟨true, (show d = false ∧ true = true from ⟨hd', rfl⟩), by simp [gext, NV.xI]⟩
    · intro d hd
      have hd' : d = false := by revert hd; simp [gext, NV.xI]
      exact ⟨true, (show d = false ∧ true = true from ⟨hd', rfl⟩), by simp [gext, NV.xI]⟩
  · simp only [xm, NV.xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax
    rintro d - ⟨s, hs, hr⟩
    have h0 := (hr 0).1
    have h1 := (hr 1).1
    simp only [evalR, NV.xI] at h0 h1
    exact absurd (hs (h0.2.trans h1.2.symm)) (by decide)
  · simp only [xm, xmAb, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; simp [gext, NV.xI, xmInd]
  · simp only [xm, xmAb, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [evalR, NV.xI, xmInd]

/-- **KM's saturated ground state for `xm` (with role assertions) has no
empty clause** (the H5 readout with merged individuals). -/
theorem nv_eq_run_m : PClause.bot ∉ (runXE xm tM).1 := by
  have H := nv_eqHypN
  have h := (eq_route_consistent_iffN H.cov H.neg H.cg H.ng H.ab H.tune).1
    ((fconsistentX_eq _ ⟨nv_routeI_m, nv_eqOK_m⟩).1 nv_consistent_m)
  convert h using 4

/-- **The composed theorem without a run hypothesis applies to `xm`**, a
source with role assertions, with only the new route's hypotheses, for any
tunes of the other routes, and publishes "consistent". -/
theorem nv_composedXEN (ρ : N3 → N3) (hq : RepOK ρ xm.src) {encs : List (Enc N3 N1)}
    (t : Tune (fun _ => (0 : N3)) NV.xIntro NV.xRs encs (renS ρ xm.src.base)) (P : PosTune N3 N1 N3)
    (tq : TuneXQ NV.xIntro NV.xRs encs xm) (ta : TuneA NV.xIntro NV.xRs xm) (tr : TuneR NV.xIntro NV.xRs encs xm)
    (tn : TuneN NV.xIntro NV.xRs xm) (ts : TuneS NV.xIntro NV.xRs encs xm) (tc : TuneSC NV.xIntro NV.xRs encs xm) :
    xm.src.base.Ab.ras ≠ [] ∧
      (FConsistentX (fun _ => (0 : N3)) xm ↔ kmConsistentXE xm ρ t P tq ta tr tn ts tc tM) ∧
      kmConsistentXE xm ρ t P tq ta tr tn ts tc tM := by
  have hne : ∀ {p : Prop}, ¬ EqRoute xm → p := fun h => absurd ⟨nv_routeI_m, nv_eqOK_m⟩ h
  have h := km_composedXEN_consistent xm ρ hq t P tq ta tr tn ts tc tM
    (by rw [nv_routeXE_m]; exact fun h => RouteXE.noConfusion h) hne hne hne hne hne hne hne hne hne
    hne hne (fun _ => nv_eqHypN)
  exact ⟨xm_ras, h, h.1 nv_consistent_m⟩

end ContextCalculus.CBAlg.GroundEqRoute.NVM
