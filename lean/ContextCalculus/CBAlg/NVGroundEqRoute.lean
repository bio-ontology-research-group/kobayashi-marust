import ContextCalculus.CBAlg.GroundEqRoute

/-!
# Non-vacuity of the H5 route

The source `xe`: `A ⊑ ∃r.B`, `A ⊑ ∃r.C`, `A ⊑ ≤ 1 r.⊤` and the class
assertion `A(a)` (class names `A = 0`, `B = 1`, `C = 2`, one role, one
individual).  KM's ground context must merge the two successors of `a`
(`f₁(a) ≈ f₀(a)`); the source is consistent (one successor in `B ⊓ C`).

* `nv_eqOK`, `nv_routeI`, **`nv_routeXE`**: the router sends `xe` to the new
  route `.eq` (an at-most restriction, so no at-least route takes it).
* `tE`, **`nv_tuneOK`**: a tune of the route that meets `TuneOK` (interned
  ids by `Fintype.equivFin`, KM's ground ranks `gtrN`, `glrN`); in general
  `glrN_ord`.
* **`nv_eqHyp`**: every hypothesis of the new route holds for `xe` and `tE`
  (no role assertion, so no hypothesis on the run).
* `nv_consistent` (the source is consistent, a two-element model) and
  **`nv_eq_run`**: KM's saturated ground state for `xe` has no empty clause.
* **`nv_composedXE`**: `km_composedXE_consistent` applies to `xe` with only
  the new route's hypotheses (every other one is discharged because the
  route is `.eq`), for any choice of the other routes' tunes, and the
  published answer is "consistent".
-/

namespace ContextCalculus.CBAlg.GroundEqRoute.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep
  Ground GroundSRI Composed ComposedI ComposedX AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC EqRust GroundEqRoute FrontRIA FrontSRIQG NomNeg NomSRI NomSRIDiff FrontTrans
  EqProc ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE
  FrontSRIQX FrontSRIQXL ComposedXL GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI
  ComposedXR

abbrev N3 := Fin 3
abbrev N1 := Fin 1

def xO : List (Axiom N3 N1) :=
  [.sub (.atom 0) (.ex (.name 0) (.atom 1)), .sub (.atom 0) (.ex (.name 0) (.atom 2))]

def xX : List (CAxG N3 N1) := [.atMost 1 (.atom 0) (.name 0) .top]

def xAb : ABox N3 N1 N1 := ⟨[(.atom 0, 0)], []⟩

def xe : SrcX N3 N1 N1 := ⟨⟨⟨xO, xX, ⟨[], []⟩, xAb, [], [], []⟩, []⟩, []⟩

def xIntro : Concept N3 N1 → Bool := fun _ => true
def xRs : List N1 := []

theorem nv_eqOK : EqOK xe := by
  refine ⟨rfl, by simp [xe, xX], fun h => ?_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n, A, r, C, h⟩ := h _ (List.mem_singleton_self _)
  cases h

theorem nv_routeI : routeI xe.src = .ground := by
  have h1 : ¬ (TBoxOnly xe.src.base ∧ xe.src.sames = []) := fun h => by
    have := h.1.1; simp [xe, xAb] at this
  have h2 : ¬ PosOK xe.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

/-- **The router sends `xe` to the new route.** -/
theorem nv_routeXE : routeXE xe = .eq := routeXE_eq ⟨nv_routeI, nv_eqOK⟩

/-- A tune of the route: interned ids by enumeration, KM's ground ranks. -/
noncomputable def tE : TuneXE xIntro xRs xe :=
  ⟨fun x => (Fintype.equivFin _ x).val, fun x => (Fintype.equivFin _ x).val, gtrN, glrN⟩

theorem nv_tuneOK : TuneOK tE :=
  ⟨fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h),
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h), gtrN_inj, gtrN_low, glrN_ord⟩

/-- **Every hypothesis of the new route holds for `xe`.** -/
theorem nv_eqHyp : EqHyp xe tE := by
  refine ⟨?_, ?_, ?_, ?_, ?_, nv_tuneOK, fun h => absurd rfl h⟩
  · intro ax hax
    simp only [xe, xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, ConOK, RoleOK]
  · intro ax hax
    simp only [xe, xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl <;> simp [nnf, Front.NegOK]
  · intro ax hax
    simp only [xe, xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax; simp [CovG, ConOK, RoleOK]
  · intro ax hax
    simp only [xe, xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax; simp [NegG, Front.NegOK]
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [xe, xAb, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; simp [nnf, ConOK]
    · simp [xe, xAb] at hp

/-- The model: `a = false` in `A`, its one `r`-successor `true` in `B` and `C`. -/
def xI : DInterp N3 N1 Bool := ⟨fun A d => (A = 0 ∧ d = false) ∨ (A ≠ 0 ∧ d = true),
  fun _ d e => d = false ∧ e = true⟩

theorem nv_consistent : FConsistentX (fun _ => (0 : N3)) xe := by
  rw [fconsistentX_eq _ ⟨nv_routeI, nv_eqOK⟩]
  refine ⟨Bool, xI, fun _ => false, ⟨⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, rmodel_nil _⟩,
    fun p hp => ?_, fun p hp => ?_, fun t ht => by cases ht⟩⟩
  · simp only [xe, xO, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · intro d hd
      have hd' : d = false := by revert hd; simp [gext, xI]
      exact ⟨true, (show d = false ∧ true = true from ⟨hd', rfl⟩), by simp [gext, xI]⟩
    · intro d hd
      have hd' : d = false := by revert hd; simp [gext, xI]
      exact ⟨true, (show d = false ∧ true = true from ⟨hd', rfl⟩), by simp [gext, xI]⟩
  · simp only [xe, xX, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax
    rintro d - ⟨s, hs, hr⟩
    have h0 := (hr 0).1
    have h1 := (hr 1).1
    simp only [evalR, xI] at h0 h1
    exact absurd (hs (h0.2.trans h1.2.symm)) (by decide)
  · simp only [xe, xAb, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; simp [gext, xI]
  · simp [xe, xAb] at hp

/-- **KM's saturated ground state for `xe` has no empty clause** (the H5
readout, with the model above). -/
theorem nv_eq_run : PClause.bot ∉ (runXE xe tE).1 := by
  have H := nv_eqHyp
  have h := (eq_route_consistent_iff H.cov H.neg H.cg H.ng H.ab H.tune (fun h => absurd rfl h)).1
    ((fconsistentX_eq _ ⟨nv_routeI, nv_eqOK⟩).1 nv_consistent)
  convert h using 4

/-- **The composed theorem applies to `xe` with only the new route's
hypotheses**, for any tunes of the other routes, and publishes
"consistent". -/
theorem nv_composedXE (ρ : N1 → N1) (hq : RepOK ρ xe.src) {encs : List (Enc N3 N1)}
    (t : Tune (fun _ => (0 : N3)) xIntro xRs encs (renS ρ xe.src.base)) (P : PosTune N3 N1 N1)
    (tq : TuneXQ xIntro xRs encs xe) (ta : TuneA xIntro xRs xe) (tr : TuneR xIntro xRs encs xe)
    (tn : TuneN xIntro xRs xe) (ts : TuneS xIntro xRs encs xe) (tc : TuneSC xIntro xRs encs xe) :
    (FConsistentX (fun _ => (0 : N3)) xe ↔ kmConsistentXE xe ρ t P tq ta tr tn ts tc tE) ∧
      kmConsistentXE xe ρ t P tq ta tr tn ts tc tE := by
  have hne : ∀ {p : Prop}, ¬ EqRoute xe → p := fun h => absurd ⟨nv_routeI, nv_eqOK⟩ h
  have h := km_composedXE_consistent xe ρ hq t P tq ta tr tn ts tc tE
    (by rw [nv_routeXE]; exact fun h => RouteXE.noConfusion h) hne hne hne hne hne hne hne hne hne
    hne hne (fun _ => nv_eqHyp)
  exact ⟨h, h.1 nv_consistent⟩

end ContextCalculus.CBAlg.GroundEqRoute.NV
