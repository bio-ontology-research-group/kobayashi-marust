import ContextCalculus.CBAlg.ComposedXM
import ContextCalculus.CBAlg.GroundEqDiffN

/-!
# The router with `DifferentIndividuals`, no run condition

`routeXJ` (`.eqD`) and `routeXM` (`.eqDC`) take number restrictions with
`DifferentIndividuals` under the run condition that KM's final ground state
merges no individuals (`EqDHyp.run`, `EqDCHyp.run`), and `.eqD` reads its
answers off the run *without* the `a ≈ b → ⊥` clauses.  `routeXO` sends the
same sources to the same routes, read off KM's run *with* these clauses
(`GroundEqDiffRun.ksatD`), with no hypothesis on the run
(`GroundEqDiffN`): `.eqD` and `.eqDC` first, then `routeXM`.

* `routeXO`, `EqDHypN`, `EqDCHypN` (`SRIHyp`/`SRIHypC` and `TuneOKN`);
* **`km_composedXO_entails`**, **`km_composedXO_consistent`**;
* non-vacuity (`NV`): the probe of section 4.64 *with* its role assertion
  and `DifferentIndividuals(a, c)` (`xjr`: the case the run condition was
  about), and `ComposedXM.NV.xm`.
-/

namespace ContextCalculus.CBAlg.ComposedXO

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP ComposedXC GroundEqSRI GroundEqRun
  ComposedXH GroundEqDiff ComposedXJ GroundEqSRIC ComposedXK GroundEqDiffRun GroundEqDiffK
  GroundEqDiffC ComposedXM GroundEqDiffN

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

inductive RouteXO | xm : RouteXM → RouteXO | eqD | eqDC

variable (nom : Ind → CN)

open Classical in
/-- **The router**: `.eqD`, then `.eqDC`, then `routeXM`. -/
noncomputable def routeXO [Fintype Ind] (s : SrcX CN RN Ind) : RouteXO :=
  if EqDRoute s then .eqD else if EqDCRoute s then .eqDC else .xm (routeXM nom s)

theorem routeXO_eqD [Fintype Ind] {s : SrcX CN RN Ind} (h : EqDRoute s) : routeXO nom s = .eqD := by
  unfold routeXO; rw [if_pos h]

theorem routeXO_eqDC [Fintype Ind] {s : SrcX CN RN Ind} (h : EqDCRoute s) :
    routeXO nom s = .eqDC := by
  unfold routeXO; rw [if_neg (not_eqD_of_eqDC h), if_pos h]

theorem routeXO_xm [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ EqDRoute s) (h' : ¬ EqDCRoute s) :
    routeXO nom s = .xm (routeXM nom s) := by
  unfold routeXO; rw [if_neg h, if_neg h']

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun GroundEqDiffRun.ksatD
  GroundEqDiffRun.runKD GroundEqRun.ksat GroundEqRun.runK

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- KM's state on `.eqD`: the run of `.eqS` with the `DifferentIndividuals`
clauses. -/
noncomputable abbrev runXO (s : SrcX CN RN Ind) (th : TuneXH intro rs encs s) :=
  ksatDS (intro := intro) (rs := rs) (encs := encs) s.src.base.O s.src.base.X s.src.base.Ab th
    s.src.base.diffs

/-- The hypotheses of `.eqD`: no run condition. -/
structure EqDHypN (s : SrcX CN RN Ind) (th : TuneXH intro rs encs s) : Prop where
  sri : SRIHyp intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOKN th

/-- The hypotheses of `.eqDC`: no run condition. -/
structure EqDCHypN (s : SrcX CN RN Ind) (tk : TuneXK intro rs encs s) : Prop where
  sri : SRIHypC intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOKN tk

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXO (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) (A B : CN) : Prop :=
  match routeXO nom s with
  | .eqD =>
    PClause.bot ∈ (runXO s th).1 ∨
      PClause.bot ∈ (runXO s th).2
        (.inl (some (GroundEqSRI.sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (GroundEqSRI.sname intro rs encs s.src.base.O s.src.base.X
          s.src.base.Ab B)) none) ∈
        (runXO s th).2 (.inl (some (GroundEqSRI.sname intro rs encs s.src.base.O s.src.base.X
          s.src.base.Ab A)))
  | .eqDC =>
    PClause.bot ∈ (runXM s tk).1 ∨
      PClause.bot ∈ (runXM s tk).2
        (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXM s tk).2 (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xm _ => kmEntailsXM s ρ t P tq ta tr tn ts tc te th tk A B

/-- What is published for consistency. -/
def kmConsistentXO (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) : Prop :=
  match routeXO nom s with
  | .eqD => PClause.bot ∉ (runXO s th).1
  | .eqDC => PClause.bot ∉ (runXM s tk).1
  | .xm _ => kmConsistentXM s ρ t P tq ta tr tn ts tc te th tk

/-- **All CB routes, `DifferentIndividuals` with merged individuals,
subsumption.** -/
theorem km_composedXO_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s) {A B : CN}
    (hC : ¬ EqDRoute s → ¬ EqDCRoute s →
      (FEntailsX nom s A B ↔ kmEntailsXM s ρ t P tq ta tr tn ts tc te th tk A B))
    (hD : EqDRoute s → EqDHypN s th) (hDC : EqDCRoute s → EqDCHypN s tk) :
    FEntailsX nom s A B ↔ kmEntailsXO s ρ t P tq ta tr tn ts tc te th tk A B := by
  unfold kmEntailsXO
  by_cases hr : EqDRoute s
  · have H := hD hr
    rw [routeXO_eqD nom hr]
    have hE : FEntailsX nom s A B ↔ ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
        DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs →
          ∀ d, I.conc A d → I.conc B d :=
      ⟨fun hE D I ind hm => hE D I ind ((fmodelX_eqD nom hr.2 I ind).2 hm),
        fun hE D I ind hm => hE D I ind ((fmodelX_eqD nom hr.2 I ind).1 hm)⟩
    rw [hE]
    exact km_eqDN_entails_iff H.sri hr.2.2.2.2.2.2.1 H.tune A B
  by_cases hr' : EqDCRoute s
  · have H := hDC hr'
    rw [routeXO_eqDC nom hr']
    have hE : FEntailsX nom s A B ↔ ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
        DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs →
          ∀ d, I.conc A d → I.conc B d :=
      ⟨fun hE D I ind hm => hE D I ind ((fmodelX_eqDC nom hr'.2 I ind).2 hm),
        fun hE D I ind hm => hE D I ind ((fmodelX_eqDC nom hr'.2 I ind).1 hm)⟩
    rw [hE]
    exact km_eqDCN_entails_iff H.sri hr'.2.2.2.2.2.2.1 H.tune A B
  · rw [routeXO_xm nom hr hr']
    exact hC hr hr'

/-- **All CB routes, `DifferentIndividuals` with merged individuals,
consistency.** -/
theorem km_composedXO_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s)
    (hC : ¬ EqDRoute s → ¬ EqDCRoute s →
      (FConsistentX nom s ↔ kmConsistentXM s ρ t P tq ta tr tn ts tc te th tk))
    (hD : EqDRoute s → EqDHypN s th) (hDC : EqDCRoute s → EqDCHypN s tk) :
    FConsistentX nom s ↔ kmConsistentXO s ρ t P tq ta tr tn ts tc te th tk := by
  unfold kmConsistentXO
  by_cases hr : EqDRoute s
  · have H := hD hr
    rw [routeXO_eqD nom hr, fconsistentX_eqD nom hr]
    exact km_eqDN_consistent_iff H.sri hr.2.2.2.2.2.2.1 H.tune
  by_cases hr' : EqDCRoute s
  · have H := hDC hr'
    rw [routeXO_eqDC nom hr', fconsistentX_eqDC nom hr']
    exact km_eqDCN_consistent_iff H.sri hr'.2.2.2.2.2.2.1 H.tune
  · rw [routeXO_xm nom hr hr']
    exact hC hr hr'

end EndToEnd

/-! ## Non-vacuity -/

namespace NV

open FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV ComposedXH.NV ComposedXJ.NV ComposedXM.NV

/-- The probe of section 4.64 **with its role assertion** and
`DifferentIndividuals(a, c)`: the run condition of `.eqD` was asked here. -/
def xjr : SrcX N3 N3 (Fin 3) := ⟨⟨⟨sO, hX, sRb, tAb, [], [], [(0, 2)]⟩, []⟩, []⟩

theorem xjr_ras : xjr.src.base.Ab.ras ≠ [] := by simp [xjr, tAb]

theorem nv_eqDOKr : EqDOK xjr := by
  refine ⟨rfl, by simp [xjr, hX], rfl, rfl, by simp [xjr], ?_, rfl, t_ab.1⟩
  intro p hp; simp only [xjr, List.mem_singleton] at hp; subst hp; decide

theorem nv_routeIr : routeI xjr.src = .ground := by
  have h1 : ¬ (TBoxOnly xjr.src.base ∧ xjr.src.sames = []) := fun h => by
    have := h.1.1; simp [xjr, tAb] at this
  have h2 : ¬ PosOK xjr.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_eqDRouter : EqDRoute xjr := ⟨nv_routeIr, nv_eqDOKr⟩

/-- **The router sends `xjr` to `.eqD`.** -/
theorem nv_routeXOr (nom : Fin 3 → N3) : routeXO nom xjr = .eqD := routeXO_eqD nom nv_eqDRouter

noncomputable abbrev tJr : ComposedXH.TuneXH sIntro sRs sEncs xjr := tuneO

/-- **Every hypothesis of `.eqD` holds for `xjr`**, which has a role
assertion. -/
theorem nv_eqDHypNr : EqDHypN (intro := sIntro) (rs := sRs) (encs := sEncs) xjr tJr :=
  ⟨nv_sriHyp, tuneOKN_O⟩

/-- **Every hypothesis of `.eqDC` holds for `xm`.** -/
theorem nv_eqDCHypN : EqDCHypN (intro := sIntro) (rs := sRs) (encs := sEncs) xm tM :=
  ⟨nv_sriHypM, tuneOKN_O⟩

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xjr` (a role assertion and
`DifferentIndividuals`) with only the hypotheses of `.eqD`**, for any tunes
of the other routes. -/
theorem nv_composedXOr (nom : Fin 3 → N3) (ρ : Fin 3 → Fin 3)
    (t : Tune nom sIntro sRs sEncs (renS ρ xjr.src.base)) (P : PosTune N3 N3 (Fin 3))
    (tq : TuneXQ sIntro sRs sEncs xjr) (ta : TuneA sIntro sRs xjr) (tr : TuneR sIntro sRs sEncs xjr)
    (tn : TuneN sIntro sRs xjr) (ts : TuneS sIntro sRs sEncs xjr) (tc : TuneSC sIntro sRs sEncs xjr)
    (te : TuneXE sIntro sRs xjr) (tk : TuneXK sIntro sRs sEncs xjr) (A B : N3) :
    (FEntailsX nom xjr A B ↔ kmEntailsXO xjr ρ t P tq ta tr tn ts tc te tJr tk A B) ∧
      (FConsistentX nom xjr ↔ kmConsistentXO xjr ρ t P tq ta tr tn ts tc te tJr tk) :=
  ⟨km_composedXO_entails xjr ρ t P tq ta tr tn ts tc te tJr tk (fun h => absurd nv_eqDRouter h)
      (fun _ => nv_eqDHypNr) (fun h => (not_eqD_of_eqDC h nv_eqDRouter).elim),
    km_composedXO_consistent xjr ρ t P tq ta tr tn ts tc te tJr tk (fun h => absurd nv_eqDRouter h)
      (fun _ => nv_eqDHypNr) (fun h => (not_eqD_of_eqDC h nv_eqDRouter).elim)⟩

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xm` with only the hypotheses of
`.eqDC`.** -/
theorem nv_composedXOm (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2)
    (t : Tune nom sIntro sRs sEncs (renS ρ xm.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xm) (ta : TuneA sIntro sRs xm) (tr : TuneR sIntro sRs sEncs xm)
    (tn : TuneN sIntro sRs xm) (ts : TuneS sIntro sRs sEncs xm) (tc : TuneSC sIntro sRs sEncs xm)
    (te : TuneXE sIntro sRs xm) (th : TuneXH sIntro sRs sEncs xm) (A B : N3) :
    (FEntailsX nom xm A B ↔ kmEntailsXO xm ρ t P tq ta tr tn ts tc te th tM A B) ∧
      (FConsistentX nom xm ↔ kmConsistentXO xm ρ t P tq ta tr tn ts tc te th tM) :=
  ⟨km_composedXO_entails xm ρ t P tq ta tr tn ts tc te th tM
      (fun _ h => absurd nv_eqDCRoute h) (fun h => absurd h (not_eqD_of_eqDC nv_eqDCRoute))
      (fun _ => nv_eqDCHypN),
    km_composedXO_consistent xm ρ t P tq ta tr tn ts tc te th tM
      (fun _ h => absurd nv_eqDCRoute h) (fun h => absurd h (not_eqD_of_eqDC nv_eqDCRoute))
      (fun _ => nv_eqDCHypN)⟩

end NV

end ContextCalculus.CBAlg.ComposedXO
