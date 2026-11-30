import ContextCalculus.CBAlg.GroundEqDiff
import ContextCalculus.CBAlg.NVComposedXH

/-!
# The router with number restrictions and `DifferentIndividuals`

`routeXJ` sends a source that the ground run would get with number
restrictions, `DifferentIndividuals` assertions between distinct names, any
RBox (the empty one included), class assertions of class names, and no
Self, nominals, negative or `SameIndividual` assertions (`EqDOK`) to the
route `.eqD`: KM's run with equality on `kmSG` and the facts (the run of
`.eqS`), whose `a ≈ b → ⊥` clauses are inert when the run merges no
individuals (`GroundEqDiff`).  Every other source goes where `routeXH`
sends it.

* `EqDOK`, `EqDRoute`, `routeXJ`; **`gap_of_eqD`**: these sources were
  declined before.
* **`km_composedXJ_entails`**, **`km_composedXJ_consistent`**: on `.eqD`
  under `EqDHyp` (`SRIHyp`, `TuneOK`, and, with role assertions, the run
  condition that KM's final ground state merges no individuals); elsewhere
  the statement of `km_composedXH_*` (hypothesis `hC`).
* Non-vacuity (`NV`): the probe of `ComposedXH.NV` without its role
  assertions, with `DifferentIndividuals(a, c)`: routed to `.eqD`, every
  hypothesis holds (no role assertion, so the run condition is
  `noind_of_noRas`), the composed theorem applies.
-/

namespace ContextCalculus.CBAlg.ComposedXJ

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP ComposedXC GroundEqSRI GroundEqRun
  ComposedXH GroundEqDiff

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Number restrictions with `DifferentIndividuals` between distinct names. -/
def EqDOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ s.src.base.S = [] ∧ s.src.base.negs = [] ∧
    s.src.base.diffs ≠ [] ∧ (∀ p ∈ s.src.base.diffs, p.1 ≠ p.2) ∧ s.src.sames = [] ∧
    ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def EqDRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ EqDOK s

/-- **The new route's sources were declined** by `routeXD`. -/
theorem gap_of_eqD {s : SrcX CN RN Ind} (h : EqDRoute s) : GapRoute s := by
  obtain ⟨hI, hs, hx, -, -, hd, -⟩ := h
  exact (gapRoute_iff s).2 ⟨hs, hI, hx, Or.inr (Or.inr (Or.inl hd))⟩

/-- The new route's sources are not on `.eqS` (that route asks for no
`DifferentIndividuals`). -/
theorem not_eqS_of_eqD {s : SrcX CN RN Ind} (h : EqDRoute s) : ¬ EqSRoute s :=
  fun h' => h.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1

inductive RouteXJ | xh : RouteXH → RouteXJ | eqD

variable (nom : Ind → CN)

open Classical in
/-- **The router with `DifferentIndividuals`**: the new route first, then
`routeXH`. -/
noncomputable def routeXJ [Fintype Ind] (s : SrcX CN RN Ind) : RouteXJ :=
  if EqDRoute s then .eqD else .xh (routeXH nom s)

theorem routeXJ_eqD [Fintype Ind] {s : SrcX CN RN Ind} (h : EqDRoute s) : routeXJ nom s = .eqD := by
  unfold routeXJ; rw [if_pos h]

theorem routeXJ_xh [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ EqDRoute s) :
    routeXJ nom s = .xh (routeXH nom s) := by
  unfold routeXJ; rw [if_neg h]

theorem fmodelX_eqD {s : SrcX CN RN Ind} (h : EqDOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔
      DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs := by
  obtain ⟨hx, -, hS, hn, -, -, hsa, -⟩ := h
  constructor
  · rintro ⟨⟨⟨hm, -, -, hd⟩, -⟩, -⟩
    exact ⟨hm, hd⟩
  · rintro ⟨hm, hd⟩
    refine ⟨⟨⟨hm, ?_, ?_, hd⟩, ?_⟩, ?_⟩
    · rw [NomNeg.NomOK, hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h
    · rw [hx]; intro _ h; cases h

theorem fconsistentX_eqD {s : SrcX CN RN Ind} (h : EqDRoute s) :
    FConsistentX nom s ↔ ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
      DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_eqD nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ h.2.2.2.2.2.1
    exact ⟨D, I, ind, ⟨ind p.1⟩, (fmodelX_eqD nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The hypotheses of the new route. -/
structure EqDHyp (s : SrcX CN RN Ind) (th : TuneXH intro rs encs s) : Prop where
  sri : SRIHyp intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOK th
  run : s.src.base.Ab.ras ≠ [] → GroundEqRole.NoIndK (runXH s th).1

theorem EqDHyp.noind {s : SrcX CN RN Ind} {th : TuneXH intro rs encs s} (H : EqDHyp s th) :
    GroundEqRole.NoIndK (runXH s th).1 := by
  by_cases hr : s.src.base.Ab.ras = []
  · exact noind_of_noRas H.tune hr
  · exact H.run hr

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXJ (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (A B : CN) : Prop :=
  match routeXJ nom s with
  | .eqD =>
    PClause.bot ∈ (runXH s th).1 ∨
      PClause.bot ∈ (runXH s th).2
        (.inl (some (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXH s th).2 (.inl (some (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xh _ => kmEntailsXH s ρ t P tq ta tr tn ts tc te th A B

/-- What is published for consistency. -/
def kmConsistentXJ (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s) : Prop :=
  match routeXJ nom s with
  | .eqD => PClause.bot ∉ (runXH s th).1
  | .xh _ => kmConsistentXH s ρ t P tq ta tr tn ts tc te th

/-- **All CB routes with `DifferentIndividuals`, subsumption.** -/
theorem km_composedXJ_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) {A B : CN}
    (hC : ¬ EqDRoute s → (FEntailsX nom s A B ↔ kmEntailsXH s ρ t P tq ta tr tn ts tc te th A B))
    (hH : EqDRoute s → EqDHyp s th) :
    FEntailsX nom s A B ↔ kmEntailsXJ s ρ t P tq ta tr tn ts tc te th A B := by
  unfold kmEntailsXJ
  by_cases hr : EqDRoute s
  · have H := hH hr
    rw [routeXJ_eqD nom hr]
    have hE : FEntailsX nom s A B ↔ ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
        DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs →
          ∀ d, I.conc A d → I.conc B d :=
      ⟨fun hE D I ind hm => hE D I ind ((fmodelX_eqD nom hr.2 I ind).2 hm),
        fun hE D I ind hm => hE D I ind ((fmodelX_eqD nom hr.2 I ind).1 hm)⟩
    rw [hE]
    convert km_eqD_entails_iff H.sri hr.2.2.2.2.2.2.1 H.tune H.noind A B using 4
  · rw [routeXJ_xh nom hr]
    exact hC hr

/-- **All CB routes with `DifferentIndividuals`, consistency.** -/
theorem km_composedXJ_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s)
    (hC : ¬ EqDRoute s → (FConsistentX nom s ↔ kmConsistentXH s ρ t P tq ta tr tn ts tc te th))
    (hH : EqDRoute s → EqDHyp s th) :
    FConsistentX nom s ↔ kmConsistentXJ s ρ t P tq ta tr tn ts tc te th := by
  unfold kmConsistentXJ
  by_cases hr : EqDRoute s
  · have H := hH hr
    rw [routeXJ_eqD nom hr, fconsistentX_eqD nom hr]
    convert km_eqD_consistent_iff H.sri hr.2.2.2.2.2.2.1 H.tune H.noind using 4
  · rw [routeXJ_xh nom hr]
    exact hC hr

end EndToEnd

/-! ## Non-vacuity -/

namespace NV

open FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV ComposedXH.NV

/-- The ABox of the probe without role assertions. -/
def dAb : ABox N3 N3 (Fin 3) := ⟨tAb.cas, []⟩

def xj : SrcX N3 N3 (Fin 3) := ⟨⟨⟨sO, hX, sRb, dAb, [], [], [(0, 2)]⟩, []⟩, []⟩

theorem d_ab : AtomicAB sRs dAb := ⟨t_ab.1, fun _ h => by cases h⟩

theorem nv_eqDOK : EqDOK xj := by
  refine ⟨rfl, by simp [xj, hX], rfl, rfl, by simp [xj], ?_, rfl, t_ab.1⟩
  intro p hp; simp only [xj, List.mem_singleton] at hp; subst hp; decide

theorem nv_routeI : routeI xj.src = .ground := by
  have h1 : ¬ (TBoxOnly xj.src.base ∧ xj.src.sames = []) := fun h => by
    have := h.1.1; simp [xj, dAb, tAb] at this
  have h2 : ¬ PosOK xj.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_eqDRoute : EqDRoute xj := ⟨nv_routeI, nv_eqDOK⟩

/-- **The router sends `xj` to the new route.** -/
theorem nv_routeXJ (nom : Fin 3 → N3) : routeXJ nom xj = .eqD := routeXJ_eqD nom nv_eqDRoute

/-- **`routeXD` declined `xj`.** -/
theorem nv_gapD : GapRoute xj := gap_of_eqD nv_eqDRoute

noncomputable abbrev tJ : ComposedXH.TuneXH sIntro sRs sEncs xj := tuneO

theorem nv_tuneJ : TuneOK tJ := tuneOKN_O.toTuneOK

theorem nv_sriJ :
    SRIHyp sIntro sRs sEncs xj.src.base.O xj.src.base.X xj.src.base.Rb xj.src.base.Ab :=
  ⟨nv_sriHyp.cov, nv_sriHyp.neg, nv_sriHyp.cg, nv_sriHyp.ng, nv_sriHyp.tr, nv_sriHyp.enc,
    nv_sriHyp.mir, nv_sriHyp.subT, nv_sriHyp.simple, nv_sriHyp.inv, d_ab⟩

/-- **Every hypothesis of the new route holds for `xj`** (no role
assertion: the run condition is not asked). -/
theorem nv_eqDHyp : EqDHyp (intro := sIntro) (rs := sRs) (encs := sEncs) xj tJ :=
  EqDHyp.mk nv_sriJ nv_tuneJ (fun h => absurd rfl h)

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xj` with only the new route's
hypotheses**, for any tunes of the other routes. -/
theorem nv_composedXJ (nom : Fin 3 → N3) (ρ : Fin 3 → Fin 3)
    (t : Tune nom sIntro sRs sEncs (renS ρ xj.src.base)) (P : PosTune N3 N3 (Fin 3))
    (tq : TuneXQ sIntro sRs sEncs xj) (ta : TuneA sIntro sRs xj) (tr : TuneR sIntro sRs sEncs xj)
    (tn : TuneN sIntro sRs xj) (ts : TuneS sIntro sRs sEncs xj) (tc : TuneSC sIntro sRs sEncs xj)
    (te : TuneXE sIntro sRs xj) (A B : N3) :
    (FEntailsX nom xj A B ↔ kmEntailsXJ xj ρ t P tq ta tr tn ts tc te tJ A B) ∧
      (FConsistentX nom xj ↔ kmConsistentXJ xj ρ t P tq ta tr tn ts tc te tJ) :=
  ⟨km_composedXJ_entails xj ρ t P tq ta tr tn ts tc te tJ (fun h => absurd nv_eqDRoute h)
      (fun _ => nv_eqDHyp),
    km_composedXJ_consistent xj ρ t P tq ta tr tn ts tc te tJ (fun h => absurd nv_eqDRoute h)
      (fun _ => nv_eqDHyp)⟩

end NV

end ContextCalculus.CBAlg.ComposedXJ
