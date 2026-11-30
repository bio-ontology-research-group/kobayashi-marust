import ContextCalculus.CBAlg.ComposedXC
import ContextCalculus.CBAlg.GroundEqSRI

/-!
# The router with at-most restrictions, an RBox and an ABox

`ComposedXD` declines (`GapRoute`) every source that the ground run would
get with a number restriction other than at-least together with an RBox:
no route was proved for it.  `GroundEqSRI` proves KM's run with equality on
KM's clauses with the marker encoding of the RBox (`kmSG`) and the ABox
facts (`trAS`).  `routeXH` sends those sources, when their class assertions
are of class names and they have no Self, nominals, negative or identity
assertions (`EqSOK`), to the new route `.eqS`, and every other source where
`routeXC` sends it.

* `EqSOK`, `EqSRoute`, `routeXH`; **`gap_of_eqS`**: the new route's sources
  were declined before.
* **`km_composedXH_entails`**, **`km_composedXH_consistent`**: on `.eqS`
  the source answer iff KM's ground run with equality (`kmS`, readout as on
  the RBox-free H5 route) under `EqSHyp` (`SRIHyp` and a tune meeting
  `TuneOKN`; no hypothesis on the run); off `.eqS` the statement of
  `km_composedXC_*` (taken as the hypothesis `hC`, which that theorem
  discharges under its own hypotheses).
-/

namespace ContextCalculus.CBAlg.ComposedXH

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP ComposedXC GroundEqSRI GroundEqRun

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with a number restriction other than at-least, an RBox and
individuals that the new route takes. -/
def EqSOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ ¬ AtLeastOnly s.src.base.X ∧ s.src.base.Rb ≠ ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = [] ∧
    ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def EqSRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ EqSOK s

/-- **The new route's sources were declined** by `routeXD`. -/
theorem gap_of_eqS {s : SrcX CN RN Ind} (h : EqSRoute s) : GapRoute s := by
  obtain ⟨hI, hs, hx, hal, hrb, -⟩ := h
  exact (gapRoute_iff s).2 ⟨hs, hI, hx, Or.inr (Or.inr (Or.inr (Or.inr ⟨hal, hrb⟩)))⟩

inductive RouteXH | xc : RouteXC → RouteXH | eqS

variable (nom : Ind → CN)

open Classical in
/-- **The router with at-most restrictions and an RBox**: the new route
first, then `routeXC`. -/
noncomputable def routeXH [Fintype Ind] (s : SrcX CN RN Ind) : RouteXH :=
  if EqSRoute s then .eqS else .xc (routeXC nom s)

theorem routeXH_eqS [Fintype Ind] {s : SrcX CN RN Ind} (h : EqSRoute s) : routeXH nom s = .eqS := by
  unfold routeXH; rw [if_pos h]

theorem routeXH_xc [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ EqSRoute s) :
    routeXH nom s = .xc (routeXC nom s) := by
  unfold routeXH; rw [if_neg h]

theorem fmodelX_eqS {s : SrcX CN RN Ind} (h : EqSOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGA I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  obtain ⟨hx, -, -, -, hS, hn, hd, hsa, -⟩ := h
  constructor
  · rintro ⟨⟨⟨hm, -, -, -⟩, -⟩, -⟩
    exact hm
  · intro hm
    refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [NomNeg.NomOK, hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h
    · rw [hx]; intro _ h; cases h

theorem fentailsX_eqS {s : SrcX CN RN Ind} (h : EqSOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eqS nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eqS nom h I ind).1 hm) d hA

theorem ind_of_eqS {s : SrcX CN RN Ind} (h : EqSRoute s) : Nonempty Ind := by
  obtain ⟨hg, -, -, -, -, hS, hn, hd, hsa, -⟩ := h
  have hT : ¬ TBoxOnly s.src.base := by
    intro hT; unfold routeI at hg; rw [if_pos ⟨hT, hsa⟩] at hg; cases hg
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_eqS {s : SrcX CN RN Ind} (h : EqSRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_eqS nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_eqS h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_eqS nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The engine's choices on the new route. -/
abbrev TuneXH (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) :=
  TuneE (SEF intro rs encs s.src.base.O s.src.base.X)
    (SEC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab)
    (SER intro rs encs s.src.base.O s.src.base.X s.src.base.Ab) Ind

noncomputable abbrev runXH (s : SrcX CN RN Ind) (th : TuneXH intro rs encs s) :=
  ksat (kmS intro rs encs s.src.base.O s.src.base.X s.src.base.Ab th)

/-- The hypotheses of the new route. -/
structure EqSHyp (s : SrcX CN RN Ind) (th : TuneXH intro rs encs s) : Prop where
  sri : SRIHyp intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOKN th

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXH (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (A B : CN) : Prop :=
  match routeXH nom s with
  | .eqS =>
    PClause.bot ∈ (runXH s th).1 ∨
      PClause.bot ∈ (runXH s th).2
        (.inl (some (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXH s th).2 (.inl (some (sname intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xc _ => kmEntailsXC s ρ t P tq ta tr tn ts tc te A B

/-- What is published for consistency. -/
def kmConsistentXH (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s) : Prop :=
  match routeXH nom s with
  | .eqS => PClause.bot ∉ (runXH s th).1
  | .xc _ => kmConsistentXC s ρ t P tq ta tr tn ts tc te

/-- **All CB routes with at-most restrictions and an RBox, subsumption.**
On the new route: the source answer iff the readout of KM's ground run with
equality on `kmSG` and the facts, under `EqSHyp`.  Elsewhere: the statement
of `km_composedXC_entails` (hypothesis `hC`). -/
theorem km_composedXH_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) {A B : CN}
    (hC : ¬ EqSRoute s → (FEntailsX nom s A B ↔ kmEntailsXC s ρ t P tq ta tr tn ts tc te A B))
    (hH : EqSRoute s → EqSHyp s th) :
    FEntailsX nom s A B ↔ kmEntailsXH s ρ t P tq ta tr tn ts tc te th A B := by
  unfold kmEntailsXH
  by_cases hr : EqSRoute s
  · have H := hH hr
    rw [routeXH_eqS nom hr, fentailsX_eqS nom hr.2]
    convert km_eqS_entails_iffN H.sri H.tune A B using 4
  · rw [routeXH_xc nom hr]
    exact hC hr

/-- **All CB routes with at-most restrictions and an RBox, consistency.** -/
theorem km_composedXH_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s)
    (hC : ¬ EqSRoute s → (FConsistentX nom s ↔ kmConsistentXC s ρ t P tq ta tr tn ts tc te))
    (hH : EqSRoute s → EqSHyp s th) :
    FConsistentX nom s ↔ kmConsistentXH s ρ t P tq ta tr tn ts tc te th := by
  unfold kmConsistentXH
  by_cases hr : EqSRoute s
  · have H := hH hr
    rw [routeXH_eqS nom hr, fconsistentX_eqS nom hr]
    convert km_eqS_consistent_iffN H.sri H.tune using 4
  · rw [routeXH_xc nom hr]
    exact hC hr

end EndToEnd

end ContextCalculus.CBAlg.ComposedXH
