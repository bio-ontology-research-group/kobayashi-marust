import ContextCalculus.CBAlg.ComposedXJ
import ContextCalculus.CBAlg.GroundEqSRIC
import ContextCalculus.CBAlg.NVAtLeastSRIC

/-!
# The router with at-most restrictions, an RBox and complex class assertions

`routeXH` takes a source with a number restriction other than at-least, an
RBox and an ABox to `.eqS` only when its class assertions are of class
names; with a complex class assertion it is declined (`GapRoute`).
`GroundEqSRIC` proves KM's run with equality on `kmSGA` (the asserted
concepts' definers added). `routeXK` sends those sources (no Self,
nominals, negative or identity assertions; `EqSCOK`) to the new route
`.eqSC`, every other source where `routeXJ` sends it.

* `EqSCOK`, `EqSCRoute`, `routeXK`; **`gap_of_eqSC`**: these sources were
  declined.
* **`km_composedXK_entails`**, **`km_composedXK_consistent`**: on `.eqSC`
  the source answer iff the readout of KM's ground run with equality on
  `kmSGA` and the facts, under `EqSCHyp` (`SRIHypC` and a tune meeting
  `TuneOKN`; no hypothesis on the run); elsewhere the statement of
  `km_composedXJ_*` (hypothesis `hC`).
* Non-vacuity (`NV`): the SRIQ probe with `D ⊑ ≤ 1 s.C` (`ComposedXH.NV`)
  and the complex ABox `t(a, b)`, `(∃t.C)(b)`, `(¬D)(a)` of
  `AtLeastSRIC.NV`: routed to `.eqSC`, declined before, every hypothesis
  holds, KM's run holds the empty clause, and the composed theorem
  publishes "inconsistent".
-/

namespace ContextCalculus.CBAlg.ComposedXK

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP ComposedXC GroundEqSRI GroundEqRun
  ComposedXH GroundEqDiff ComposedXJ GroundEqSRIC

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with a number restriction other than at-least, an RBox, and a
complex class assertion. -/
def EqSCOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ ¬ AtLeastOnly s.src.base.X ∧ s.src.base.Rb ≠ ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = [] ∧
    ¬ ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def EqSCRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ EqSCOK s

/-- **The new route's sources were declined** by `routeXD`. -/
theorem gap_of_eqSC {s : SrcX CN RN Ind} (h : EqSCRoute s) : GapRoute s := by
  obtain ⟨hI, hs, hx, hal, hrb, -⟩ := h
  exact (gapRoute_iff s).2 ⟨hs, hI, hx, Or.inr (Or.inr (Or.inr (Or.inr ⟨hal, hrb⟩)))⟩

/-- Nor were they on `.eqS` or `.eqD` (both ask class-name assertions). -/
theorem not_eqS_of_eqSC {s : SrcX CN RN Ind} (h : EqSCRoute s) : ¬ EqSRoute s :=
  fun h' => h.2.2.2.2.2.2.2.2.2 h'.2.2.2.2.2.2.2.2.2

theorem not_eqD_of_eqSC {s : SrcX CN RN Ind} (h : EqSCRoute s) : ¬ EqDRoute s :=
  fun h' => h.2.2.2.2.2.2.2.2.2 h'.2.2.2.2.2.2.2.2

inductive RouteXK | xj : RouteXJ → RouteXK | eqSC

variable (nom : Ind → CN)

open Classical in
/-- **The router with complex class assertions next to at-most restrictions
and an RBox**: the new route first, then `routeXJ`. -/
noncomputable def routeXK [Fintype Ind] (s : SrcX CN RN Ind) : RouteXK :=
  if EqSCRoute s then .eqSC else .xj (routeXJ nom s)

theorem routeXK_eqSC [Fintype Ind] {s : SrcX CN RN Ind} (h : EqSCRoute s) : routeXK nom s = .eqSC := by
  unfold routeXK; rw [if_pos h]

theorem routeXK_xj [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ EqSCRoute s) :
    routeXK nom s = .xj (routeXJ nom s) := by
  unfold routeXK; rw [if_neg h]

theorem fmodelX_eqSC {s : SrcX CN RN Ind} (h : EqSCOK s) {D : Type} (I : DInterp CN RN D)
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

theorem fentailsX_eqSC {s : SrcX CN RN Ind} (h : EqSCOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eqSC nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eqSC nom h I ind).1 hm) d hA

theorem fconsistentX_eqSC {s : SrcX CN RN Ind} (h : EqSCRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_eqSC nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    have hne : s.src.base.Ab.cas ≠ [] := fun he => h.2.2.2.2.2.2.2.2.2 (by rw [he]; intro _ h; cases h)
    obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨D, I, ind, ⟨ind p.2⟩, (fmodelX_eqSC nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The engine's choices on the new route. -/
abbrev TuneXK (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) :=
  TuneE (SCF intro rs encs s.src.base.O s.src.base.X s.src.base.Ab)
    (SCC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab)
    (SCR intro rs encs s.src.base.O s.src.base.X s.src.base.Ab) Ind

noncomputable abbrev runXK (s : SrcX CN RN Ind) (tk : TuneXK intro rs encs s) :=
  ksat (kmSC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab tk)

/-- The hypotheses of the new route. -/
structure EqSCHyp (s : SrcX CN RN Ind) (tk : TuneXK intro rs encs s) : Prop where
  sri : SRIHypC intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOKN tk

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXK (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) (A B : CN) : Prop :=
  match routeXK nom s with
  | .eqSC =>
    PClause.bot ∈ (runXK s tk).1 ∨
      PClause.bot ∈ (runXK s tk).2
        (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXK s tk).2 (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xj _ => kmEntailsXJ s ρ t P tq ta tr tn ts tc te th A B

/-- What is published for consistency. -/
def kmConsistentXK (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) : Prop :=
  match routeXK nom s with
  | .eqSC => PClause.bot ∉ (runXK s tk).1
  | .xj _ => kmConsistentXJ s ρ t P tq ta tr tn ts tc te th

/-- **All CB routes with complex class assertions next to at-most
restrictions and an RBox, subsumption.** -/
theorem km_composedXK_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s) {A B : CN}
    (hC : ¬ EqSCRoute s → (FEntailsX nom s A B ↔ kmEntailsXJ s ρ t P tq ta tr tn ts tc te th A B))
    (hH : EqSCRoute s → EqSCHyp s tk) :
    FEntailsX nom s A B ↔ kmEntailsXK s ρ t P tq ta tr tn ts tc te th tk A B := by
  unfold kmEntailsXK
  by_cases hr : EqSCRoute s
  · have H := hH hr
    rw [routeXK_eqSC nom hr, fentailsX_eqSC nom hr.2]
    convert km_eqSC_entails_iffN H.sri H.tune A B using 4
  · rw [routeXK_xj nom hr]
    exact hC hr

/-- **All CB routes with complex class assertions next to at-most
restrictions and an RBox, consistency.** -/
theorem km_composedXK_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s)
    (hC : ¬ EqSCRoute s → (FConsistentX nom s ↔ kmConsistentXJ s ρ t P tq ta tr tn ts tc te th))
    (hH : EqSCRoute s → EqSCHyp s tk) :
    FConsistentX nom s ↔ kmConsistentXK s ρ t P tq ta tr tn ts tc te th tk := by
  unfold kmConsistentXK
  by_cases hr : EqSCRoute s
  · have H := hH hr
    rw [routeXK_eqSC nom hr, fconsistentX_eqSC nom hr]
    convert km_eqSC_consistent_iffN H.sri H.tune using 4
  · rw [routeXK_xj nom hr]
    exact hC hr

end EndToEnd

/-! ## Non-vacuity -/

namespace NV

set_option maxRecDepth 100000

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

open FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV ComposedXH.NV AtLeastSRIC.NV

def xk : SrcX N3 N3 (Fin 2) := ⟨⟨⟨sO, hX, sRb, kAb, [], [], []⟩, []⟩, []⟩

theorem k_trGA : trGA sIntro sO sRs hX kAb = trGA sIntro sO sRs aX kAb := by
  simp [trGA, h_trG, a_trG]

theorem nv_eqSCOK : EqSCOK xk := by
  refine ⟨rfl, by simp [xk, hX], fun h => ?_, by simp [xk, sRb], rfl, rfl, rfl, rfl, ?_⟩
  · obtain ⟨n, A, r, C, h⟩ := h _ (List.mem_singleton_self _)
    cases h
  · intro h
    obtain ⟨A, hA⟩ := h (.ex (.name 0) (.atom 1), 1) (by simp [xk, kAb])
    cases hA

theorem nv_routeI : routeI xk.src = .ground := by
  have h1 : ¬ (TBoxOnly xk.src.base ∧ xk.src.sames = []) := fun h => by
    have := h.1.1; simp [xk, kAb] at this
  have h2 : ¬ PosOK xk.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_eqSCRoute : EqSCRoute xk := ⟨nv_routeI, nv_eqSCOK⟩

/-- **The router sends `xk` to the new route.** -/
theorem nv_routeXK (nom : Fin 2 → N3) : routeXK nom xk = .eqSC := routeXK_eqSC nom nv_eqSCRoute

/-- **`routeXD` declined `xk`.** -/
theorem nv_gapK : GapRoute xk := gap_of_eqSC nv_eqSCRoute

/-- **Every hypothesis of `km_eqSC_*` holds for `xk`.** -/
theorem nv_sriHypC : SRIHypC sIntro sRs sEncs sO hX sRb kAb := by
  refine ⟨s_cov, s_neg, ?_, ?_, ?_, ?_, s_mirror, s_subT, ?_, s_inv, k_ab⟩
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax
    exact ⟨trivial, trivial, trivial⟩
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩
  · rw [k_trGA]; exact k_trAdm
  · rw [k_trGA]; exact k_enc
  · intro ax hax; simp only [hX, List.mem_singleton] at hax; subst hax; exact s_simple

noncomputable abbrev tK : TuneXK sIntro sRs sEncs xk := tuneO

theorem nv_tuneK : TuneOKN tK := tuneOKN_O

theorem nv_sriHypCX :
    SRIHypC sIntro sRs sEncs xk.src.base.O xk.src.base.X xk.src.base.Rb xk.src.base.Ab := nv_sriHypC

theorem nv_eqSCHyp : EqSCHyp (intro := sIntro) (rs := sRs) (encs := sEncs) xk tK :=
  EqSCHyp.mk nv_sriHypCX nv_tuneK

/-- **The source is inconsistent** (through `Trans(t)`, `t ⊑ r`, `∃r.C ⊑ D`). -/
theorem xk_incons : ¬ SGConsistentA sO hX sRb kAb [] := by
  rintro ⟨D, I, ind, ⟨⟨⟨hD, -⟩, hR⟩, hcas, hras, -⟩⟩
  have h2 : ∀ d, gext I (.ex (.name 1) (.atom 1)) d → gext I (.atom 2) d :=
    hD (.sub (.ex (.name 1) (.atom 1)) (.atom 2)) (by simp [sO])
  have h3 : ∀ d e, evalR I (.name 0) d e → evalR I (.name 1) d e :=
    hD (.rsub (.name 0) (.name 1)) (by simp [sO])
  have hb := hcas (.ex (.name 0) (.atom 1), 1) (by simp [kAb])
  have ha := hcas (.not (.atom 2), 0) (by simp [kAb])
  have hab := hras (.name 0, 0, 1) (by simp [kAb])
  obtain ⟨f, hf, hC⟩ := hb
  have htt : I.role 0 (ind 0) f :=
    hR.2 (.inl 0, .inl 0, .inl 0) (by simp [sRb]) (ind 0) (ind 1) f hab hf
  exact ha (h2 _ ⟨f, h3 _ _ htt, hC⟩)

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xk` with only the new route's
hypotheses**, for any tunes of the other routes, and publishes
"inconsistent". -/
theorem nv_composedXK (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2)
    (t : Tune nom sIntro sRs sEncs (renS ρ xk.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xk) (ta : TuneA sIntro sRs xk) (tr : TuneR sIntro sRs sEncs xk)
    (tn : TuneN sIntro sRs xk) (ts : TuneS sIntro sRs sEncs xk) (tc : TuneSC sIntro sRs sEncs xk)
    (te : TuneXE sIntro sRs xk) (th : TuneXH sIntro sRs sEncs xk) :
    (FConsistentX nom xk ↔ kmConsistentXK xk ρ t P tq ta tr tn ts tc te th tK) ∧
      ¬ kmConsistentXK xk ρ t P tq ta tr tn ts tc te th tK := by
  have H := km_composedXK_consistent xk ρ t P tq ta tr tn ts tc te th tK
    (fun h => absurd nv_eqSCRoute h) (fun _ => nv_eqSCHyp)
  refine ⟨H, fun h => ?_⟩
  have hi : ¬ SGConsistentA xk.src.base.O xk.src.base.X xk.src.base.Rb xk.src.base.Ab [] := xk_incons
  exact hi ((fconsistentX_eqSC nom nv_eqSCRoute).1 (H.2 h))

/-- **KM's ground run with equality on `kmSGA` holds the empty clause** on
`xk` (the published answer of `nv_composedXK`, unfolded). -/
theorem nv_eqSC_bot (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2)
    (t : Tune nom sIntro sRs sEncs (renS ρ xk.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xk) (ta : TuneA sIntro sRs xk) (tr : TuneR sIntro sRs sEncs xk)
    (tn : TuneN sIntro sRs xk) (ts : TuneS sIntro sRs sEncs xk) (tc : TuneSC sIntro sRs sEncs xk)
    (te : TuneXE sIntro sRs xk) (th : TuneXH sIntro sRs sEncs xk) :
    ¬ PClause.bot ∉ (runXK (intro := sIntro) (rs := sRs) (encs := sEncs) xk tK).1 := by
  have h := (nv_composedXK nom ρ t P tq ta tr tn ts tc te th).2
  unfold kmConsistentXK at h
  rw [routeXK_eqSC nom nv_eqSCRoute] at h
  exact h

end NV

end ContextCalculus.CBAlg.ComposedXK
