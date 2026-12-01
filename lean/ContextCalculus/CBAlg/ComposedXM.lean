import ContextCalculus.CBAlg.ComposedXK
import ContextCalculus.CBAlg.GroundEqDiffC

/-!
# The router with `DifferentIndividuals` and complex class assertions

`routeXJ` takes number restrictions with `DifferentIndividuals` to `.eqD`
only when the class assertions are of class names; with a complex class
assertion (every data assertion in KM's sorted source is one) the source is
declined.  `routeXM` sends those sources (no Self, nominals, negative or
`SameIndividual` assertions; `EqDCOK`) to `.eqDC`, the run of `.eqSC` read
with the `a ≈ b → ⊥` clauses (`GroundEqDiffC`), and every other source where
`routeXK` sends it.

* `EqDCOK`, `EqDCRoute`, `routeXM`; **`gap_of_eqDC`**.
* **`km_composedXM_entails`**, **`km_composedXM_consistent`**: on `.eqDC`
  under `EqDCHyp` (`SRIHypC`, `TuneOKN`, and with role assertions the run
  condition `NoIndK`); elsewhere the statement of `km_composedXK_*`.
* Non-vacuity (`NV`): the complex ABox of `ComposedXK.NV` without its role
  assertion and with `DifferentIndividuals(a, b)`.
-/

namespace ContextCalculus.CBAlg.ComposedXM

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP ComposedXC GroundEqSRI GroundEqRun
  ComposedXH GroundEqDiff ComposedXJ GroundEqSRIC ComposedXK GroundEqDiffRun GroundEqDiffK
  GroundEqDiffC

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Number restrictions with `DifferentIndividuals` and a complex class
assertion. -/
def EqDCOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ s.src.base.S = [] ∧ s.src.base.negs = [] ∧
    s.src.base.diffs ≠ [] ∧ (∀ p ∈ s.src.base.diffs, p.1 ≠ p.2) ∧ s.src.sames = [] ∧
    ¬ ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def EqDCRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ EqDCOK s

/-- **The new route's sources were declined** by `routeXD`. -/
theorem gap_of_eqDC {s : SrcX CN RN Ind} (h : EqDCRoute s) : GapRoute s := by
  obtain ⟨hI, hs, hx, -, -, hd, -⟩ := h
  exact (gapRoute_iff s).2 ⟨hs, hI, hx, Or.inr (Or.inr (Or.inl hd))⟩

theorem not_eqD_of_eqDC {s : SrcX CN RN Ind} (h : EqDCRoute s) : ¬ EqDRoute s :=
  fun h' => h.2.2.2.2.2.2.2.2 h'.2.2.2.2.2.2.2.2

theorem not_eqSC_of_eqDC {s : SrcX CN RN Ind} (h : EqDCRoute s) : ¬ EqSCRoute s :=
  fun h' => h.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1

inductive RouteXM | xk : RouteXK → RouteXM | eqDC

variable (nom : Ind → CN)

open Classical in
/-- **The router with `DifferentIndividuals` and complex class assertions**:
the new route first, then `routeXK`. -/
noncomputable def routeXM [Fintype Ind] (s : SrcX CN RN Ind) : RouteXM :=
  if EqDCRoute s then .eqDC else .xk (routeXK nom s)

theorem routeXM_eqDC [Fintype Ind] {s : SrcX CN RN Ind} (h : EqDCRoute s) : routeXM nom s = .eqDC := by
  unfold routeXM; rw [if_pos h]

theorem routeXM_xk [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ EqDCRoute s) :
    routeXM nom s = .xk (routeXK nom s) := by
  unfold routeXM; rw [if_neg h]

theorem fmodelX_eqDC {s : SrcX CN RN Ind} (h : EqDCOK s) {D : Type} (I : DInterp CN RN D)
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

theorem fconsistentX_eqDC {s : SrcX CN RN Ind} (h : EqDCRoute s) :
    FConsistentX nom s ↔ ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
      DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_eqDC nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ h.2.2.2.2.2.1
    exact ⟨D, I, ind, ⟨ind p.1⟩, (fmodelX_eqDC nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- KM's state on the new route: the run of `.eqSC` with the
`DifferentIndividuals` clauses. -/
noncomputable abbrev runXM (s : SrcX CN RN Ind) (tk : TuneXK intro rs encs s) :=
  ksatDC (intro := intro) (rs := rs) (encs := encs) s.src.base.O s.src.base.X s.src.base.Ab tk
    s.src.base.diffs

/-- The hypotheses of the new route. -/
structure EqDCHyp (s : SrcX CN RN Ind) (tk : TuneXK intro rs encs s) : Prop where
  sri : SRIHypC intro rs encs s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab
  tune : TuneOKN tk
  run : s.src.base.Ab.ras ≠ [] → GroundEqRole.NoIndK (runXK s tk).1

theorem EqDCHyp.noind {s : SrcX CN RN Ind} {tk : TuneXK intro rs encs s} (H : EqDCHyp s tk) :
    GroundEqRole.NoIndK (runXK s tk).1 := by
  by_cases hr : s.src.base.Ab.ras = []
  · exact noind_of_noRasC H.tune.toTuneOK hr
  · exact H.run hr

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXM (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) (A B : CN) : Prop :=
  match routeXM nom s with
  | .eqDC =>
    PClause.bot ∈ (runXM s tk).1 ∨
      PClause.bot ∈ (runXM s tk).2
        (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      EqGlobal.unitG (.p (.c (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXM s tk).2 (.inl (some (snameC intro rs encs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xk _ => kmEntailsXK s ρ t P tq ta tr tn ts tc te th tk A B

/-- What is published for consistency. -/
def kmConsistentXM (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (th : TuneXH intro rs encs s)
    (tk : TuneXK intro rs encs s) : Prop :=
  match routeXM nom s with
  | .eqDC => PClause.bot ∉ (runXM s tk).1
  | .xk _ => kmConsistentXK s ρ t P tq ta tr tn ts tc te th tk

/-- **All CB routes with `DifferentIndividuals` and complex class
assertions, subsumption.** -/
theorem km_composedXM_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s) {A B : CN}
    (hC : ¬ EqDCRoute s → (FEntailsX nom s A B ↔ kmEntailsXK s ρ t P tq ta tr tn ts tc te th tk A B))
    (hH : EqDCRoute s → EqDCHyp s tk) :
    FEntailsX nom s A B ↔ kmEntailsXM s ρ t P tq ta tr tn ts tc te th tk A B := by
  unfold kmEntailsXM
  by_cases hr : EqDCRoute s
  · have H := hH hr
    rw [routeXM_eqDC nom hr]
    have hE : FEntailsX nom s A B ↔ ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D),
        DiffModel I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab s.src.base.diffs →
          ∀ d, I.conc A d → I.conc B d :=
      ⟨fun hE D I ind hm => hE D I ind ((fmodelX_eqDC nom hr.2 I ind).2 hm),
        fun hE D I ind hm => hE D I ind ((fmodelX_eqDC nom hr.2 I ind).1 hm)⟩
    rw [hE]
    convert km_eqDC_entails_iff H.sri hr.2.2.2.2.2.2.1 H.tune H.noind A B using 4
  · rw [routeXM_xk nom hr]
    exact hC hr

/-- **All CB routes with `DifferentIndividuals` and complex class
assertions, consistency.** -/
theorem km_composedXM_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (th : TuneXH intro rs encs s) (tk : TuneXK intro rs encs s)
    (hC : ¬ EqDCRoute s → (FConsistentX nom s ↔ kmConsistentXK s ρ t P tq ta tr tn ts tc te th tk))
    (hH : EqDCRoute s → EqDCHyp s tk) :
    FConsistentX nom s ↔ kmConsistentXM s ρ t P tq ta tr tn ts tc te th tk := by
  unfold kmConsistentXM
  by_cases hr : EqDCRoute s
  · have H := hH hr
    rw [routeXM_eqDC nom hr, fconsistentX_eqDC nom hr]
    convert km_eqDC_consistent_iff H.sri hr.2.2.2.2.2.2.1 H.tune H.noind using 4
  · rw [routeXM_xk nom hr]
    exact hC hr

end EndToEnd

/-! ## Non-vacuity -/

namespace NV

set_option maxRecDepth 100000

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

open FrontSRIQ.NV GroundSRI.NV AtLeastSRI.NV ComposedXH.NV AtLeastSRIC.NV ComposedXK.NV

/-- The complex assertions of `kAb`, no role assertion. -/
def mAb : ABox N3 N3 (Fin 2) := ⟨kAb.cas, []⟩

def xm : SrcX N3 N3 (Fin 2) := ⟨⟨⟨sO, hX, sRb, mAb, [], [], [(0, 1)]⟩, []⟩, []⟩

theorem m_ab : ABoxOK sRs mAb := ⟨k_ab.1, fun _ h => by cases h⟩

theorem m_trGA : trGA sIntro sO sRs hX mAb = trGA sIntro sO sRs aX kAb := by
  simp [trGA, h_trG, a_trG, mAb]

theorem nv_eqDCOK : EqDCOK xm := by
  refine ⟨rfl, by simp [xm, hX], rfl, rfl, by simp [xm], ?_, rfl, ?_⟩
  · intro p hp; simp only [xm, List.mem_singleton] at hp; subst hp; decide
  · intro h
    obtain ⟨A, hA⟩ := h (.ex (.name 0) (.atom 1), 1) (by simp [xm, mAb, kAb])
    cases hA

theorem nv_routeI : routeI xm.src = .ground := by
  have h1 : ¬ (TBoxOnly xm.src.base ∧ xm.src.sames = []) := fun h => by
    have := h.1.1; simp [xm, mAb, kAb] at this
  have h2 : ¬ PosOK xm.src := fun h => h.2.2.2.2.1 _ (List.mem_singleton_self _)
  unfold routeI; rw [if_neg h1, if_neg h2]

theorem nv_eqDCRoute : EqDCRoute xm := ⟨nv_routeI, nv_eqDCOK⟩

/-- **The router sends `xm` to the new route.** -/
theorem nv_routeXM (nom : Fin 2 → N3) : routeXM nom xm = .eqDC := routeXM_eqDC nom nv_eqDCRoute

/-- **`routeXD` declined `xm`.** -/
theorem nv_gapM : GapRoute xm := gap_of_eqDC nv_eqDCRoute

theorem nv_sriHypM :
    SRIHypC sIntro sRs sEncs xm.src.base.O xm.src.base.X xm.src.base.Rb xm.src.base.Ab := by
  refine ⟨s_cov, s_neg, ?_, ?_, ?_, ?_, s_mirror, s_subT, ?_, s_inv, m_ab⟩
  · intro ax hax; simp only [xm, hX, List.mem_singleton] at hax; subst hax
    exact ⟨trivial, trivial, trivial⟩
  · intro ax hax; simp only [xm, hX, List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩
  · show ∀ oc ∈ trGA sIntro sO sRs hX mAb, _
    rw [m_trGA]; exact k_trAdm
  · show ∀ e ∈ sEncs, EncOK (trGA sIntro sO sRs hX mAb) sRb e ∧ _
    rw [m_trGA]; exact k_enc
  · intro ax hax; simp only [xm, hX, List.mem_singleton] at hax; subst hax; exact s_simple

noncomputable abbrev tM : TuneXK sIntro sRs sEncs xm := tuneO

/-- **Every hypothesis of the new route holds for `xm`** (no role assertion:
the run condition is not asked). -/
theorem nv_eqDCHyp : EqDCHyp (intro := sIntro) (rs := sRs) (encs := sEncs) xm tM :=
  EqDCHyp.mk nv_sriHypM tuneOKN_O (fun h => absurd rfl h)

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  ComposedXS AtLeastSRIC ComposedXSC ComposedXP ComposedXC in
/-- **The composed theorem applies to `xm` with only the new route's
hypotheses**, for any tunes of the other routes. -/
theorem nv_composedXM (nom : Fin 2 → N3) (ρ : Fin 2 → Fin 2)
    (t : Tune nom sIntro sRs sEncs (renS ρ xm.src.base)) (P : PosTune N3 N3 (Fin 2))
    (tq : TuneXQ sIntro sRs sEncs xm) (ta : TuneA sIntro sRs xm) (tr : TuneR sIntro sRs sEncs xm)
    (tn : TuneN sIntro sRs xm) (ts : TuneS sIntro sRs sEncs xm) (tc : TuneSC sIntro sRs sEncs xm)
    (te : TuneXE sIntro sRs xm) (th : TuneXH sIntro sRs sEncs xm) (A B : N3) :
    (FEntailsX nom xm A B ↔ kmEntailsXM xm ρ t P tq ta tr tn ts tc te th tM A B) ∧
      (FConsistentX nom xm ↔ kmConsistentXM xm ρ t P tq ta tr tn ts tc te th tM) :=
  ⟨km_composedXM_entails xm ρ t P tq ta tr tn ts tc te th tM (fun h => absurd nv_eqDCRoute h)
      (fun _ => nv_eqDCHyp),
    km_composedXM_consistent xm ρ t P tq ta tr tn ts tc te th tM (fun h => absurd nv_eqDCRoute h)
      (fun _ => nv_eqDCHyp)⟩

end NV

end ContextCalculus.CBAlg.ComposedXM
