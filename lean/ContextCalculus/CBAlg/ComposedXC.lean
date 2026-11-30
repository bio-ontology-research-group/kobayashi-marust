import ContextCalculus.CBAlg.ComposedXP

/-!
# Complex class assertions without number restrictions

A source with an ABox, no number restrictions, no nominals, Self, identity
or negative assertions, and a class assertion of a complex concept went to
`.ground`, whose hypothesis `GroundHyp.ab` (`AtomicAB`: class assertions of
class names only) it fails: the composed theorems were silently vacuous on
it (27 of the 1,708 admitted corpus inputs, section 0 of
`docs/CB-ALGORITHM-PROOF.md`). The route `.atlSC` of `ComposedXSC` handles
complex class assertions with KM's asserted-concept definers on KM's ground
run, and its theorem `km_atlSC_abox_run_*` asks only `AtLeastOnly X`, which
holds for `X = []`, and any RBox, the empty one included.

* `GcOK`, `GcRoute`, `routeXC` (`.gc` first, then `routeXP`).
* `routeXP_of_gc`: before, these sources reached the ground run.
* **`km_composedXC_entails`**, **`km_composedXC_consistent`**: KM's ground
  run of `.atlSC` (the same run, `runSC`) decides them, under `AtlSCHyp`;
  `GroundHyp` is asked for only off `.gc`.
-/

namespace ContextCalculus.CBAlg.ComposedXC

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD ComposedXP

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Complex class assertions, no number restriction, nominal, Self, identity
or negative assertion. -/
def GcOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X = [] ∧ s.src.base.S = [] ∧ s.src.base.negs = [] ∧
    s.src.base.diffs = [] ∧ s.src.sames = [] ∧ ¬ ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def GcRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ GcOK s

variable (nom : Ind → CN)

theorem fmodelX_gc {s : SrcX CN RN Ind} (h : GcOK s) {D : Type} (I : DInterp CN RN D) (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGA I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  obtain ⟨hx, -, hS, hn, hd, hsa, -⟩ := h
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

theorem fentailsX_gc {s : SrcX CN RN Ind} (h : GcOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_gc nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_gc nom h I ind).1 hm) d hA

theorem fconsistentX_gc {s : SrcX CN RN Ind} (h : GcOK s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_gc nom h I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    have : s.src.base.Ab.cas ≠ [] := fun he => h.2.2.2.2.2.2 (by rw [he]; simp)
    obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ this
    exact ⟨D, I, ind, ⟨ind p.2⟩, (fmodelX_gc nom h I ind).2 hm⟩

inductive RouteXC | xp : RouteXP → RouteXC | gc

open Classical in
/-- **The router with complex class assertions without number
restrictions**: the new route first, then `routeXP`. -/
noncomputable def routeXC [Fintype Ind] (s : SrcX CN RN Ind) : RouteXC :=
  if GcRoute s then .gc else .xp (routeXP nom s)

theorem routeXC_gc [Fintype Ind] {s : SrcX CN RN Ind} (h : GcRoute s) : routeXC nom s = .gc := by
  unfold routeXC; rw [if_pos h]

theorem routeXC_xp [Fintype Ind] {s : SrcX CN RN Ind} (h : ¬ GcRoute s) :
    routeXC nom s = .xp (routeXP nom s) := by
  unfold routeXC; rw [if_neg h]

/-- **Before this route, its sources reached the ground run**, whose
`GroundHyp.ab` asks for class assertions of class names. -/
theorem routeXP_of_gc [Fintype Ind] {s : SrcX CN RN Ind} (h : GcRoute s) :
    routeXP nom s = .xd (.xe (.xsc (.xs (.xn (.xr (.xa (.x .ground))))))) ∧
      ¬ AtomicAB rs s.src.base.Ab := by
  obtain ⟨hI, hs, hx, hS, hn, hd, hsa, hc⟩ := h
  refine ⟨?_, fun hab => hc hab.1⟩
  have hp : ¬ PosAOK nom s := fun p => p.2.2.2.2.2.1 hS
  have hgap : ¬ GapRoute s := fun g => g.2.2.1 hx
  have he : ¬ EqRoute s := fun e => e.2.2.1 hx
  have hc' : ¬ AtlSCRoute s := fun e => e.2.1.2.1 hx
  have hS' : ¬ AtlSRoute s := fun e => e.2.2.1 hx
  have ha : ¬ AtlRoute s := fun e => e.2.2.1 hx
  have hA : ¬ SelfARoute s := fun e => e.1 hs
  have hR : ¬ SelfRRoute s := fun e => e.1 hs
  have hP : routeP s.src = .ground := by
    unfold routeP; rw [hI]
    have : ¬ PosRoute s.src := fun p => p.2.2.2.2.2.2.2 hS
    simp [this]
  rw [routeXP_xd nom hp, routeXD_xe hgap]
  unfold routeXE; rw [if_neg he]
  unfold routeXSC; rw [if_neg hc']
  unfold routeXS; rw [if_neg hS']
  unfold routeXN; rw [if_neg ha]
  unfold routeXR; rw [if_neg hA, if_neg hR]
  unfold routeX; rw [if_pos hs, hP]

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

variable {nom}

/-- What is published for `A ⊑ B`: on the new route, `.atlSC`'s readout. -/
def kmEntailsXC (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (A B : CN) : Prop :=
  match routeXC nom s with
  | .gc =>
    PClause.bot ∈ (runSC s tc).1 ∨
      PClause.bot ∈ (runSC s tc).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈ (runSC s tc).2 (.inl (some (pull _ (.inl (.inl A)))))
  | .xp _ => kmEntailsXP s ρ t P tq ta tr tn ts tc te A B

/-- What is published for consistency. -/
def kmConsistentXC (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) : Prop :=
  match routeXC nom s with
  | .gc => PClause.bot ∉ (runSC s tc).1
  | .xp _ => kmConsistentXP s ρ t P tq ta tr tn ts tc te

/-- **All CB routes with complex class assertions, subsumption.** -/
theorem km_composedXC_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) {A B : CN}
    (hD0 : ¬ GcRoute s → routeXD s ≠ .decline)
    (hD : ¬ GcRoute s → routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hS : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ GcRoute s → ¬ PosAOK nom s → ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] →
      routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) → GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ GcRoute s → ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : ¬ GcRoute s → routeXE s = .eq → EqHyp s te)
    (hA : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A)
    (hB : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B)
    (hinj : ¬ GcRoute s → PosAOK nom s → Function.Injective nom)
    (hPA : ¬ GcRoute s → PosAOK nom s → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P)
    (hPAQ : ¬ GcRoute s → PosAOK nom s → PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P A B)
    (hAo : ¬ GcRoute s → PosAOK nom s → ¬ OutS nom s.src.base.S A) (hBo : ¬ GcRoute s → PosAOK nom s → ¬ OutS nom s.src.base.S B)
    (hGC : GcRoute s → AtlSCHyp s tc) :
    FEntailsX nom s A B ↔ kmEntailsXC s ρ t P tq ta tr tn ts tc te A B := by
  unfold kmEntailsXC
  by_cases hg : GcRoute s
  · have H := hGC hg
    rw [routeXC_gc nom hg, fentailsX_gc nom hg.2]
    have hX0 : AtLeastOnly s.src.base.X := by rw [hg.2.2.1]; intro _ h; cases h
    exact km_atlSC_abox_run_entails rfl rfl hX0 H.cov H.neg H.cg H.ng H.tr H.enc H.mir
      H.subT H.inv H.ab H.irr H.trans A B
  · rw [routeXC_xp nom hg]
    exact km_composedXP_entails s ρ hq t P tq ta tr tn ts tc te (hD0 hg) (hD hg) (hS hg) (hT hg) (hG hg) (hP hg) (hPQ hg) (hX hg) (hXA hg) (hXR hg) (hXN hg) (hXS hg) (hXC hg) (hXE hg) (hA hg) (hB hg) (hinj hg) (hPA hg) (hPAQ hg) (hAo hg) (hBo hg)

/-- **All CB routes with complex class assertions, consistency.** -/
theorem km_composedXC_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (hD0 : ¬ GcRoute s → routeXD s ≠ .decline)
    (hD : ¬ GcRoute s → routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hT : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ GcRoute s → ¬ PosAOK nom s → ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] →
      routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) → GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ GcRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ GcRoute s → ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : ¬ GcRoute s → routeXE s = .eq → EqHyp s te)
    (hinj : ¬ GcRoute s → PosAOK nom s → Function.Injective nom)
    (hPA : ¬ GcRoute s → PosAOK nom s → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P)
    (hPAs : ¬ GcRoute s → PosAOK nom s → ∀ c ∈ P.SG,
      ValidB (frS intro (toPos nom s).base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPAc : ¬ GcRoute s → PosAOK nom s → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro (toPos nom s).base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hGC : GcRoute s → AtlSCHyp s tc) :
    FConsistentX nom s ↔ kmConsistentXC s ρ t P tq ta tr tn ts tc te := by
  unfold kmConsistentXC
  by_cases hg : GcRoute s
  · have H := hGC hg
    rw [routeXC_gc nom hg, fconsistentX_gc nom hg.2]
    have hX0 : AtLeastOnly s.src.base.X := by rw [hg.2.2.1]; intro _ h; cases h
    exact km_atlSC_abox_run_consistent rfl rfl hX0 H.cov H.neg H.cg H.ng H.tr H.enc H.mir
      H.subT H.inv H.ab H.irr H.trans
  · rw [routeXC_xp nom hg]
    exact km_composedXP_consistent s ρ hq t P tq ta tr tn ts tc te (hD0 hg) (hD hg) (hT hg) (hG hg) (hP hg) (hPs hg) (hPc hg) (hX hg) (hXA hg) (hXR hg) (hXN hg) (hXS hg) (hXC hg) (hXE hg) (hinj hg) (hPA hg) (hPAs hg) (hPAc hg)

end EndToEnd

end ContextCalculus.CBAlg.ComposedXC
