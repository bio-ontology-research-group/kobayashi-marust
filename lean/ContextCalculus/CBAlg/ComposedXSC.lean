import ContextCalculus.CBAlg.ComposedXS
import ContextCalculus.CBAlg.AtLeastSRIC

/-!
# The router with complex class assertions, an RBox and at-least restrictions

`ComposedXS`'s route `.atlS` takes class assertions of class names only.
`AtLeastSRIC` covers complex class assertions with the same RBox encoding.
`routeXSC` sends every source that `routeXS` does not send to `.atlS` but
that meets `.atlS`'s conditions apart from the class-name one (`AtlSCOK`),
when `ComposedI`'s router would send it to the ground run, to the new route
(`.atlSC`), and every other source where `routeXS` sends it.

* **`km_composedXSC_entails`**, **`km_composedXSC_consistent`**: one
  statement for all routes, with the new route's hypotheses `AtlSCHyp`.
-/

namespace ContextCalculus.CBAlg.ComposedXSC

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- The conditions of `.atlS` without the class-name one. -/
def AtlSCOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ AtLeastOnly s.src.base.X ∧ s.src.base.Rb ≠ ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = []

def AtlSCRoute (s : SrcX CN RN Ind) : Prop :=
  routeI s.src = .ground ∧ AtlSCOK s ∧ ¬ AtlSRoute s

inductive RouteXSC | xs : RouteXS → RouteXSC | atlSC

open Classical in
/-- **The router with complex class assertions**: the new route for what
`.atlS` declines only by its class-name condition, then `routeXS`. -/
noncomputable def routeXSC (s : SrcX CN RN Ind) : RouteXSC :=
  if AtlSCRoute s then .atlSC else .xs (routeXS s)

variable (nom : Ind → CN)

theorem fmodelX_atlSC {s : SrcX CN RN Ind} (h : AtlSCOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGA I ind s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  obtain ⟨hx, -, -, -, hS, hn, hd, hsa⟩ := h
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

theorem fentailsX_atlSC {s : SrcX CN RN Ind} (h : AtlSCOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atlSC nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atlSC nom h I ind).1 hm) d hA

theorem ind_of_atlSC {s : SrcX CN RN Ind} (h : AtlSCRoute s) : Nonempty Ind := by
  obtain ⟨hg, ⟨-, -, -, -, hS, hn, hd, hsa⟩, -⟩ := h
  have hT : ¬ TBoxOnly s.src.base := by
    intro hT; unfold routeI at hg; rw [if_pos ⟨hT, hsa⟩] at hg; cases hg
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_atlSC {s : SrcX CN RN Ind} (h : AtlSCRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_atlSC nom h.2.1 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_atlSC h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_atlSC nom h.2.1 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The clauses of the new route: `kmSGA` without the inequation clauses. -/
abbrev LSC_ (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) :=
  dropNe (kmSGA intro s.src.base.O rs s.src.base.X s.src.base.Ab (mkS encs))

/-- The engine's interning and ground order of the new route. -/
structure TuneSC (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) where
  fr : FinOf (symsF (LSC_ intro rs encs s)) → ℕ
  rr : FinOf (symsRG (LSC_ intro rs encs s) (AS_ s)) → ℕ
  bwd : FinOf (symsRG (LSC_ intro rs encs s) (AS_ s)) → Bool
  fwd : FinOf (symsRG (LSC_ intro rs encs s) (AS_ s)) → Bool
  ordG : GA (FinOf (symsF (LSC_ intro rs encs s)))
      (FinOf (symsCG (LSC_ intro rs encs s) (AS_ s) (namesEX CN RN)))
      (FinOf (symsRG (LSC_ intro rs encs s) (AS_ s))) Ind →
    GA (FinOf (symsF (LSC_ intro rs encs s)))
      (FinOf (symsCG (LSC_ intro rs encs s) (AS_ s) (namesEX CN RN)))
      (FinOf (symsRG (LSC_ intro rs encs s) (AS_ s))) Ind → Prop

noncomputable abbrev runSC (s : SrcX CN RN Ind) (tc : TuneSC intro rs encs s) :=
  kmGRun (LSC_ intro rs encs s) (AS_ s) (namesEX CN RN) tc.fr tc.rr tc.bwd tc.fwd tc.ordG

/-- The hypotheses of the new route (those of `km_atlSC_abox_run_*`). -/
structure AtlSCHyp (s : SrcX CN RN Ind) (tc : TuneSC intro rs encs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  tr : ∀ oc ∈ trGA intro s.src.base.O rs s.src.base.X s.src.base.Ab, TrAdm encs s.src.base.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trGA intro s.src.base.O rs s.src.base.X s.src.base.Ab) s.src.base.Rb e ∧
    EncAdm s.src.base.Rb e
  mir : Mirror ivS s.src.base.Rb
  subT : ∀ p ∈ s.src.base.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.src.base.O rs
  inv : InvBridged s.src.base.Rb rs
  ab : ABoxOK rs s.src.base.Ab
  irr : ∀ a, ¬ tc.ordG a a
  trans : ∀ a b c, tc.ordG a b → tc.ordG b c → tc.ordG a c

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXSC (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (A B : CN) : Prop :=
  match routeXSC s with
  | .atlSC =>
    PClause.bot ∈ (runSC s tc).1 ∨
      PClause.bot ∈ (runSC s tc).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈ (runSC s tc).2 (.inl (some (pull _ (.inl (.inl A)))))
  | .xs _ => kmEntailsXS s ρ t P tq ta tr tn ts A B

/-- What is published for consistency. -/
def kmConsistentXSC (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) : Prop :=
  match routeXSC s with
  | .atlSC => PClause.bot ∉ (runSC s tc).1
  | .xs _ => kmConsistentXS s ρ t P tq ta tr tn ts

theorem routeXSC_xs {s : SrcX CN RN Ind} (h : ¬ AtlSCRoute s) : routeXSC s = .xs (routeXS s) := by
  unfold routeXSC; rw [if_neg h]

theorem routeXSC_atlSC {s : SrcX CN RN Ind} (h : AtlSCRoute s) : routeXSC s = .atlSC := by
  unfold routeXSC; rw [if_pos h]

/-- **All CB routes with complex class assertions, at-least restrictions, an
RBox and individuals, subsumption.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlSCRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXSC_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) {A B : CN}
    (hD : routeXSC s ≠ .xs (.xn (.xr (.xa (.x .decline)))))
    (hS : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : routeXSC s = .atlSC → AtlSCHyp s tc)
    (hA : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A) (hB : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXSC s ρ t P tq ta tr tn ts tc A B := by
  unfold kmEntailsXSC
  by_cases hr : AtlSCRoute s
  · have H := hXC (routeXSC_atlSC hr)
    rw [routeXSC_atlSC hr, fentailsX_atlSC nom hr.2.1]
    exact km_atlSC_abox_run_entails rfl rfl hr.2.1.2.2.1 H.cov H.neg H.cg H.ng H.tr H.enc H.mir
      H.subT H.inv H.ab H.irr H.trans A B
  · rw [routeXSC_xs hr]
    exact km_composedXS_entails s ρ hq t P tq ta tr tn ts
      (fun h => hD (by rw [routeXSC_xs hr, h])) (hS hr) (hT hr) (hG hr) (hP hr) (hPQ hr) (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr) (hA hr) (hB hr)

/-- **All CB routes with complex class assertions, at-least restrictions, an
RBox and individuals, consistency.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlSCRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXSC_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s)
    (hD : routeXSC s ≠ .xs (.xn (.xr (.xa (.x .decline)))))
    (hT : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : routeXSC s = .atlSC → AtlSCHyp s tc) :
    FConsistentX nom s ↔ kmConsistentXSC s ρ t P tq ta tr tn ts tc := by
  unfold kmConsistentXSC
  by_cases hr : AtlSCRoute s
  · have H := hXC (routeXSC_atlSC hr)
    rw [routeXSC_atlSC hr, fconsistentX_atlSC nom hr]
    exact km_atlSC_abox_run_consistent rfl rfl hr.2.1.2.2.1 H.cov H.neg H.cg H.ng H.tr H.enc H.mir
      H.subT H.inv H.ab H.irr H.trans
  · rw [routeXSC_xs hr]
    exact km_composedXS_consistent s ρ hq t P tq ta tr tn ts
      (fun h => hD (by rw [routeXSC_xs hr, h])) (hT hr) (hG hr) (hP hr) (hPs hr) (hPc hr) (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr)

end EndToEnd

end ContextCalculus.CBAlg.ComposedXSC
