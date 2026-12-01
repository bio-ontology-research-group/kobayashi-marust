import ContextCalculus.CBAlg.ComposedXA
import ContextCalculus.CBAlg.FrontSRIQXQ

/-!
# The router with Self, number restrictions on any simple role

`ComposedXA`'s router, with the Self route (`routeX s = .self`) answered by
the run on the clause set with the merge role (`FrontSRIQXQ.elimGXQ`)
instead of `elimGX`.  Its hypotheses `SelfHypQ` are `SelfHypS` without the
loop-role condition.

* **`km_composedXQ_entails`**, **`km_composedXQ_consistent`**: for every
  source the router does not decline, the source answer iff the published
  answer of the picked route, under that route's hypotheses; on the Self
  route no condition on loops.
-/

namespace ContextCalculus.CBAlg.ComposedXQ

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The engine's interning of the Self route's clause set with the merge role. -/
structure TuneXQ (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) where
  fr : GF (elimGXQ intro s.src.base.O rs s.src.base.X encs s.selfs) → ℕ
  rid : GR (elimGXQ intro s.src.base.O rs s.src.base.X encs s.selfs) → ℕ

/-- The run of the Self route. -/
noncomputable abbrev runXQ (s : SrcX CN RN Ind) (tq : TuneXQ intro rs encs s) :=
  saturateE (rustSetupE (finLE (elimGXQ intro s.src.base.O rs s.src.base.X encs s.selfs)
    (symsGXQ intro s.src.base.O rs s.src.base.X encs s.selfs)) tq.fr tq.rid)

/-- The hypotheses of the Self route: `SelfHypS` without the loop roles. -/
structure SelfHypQ (s : SrcX CN RN Ind) (tq : TuneXQ intro rs encs s) : Prop where
  fr : Function.Injective tq.fr
  rid : Function.Injective tq.rid
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  tr : ∀ oc ∈ trG intro s.src.base.O rs s.src.base.X, TrAdm encs s.src.base.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trG intro s.src.base.O rs s.src.base.X) s.src.base.Rb e ∧ EncAdm s.src.base.Rb e
  mir : Mirror ivS s.src.base.Rb
  subT : ∀ p ∈ s.src.base.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.src.base.O rs
  card : CardSimpleG s.src.base.Rb s.src.base.X
  inv : InvBridged s.src.base.Rb rs
  self : SelfOK s.src.base.Rb rs s.selfs

variable {nom : Ind → CN}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXQ (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s) (A B : CN) : Prop :=
  match routeXA s with
  | .selfA =>
    PClause.bot ∈ (runA s ta).1 ∨ PClause.bot ∈ (runA s ta).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈ (runA s ta).2 (.inl (some (pull _ (.inl (.inl A)))))
  | .x .self =>
    PClause.bot ∈ runXQ s tq (.inl (some (gxqname intro s.src.base.O rs s.src.base.X encs s.selfs A))) ∨
      EqGlobal.unitG (.p (.c (gxqname intro s.src.base.O rs s.src.base.X encs s.selfs B)) none) ∈
        runXQ s tq (.inl (some (gxqname intro s.src.base.O rs s.src.base.X encs s.selfs A)))
  | .x .decline => False
  | .x _ => kmEntailsP s.src ρ t P A B

/-- What is published for consistency. -/
def kmConsistentXQ (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s) : Prop :=
  match routeXA s with
  | .selfA => PClause.bot ∉ (runA s ta).1
  | .x .self => PClause.bot ∉ runXQ s tq (.inl none)
  | .x .decline => False
  | .x _ => kmConsistentP s.src ρ t P

theorem routeXA_x {s : SrcX CN RN Ind} (hr : ¬ SelfARoute s) : routeXA s = .x (routeX s) := by
  unfold routeXA; rw [if_neg hr]

/-- **All CB routes with Self and individuals, subsumption, no loop-role
condition.** -/
theorem km_composedXQ_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) {A B : CN} (hD : routeXA s ≠ .x .decline)
    (hS : s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : routeX s = .self → SelfHypQ s tq)
    (hXA : routeXA s = .selfA → SelfAHyp s ta)
    (hA : ¬ NomName nom s.src.base.S A) (hB : ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXQ s ρ t P tq ta A B := by
  unfold kmEntailsXQ
  by_cases hr : SelfARoute s
  · have hr' : routeXA s = .selfA := by unfold routeXA; rw [if_pos hr]
    have H := hXA hr'
    rw [hr', fentailsX_selfA nom hr.2.2]
    exact km_aboxX_run_entails rfl rfl H.cov H.neg H.ab H.self H.irr H.trans A B
  · rw [routeXA_x hr]
    have hD' : routeX s ≠ .decline := fun h => hD (by rw [routeXA_x hr, h])
    by_cases hs : s.selfs = []
    · rw [fentailsX_nil nom hs]
      have hk := km_composedP_entails s.src ρ hq t P (hS hs) (hT hs) (hG hs) (hP hs) (hPQ hs) hA hB
      unfold routeX
      rw [if_pos hs]
      cases hp : routeP s.src <;> exact hk
    · obtain ⟨hr2, ht⟩ := routeX_self hs hD'
      have H := hX hr2
      rw [hr2, fentailsX_self nom ht]
      exact (km_sriqgxq_entails_iff H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT H.card
        H.inv H.self A B).symm

/-- **All CB routes with Self and individuals, consistency, no loop-role
condition.** -/
theorem km_composedXQ_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (hD : routeXA s ≠ .x .decline)
    (hT : s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : routeX s = .self → SelfHypQ s tq)
    (hXA : routeXA s = .selfA → SelfAHyp s ta) :
    FConsistentX nom s ↔ kmConsistentXQ s ρ t P tq ta := by
  unfold kmConsistentXQ
  by_cases hr : SelfARoute s
  · have hr' : routeXA s = .selfA := by unfold routeXA; rw [if_pos hr]
    have H := hXA hr'
    rw [hr', fconsistentX_selfA nom hr]
    exact km_aboxX_run_consistent rfl rfl H.cov H.neg H.ab H.self H.irr H.trans
  · rw [routeXA_x hr]
    have hD' : routeX s ≠ .decline := fun h => hD (by rw [routeXA_x hr, h])
    by_cases hs : s.selfs = []
    · rw [fconsistentX_nil nom hs]
      have hk := km_composedP_consistent s.src ρ hq t P (hT hs) (hG hs) (hP hs) (hPs hs) (hPc hs)
      unfold routeX
      rw [if_pos hs]
      cases hp : routeP s.src <;> exact hk
    · obtain ⟨hr2, ht⟩ := routeX_self hs hD'
      have H := hX hr2
      rw [hr2, fconsistentX_self nom ht]
      exact (km_sriqgxq_consistent_iff H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
        H.card H.inv H.self).symm

end EndToEnd

end ContextCalculus.CBAlg.ComposedXQ
