import ContextCalculus.CBAlg.ComposedX
import ContextCalculus.CBAlg.FrontSRIQXL

/-!
# The router with Self, with the source-level loop-role condition

`ComposedX.SelfHyp` asks for the clause-level condition `LoopOK Lr` on KM's
clause set.  `selfHyp_of_src` gives it from `FrontSRIQXL.LoopSrc`, a
condition on the source ontology (positive Self roles in `Lr`, `Lr` closed
under the told inclusions and the bridges, no counted role in `Lr`), so
`km_composedX_entails` and `km_composedX_consistent` hold for every source
on the Self route that meets the other (frontend) hypotheses and has such a
set of loop roles (`km_composedXL_entails`, `km_composedXL_consistent`).
-/

namespace ContextCalculus.CBAlg.ComposedXL

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
  [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The hypotheses of the Self route with the source-level loop-role
condition. -/
structure SelfHypS (s : SrcX CN RN Ind) (tx : TuneX intro rs encs s) : Prop where
  fr : Function.Injective tx.fr
  rid : Function.Injective tx.rid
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
  loop : ∃ Lr : RSym RN → Prop, LoopSrc Lr s.src.base.O rs s.src.base.X s.selfs

theorem selfHyp_of_src {s : SrcX CN RN Ind} {tx : TuneX intro rs encs s} (H : SelfHypS s tx) :
    SelfHyp s tx :=
  ⟨H.fr, H.rid, H.cov, H.neg, H.cg, H.ng, H.tr, H.enc, H.mir, H.subT, H.card, H.inv, H.self,
    let ⟨Lr, hL⟩ := H.loop; ⟨Lr, loopOK_src hL encs⟩⟩

variable {nom : Ind → CN}

/-- **All CB routes with Self, subsumption, with the source-level
loop-role condition.** -/
theorem km_composedXL_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s)
    {A B : CN} (hD : routeX s ≠ .decline)
    (hS : s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : routeX s = .self → SelfHypS s tx)
    (hA : ¬ NomName nom s.src.base.S A) (hB : ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsX s ρ t P tx A B :=
  km_composedX_entails s ρ hq t P tx hD hS hT hG hP hPQ (fun h => selfHyp_of_src (hX h)) hA hB

/-- **All CB routes with Self, consistency, with the source-level
loop-role condition.** -/
theorem km_composedXL_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s)
    (hD : routeX s ≠ .decline)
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
    (hX : routeX s = .self → SelfHypS s tx) :
    FConsistentX nom s ↔ kmConsistentX s ρ t P tx :=
  km_composedX_consistent s ρ hq t P tx hD hT hG hP hPs hPc (fun h => selfHyp_of_src (hX h))

end ContextCalculus.CBAlg.ComposedXL
