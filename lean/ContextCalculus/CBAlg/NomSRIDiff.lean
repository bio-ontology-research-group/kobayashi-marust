import ContextCalculus.CBAlg.NomSRI

/-!
# `DifferentIndividuals` together with an RBox

`NomNeg.copy_modelN` gives every individual a fresh element (a copy of its
value) so that distinct individuals denote distinct elements.  Roles in the
copy are pulled back along the projection `pr`, and pulling a relation back
along a map keeps every Horn role axiom: an inclusion `S ⊑ R` and a chain
`S₁ ∘ S₂ ⊑ R` hold in the copy as soon as they hold in the original
(`rmodel_copy`).  So the copy construction extends to the source of
`NomSRI` (negative nominals, an RBox of chains and transitivity, class-name
and role assertions, negative role assertions):

* `copy_modelS`: the copy of a model of that source is a model with an
  injective naming of the individuals;
* `nsriD_consistent_iff`, `nsriD_entails_iff`: `DifferentIndividuals`
  between distinct names changes no answer;
* `km_nsriD_run_consistent`, `km_nsriD_run_entails`: the engine's run of
  `NomSRI` (which does not contain KM's constraints `a ≈ b → ⊥`; they never
  fire, `DL8Inert.der_drop`) reads the answers with the pairs off.
-/

namespace ContextCalculus.CBAlg.NomSRIDiff

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI FrontTrans

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

variable {nom : Ind → CN} {S : List Ind}

section Copy

variable {D : Type}

theorem skRole_copy (I : DInterp CN RN D) (ind : Ind → D) (R : RSym RN) (x y : D ⊕ Ind) :
    skRole (copyI nom S I ind) R x y ↔ skRole I R (NomNeg.pr ind x) (NomNeg.pr ind y) := by
  cases R <;> exact Iff.rfl

/-- Pulling the roles back along `pr` keeps the RBox. -/
theorem rmodel_copy {I : DInterp CN RN D} {ind : Ind → D} {Rb : RBox (RSym RN)}
    (h : RModel (rI I) Rb) : RModel (rI (copyI nom S I ind)) Rb := by
  refine ⟨fun p hp d e he => ?_, fun p hp d m e h1 h2 => ?_⟩
  · exact (skRole_copy I ind _ d e).2 (h.1 p hp _ _ ((skRole_copy I ind _ d e).1 he))
  · exact (skRole_copy I ind _ d e).2
      (h.2 p hp _ _ _ ((skRole_copy I ind _ d m).1 h1) ((skRole_copy I ind _ m e).1 h2))

variable {O : List (Axiom CN RN)} {Rb : RBox (RSym RN)} {Ab : ABox CN RN Ind}
  {negs : List (RN × Ind × Ind)}

/-- **The copy of a source model of `NomSRI`** is a source model in which
the individuals denote distinct elements. -/
theorem copy_modelS (hinj : Function.Injective nom) (hsrc : SrcNegS nom S O Ab negs)
    {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelN nom S I ind O Rb Ab negs) :
    SModelN nom S (copyI nom S I ind) Sum.inr O Rb Ab negs := by
  have hN : DModelN nom S I ind O Ab negs :=
    ⟨⟨hI.1.1.1.1, hI.1.2.1, hI.1.2.2.1⟩, hI.2.1, hI.2.2⟩
  have hC := copy_modelN hinj hsrc hN
  exact ⟨⟨⟨⟨hC.1.1, fun _ h => by cases h⟩, rmodel_copy hI.1.1.2⟩, hC.1.2.1, hC.1.2.2,
    fun _ h => by cases h⟩, hC.2.1, hC.2.2⟩

end Copy

variable (nom S) in
/-- Consistency with `DifferentIndividuals` pairs. -/
def SConsistentND (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) (diffs : List (Ind × Ind)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O Rb Ab negs ∧
    ∀ p ∈ diffs, ind p.1 ≠ ind p.2

variable (nom S) in
def SEntailsND (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) (diffs : List (Ind × Ind)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O Rb Ab negs →
    (∀ p ∈ diffs, ind p.1 ≠ ind p.2) → ∀ d, I.conc A d → I.conc B d

variable {O : List (Axiom CN RN)} {Rb : RBox (RSym RN)} {Ab : ABox CN RN Ind}
  {negs : List (RN × Ind × Ind)}

theorem nsriD_consistent_iff (hinj : Function.Injective nom) (hsrc : SrcNegS nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2) :
    SConsistentND nom S O Rb Ab negs diffs ↔ SConsistentN nom S O Rb Ab negs := by
  constructor
  · rintro ⟨D, I, ind, hI, -⟩; exact ⟨D, I, ind, hI⟩
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨_, _, _, copy_modelS hinj hsrc hI, fun p hp h => hd p hp (Sum.inr_injective h)⟩

theorem nsriD_entails_iff (hinj : Function.Injective nom) (hsrc : SrcNegS nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    SEntailsND nom S O Rb Ab negs diffs A B ↔ SEntailsN nom S O Rb Ab negs A B := by
  classical
  constructor
  · intro h D I ind hI d hAd
    have h2 := h _ _ _ (copy_modelS hinj hsrc hI)
      (fun p hp h => hd p hp (Sum.inr_injective h)) (.inl d) (by
        change (if NomName nom S A then _ else _); rw [if_neg hA]; exact hAd)
    change (if NomName nom S B then _ else _) at h2
    rw [if_neg hB] at h2; exact h2
  · intro h D I ind hI _ d hAd; exact h D I ind hI d hAd

section EndToEnd

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] {encs : List (Enc CN RN)} {intro : Concept CN RN → Bool}
  {rs : List RN}

variable {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **`DifferentIndividuals` with an RBox, end to end: consistency.**  For the
source of `km_nsri_run_consistent` with `DifferentIndividuals` pairs of
distinct names, the ontology is consistent iff the saturated ground context
of the engine's run does not hold the empty clause. -/
theorem km_nsriD_run_consistent (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab) (hinj : Function.Injective nom)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ tcN nom intro O rs negs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (tcN nom intro O rs negs) Rb e ∧ EncAdm Rb e)
    (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SConsistentND nom S O Rb Ab negs diffs ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  rw [nsriD_consistent_iff hinj hsrc hd]
  exact km_nsri_run_consistent hL hAf hinj hcov hneg htr henc hmir hsubT hinv hab hsrc hirr htrans

/-- **End to end: subsumption** with `DifferentIndividuals` pairs. -/
theorem km_nsriD_run_entails (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab) (hinj : Function.Injective nom)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ tcN nom intro O rs negs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (tcN nom intro O rs negs) Rb e ∧ EncAdm Rb e)
    (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs)
    {diffs : List (Ind × Ind)} (hd : ∀ p ∈ diffs, p.1 ≠ p.2)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    SEntailsND nom S O Rb Ab negs diffs A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [nsriD_entails_iff hinj hsrc hd hA hB]
  exact km_nsri_run_entails hL hAf hinj hcov hneg htr henc hmir hsubT hinv hab hsrc hirr htrans hA hB

end EndToEnd

end ContextCalculus.CBAlg.NomSRIDiff
