import ContextCalculus.CBAlg.ComposedXQ
import ContextCalculus.CBAlg.GroundSelfSRI

/-!
# The router with Self, individuals and an RBox

`ComposedXQ`'s router declines Self axioms with individuals unless the
source has no RBox (`ComposedXA.SelfAOK`).  `GroundSelfSRI` covers Self with
an ABox and an RBox (inclusions, inverse roles, chains, transitivity) on
KM's ground route, for ABoxes of class-name and role assertions and without
number restrictions, nominals, negative role assertions or identity
assertions (`SelfROK`).  `routeXR` sends those sources to that route
(`.selfR`) and every other source where `ComposedXQ` sends it.

* **`km_composedXR_entails`**, **`km_composedXR_consistent`**: for every
  source the router does not decline, the source answer iff the published
  answer of the picked route, under that route's hypotheses.
-/

namespace ContextCalculus.CBAlg.ComposedXR

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with Self, individuals and possibly an RBox that the ground
route with the marker encoding takes. -/
def SelfROK (s : SrcX CN RN Ind) : Prop :=
  s.src.base.X = [] ∧ s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧
    s.src.sames = []

def SelfRRoute (s : SrcX CN RN Ind) : Prop := s.selfs ≠ [] ∧ ¬ TBoxOnly s.src.base ∧ SelfROK s

instance (s : SrcX CN RN Ind) : Decidable (SelfRRoute s) := by
  unfold SelfRRoute SelfROK; infer_instance

inductive RouteXR | xa : RouteXA → RouteXR | selfR

/-- **The router with Self, individuals and an RBox**: `ComposedXA`'s
`.selfA` first, then the new route, then `routeX`. -/
noncomputable def routeXR (s : SrcX CN RN Ind) : RouteXR :=
  if SelfARoute s then .xa .selfA else if SelfRRoute s then .selfR else .xa (.x (routeX s))

variable (nom : Ind → CN)

theorem fmodelX_selfR {s : SrcX CN RN Ind} (h : SelfROK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGAX I ind s.src.base.O s.src.base.Rb s.src.base.Ab s.selfs := by
  obtain ⟨hX, hS, hn, hd, hsa⟩ := h
  constructor
  · rintro ⟨⟨⟨hm, -, -, -⟩, -⟩, hx⟩
    rw [hX] at hm
    exact ⟨hm, hx⟩
  · rintro ⟨hm, hx⟩
    refine ⟨⟨⟨by rw [hX]; exact hm, ?_, ?_, ?_⟩, ?_⟩, hx⟩
    · rw [hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h

theorem fentailsX_selfR {s : SrcX CN RN Ind} (h : SelfROK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsAX s.src.base.O s.src.base.Rb s.src.base.Ab s.selfs A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_selfR nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_selfR nom h I ind).1 hm) d hA

theorem ind_of_selfR {s : SrcX CN RN Ind} (h : SelfRRoute s) : Nonempty Ind := by
  obtain ⟨-, hT, -, hS, hn, hd, -⟩ := h
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_selfR {s : SrcX CN RN Ind} (h : SelfRRoute s) :
    FConsistentX nom s ↔ SGConsistentAX s.src.base.O s.src.base.Rb s.src.base.Ab s.selfs := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_selfR nom h.2.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_selfR h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_selfR nom h.2.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

abbrev LR_ (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) :=
  FrontSelf.elimS (trSX intro s.src.base.O rs (mkS encs) s.selfs)

abbrev AR_ (s : SrcX CN RN Ind) := (trAS (MK := ℕ × ℕ) s.src.base.Ab).map renA

/-- The engine's interning and ground order of the new route. -/
structure TuneR (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) where
  fr : FinOf (symsF (LR_ intro rs encs s)) → ℕ
  rr : FinOf (symsRG (LR_ intro rs encs s) (AR_ s)) → ℕ
  bwd : FinOf (symsRG (LR_ intro rs encs s) (AR_ s)) → Bool
  fwd : FinOf (symsRG (LR_ intro rs encs s) (AR_ s)) → Bool
  ordG : GA (FinOf (symsF (LR_ intro rs encs s)))
      (FinOf (symsCG (LR_ intro rs encs s) (AR_ s) (namesSX CN RN)))
      (FinOf (symsRG (LR_ intro rs encs s) (AR_ s))) Ind →
    GA (FinOf (symsF (LR_ intro rs encs s)))
      (FinOf (symsCG (LR_ intro rs encs s) (AR_ s) (namesSX CN RN)))
      (FinOf (symsRG (LR_ intro rs encs s) (AR_ s))) Ind → Prop

noncomputable abbrev runR (s : SrcX CN RN Ind) (tr : TuneR intro rs encs s) :=
  kmGRun (LR_ intro rs encs s) (AR_ s) (namesSX CN RN) tr.fr tr.rr tr.bwd tr.fwd tr.ordG

/-- The hypotheses of the new route (those of `km_sriX_abox_run_*`). -/
structure SelfRHyp (s : SrcX CN RN Ind) (tr : TuneR intro rs encs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  adm : ∀ oc ∈ Front.tr intro s.src.base.O rs, TrAdm encs s.src.base.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (Front.tr intro s.src.base.O rs) s.src.base.Rb e ∧ EncAdm s.src.base.Rb e
  mir : Mirror ivS s.src.base.Rb
  subT : ∀ p ∈ s.src.base.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.src.base.O rs
  inv : InvBridged s.src.base.Rb rs
  ab : AtomicAB rs s.src.base.Ab
  self : SelfOK s.src.base.Rb rs s.selfs
  irr : ∀ a, ¬ tr.ordG a a
  trans : ∀ a b c, tr.ordG a b → tr.ordG b c → tr.ordG a c

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXR (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (A B : CN) : Prop :=
  match routeXR s with
  | .selfR =>
    PClause.bot ∈ (runR s tr).1 ∨
      PClause.bot ∈ (runR s tr).2 (.inl (some (pull _ (.inl (.inl (.inl A)))))) ∨
      unitC (.cx (pull _ (.inl (.inl (.inl B))))) ∈ (runR s tr).2 (.inl (some (pull _ (.inl (.inl (.inl A))))))
  | .xa _ => kmEntailsXQ s ρ t P tq ta A B

/-- What is published for consistency. -/
def kmConsistentXR (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) : Prop :=
  match routeXR s with
  | .selfR => PClause.bot ∉ (runR s tr).1
  | .xa _ => kmConsistentXQ s ρ t P tq ta

theorem routeXR_xa {s : SrcX CN RN Ind} (h : ¬ SelfRRoute s ∨ SelfARoute s) :
    routeXR s = .xa (routeXA s) := by
  unfold routeXR routeXA
  by_cases ha : SelfARoute s
  · rw [if_pos ha, if_pos ha]
  · rw [if_neg ha, if_neg ha, if_neg (h.resolve_right ha)]

/-- **All CB routes with Self, individuals and an RBox, subsumption.** -/
theorem km_composedXR_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) {A B : CN}
    (hD : routeXR s ≠ .xa (.x .decline))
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
    (hXR : routeXR s = .selfR → SelfRHyp s tr)
    (hA : ¬ NomName nom s.src.base.S A) (hB : ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXR s ρ t P tq ta tr A B := by
  unfold kmEntailsXR
  by_cases hr : SelfRRoute s ∧ ¬ SelfARoute s
  · have hr' : routeXR s = .selfR := by unfold routeXR; rw [if_neg hr.2, if_pos hr.1]
    have H := hXR hr'
    rw [hr', fentailsX_selfR nom hr.1.2.2]
    exact km_sriX_abox_run_entails rfl rfl H.cov H.neg H.adm H.enc H.mir H.subT H.inv H.ab H.self
      H.irr H.trans A B
  · have h' : ¬ SelfRRoute s ∨ SelfARoute s := by
      by_cases ha : SelfARoute s
      · exact Or.inr ha
      · exact Or.inl (fun h => hr ⟨h, ha⟩)
    rw [routeXR_xa h']
    exact km_composedXQ_entails s ρ hq t P tq ta (fun h => hD (by rw [routeXR_xa h', h])) hS hT hG
      hP hPQ hX hXA hA hB

/-- **All CB routes with Self, individuals and an RBox, consistency.** -/
theorem km_composedXR_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (hD : routeXR s ≠ .xa (.x .decline))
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
    (hXA : routeXA s = .selfA → SelfAHyp s ta)
    (hXR : routeXR s = .selfR → SelfRHyp s tr) :
    FConsistentX nom s ↔ kmConsistentXR s ρ t P tq ta tr := by
  unfold kmConsistentXR
  by_cases hr : SelfRRoute s ∧ ¬ SelfARoute s
  · have hr' : routeXR s = .selfR := by unfold routeXR; rw [if_neg hr.2, if_pos hr.1]
    have H := hXR hr'
    rw [hr', fconsistentX_selfR nom hr.1]
    exact km_sriX_abox_run_consistent rfl rfl H.cov H.neg H.adm H.enc H.mir H.subT H.inv H.ab H.self
      H.irr H.trans
  · have h' : ¬ SelfRRoute s ∨ SelfARoute s := by
      by_cases ha : SelfARoute s
      · exact Or.inr ha
      · exact Or.inl (fun h => hr ⟨h, ha⟩)
    rw [routeXR_xa h']
    exact km_composedXQ_consistent s ρ hq t P tq ta (fun h => hD (by rw [routeXR_xa h', h])) hT hG
      hP hPs hPc hX hXA

end EndToEnd

end ContextCalculus.CBAlg.ComposedXR
