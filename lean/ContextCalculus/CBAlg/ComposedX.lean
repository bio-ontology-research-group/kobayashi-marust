import ContextCalculus.CBAlg.ComposedP
import ContextCalculus.CBAlg.FrontSRIQX

/-!
# The router with Self

The source type of `ComposedP` with a list of Self axioms (`SrcX`:
`A ⊑ ∃R.Self`, `∃R.Self ⊑ A`, `A ⊑ ¬∃R.Self`, `Reflexive(R)`,
`Irreflexive(R)`).  The router `routeX`:

* no Self axiom: `routeP` (TBox run, shortcut, ground run, positive route);
* Self axioms and no individual, no `SameIndividual`: the TBox run on the
  loop-free clause set of `FrontSRIQX` (`.self`);
* Self axioms together with individuals: **declined** (`.decline`); no CB
  theorem covers Self with an ABox or with nominals.

* **`fentailsX_self`**, **`fconsistentX_self`**: on the Self route the
  union's semantics is `FrontSRIQX`'s source semantics.
* **`km_composedX_entails`**, **`km_composedX_consistent`**: one statement
  for all five routes the router does not decline: the source answer iff
  KM's published answer of that route, under that route's hypotheses.
-/

namespace ContextCalculus.CBAlg.ComposedX

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- A source of the union with Self axioms. -/
structure SrcX (CN RN Ind : Type) where
  src : SrcI CN RN Ind
  selfs : List (SelfAx CN RN)

variable (nom : Ind → CN)

def FModelX {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (s : SrcX CN RN Ind) : Prop :=
  FModelI nom I ind s.src ∧ ∀ x ∈ s.selfs, SelfHolds I x

def FConsistentX (s : SrcX CN RN Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Nonempty D ∧ FModelX nom I ind s

def FEntailsX (s : SrcX CN RN Ind) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), FModelX nom I ind s →
    ∀ d, I.conc A d → I.conc B d

inductive Route6 | tbox | skip | ground | pos | self | decline

open Classical in
/-- **The router with Self.** -/
noncomputable def routeX (s : SrcX CN RN Ind) : Route6 :=
  if s.selfs = [] then
    match routeP s.src with
    | .tbox => .tbox
    | .skip => .skip
    | .ground => .ground
    | .pos => .pos
  else if TBoxOnly s.src.base ∧ s.src.sames = [] then .self else .decline

theorem fentailsX_nil {s : SrcX CN RN Ind} (h : s.selfs = []) (A B : CN) :
    FEntailsX nom s A B ↔ FEntailsI nom s.src A B := by
  constructor
  · intro hE D I ind hm; exact hE D I ind ⟨hm, by rw [h]; simp⟩
  · intro hE D I ind hm; exact hE D I ind hm.1

theorem fconsistentX_nil {s : SrcX CN RN Ind} (h : s.selfs = []) :
    FConsistentX nom s ↔ FConsistentI nom s.src := by
  constructor
  · rintro ⟨D, I, ind, hne, hm⟩; exact ⟨D, I, ind, hne, hm.1⟩
  · rintro ⟨D, I, ind, hne, hm⟩; exact ⟨D, I, ind, hne, hm, by rw [h]; simp⟩

theorem fmodelX_self {s : SrcX CN RN Ind} (h : TBoxOnly s.src.base ∧ s.src.sames = []) {D : Type}
    (I : DInterp CN RN D) (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGX I s.src.base.O s.src.base.X s.src.base.Rb s.selfs := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  constructor
  · rintro ⟨⟨hm, -⟩, hx⟩; exact ⟨hm.1.1, hx⟩
  · rintro ⟨hm, hx⟩
    refine ⟨⟨⟨⟨hm, ?_, ?_, fun _ h => by cases h⟩, ?_, ?_, ?_⟩, ?_⟩, hx⟩
    · rw [h1]; intro _ h; cases h
    · rw [h2]; intro _ h; cases h
    · rw [h3]; intro _ h; cases h
    · rw [h4]; intro _ h; cases h
    · rw [h5]; intro _ h; cases h
    · rw [h6]; intro _ h; cases h

/-- **On the Self route the union's answers are those of `FrontSRIQX`.** -/
theorem fentailsX_self {s : SrcX CN RN Ind} (h : TBoxOnly s.src.base ∧ s.src.sames = []) (A B : CN) :
    FEntailsX nom s A B ↔ SGXEntails s.src.base.O s.src.base.X s.src.base.Rb s.selfs A B := by
  constructor
  · intro hE D I hm d hA; exact hE D I (fun _ => d) ((fmodelX_self nom h I _).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ((fmodelX_self nom h I ind).1 hm) d hA

theorem fconsistentX_self {s : SrcX CN RN Ind} (h : TBoxOnly s.src.base ∧ s.src.sames = []) :
    FConsistentX nom s ↔ SGXConsistent s.src.base.O s.src.base.X s.src.base.Rb s.selfs := by
  constructor
  · rintro ⟨D, I, ind, hne, hm⟩; exact ⟨D, I, hne, (fmodelX_self nom h I ind).1 hm⟩
  · rintro ⟨D, I, ⟨d⟩, hm⟩; exact ⟨D, I, fun _ => d, ⟨d⟩, (fmodelX_self nom h I _).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The engine's interning of the loop-free clause set of the Self route. -/
structure TuneX (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) where
  fr : GF (elimGX intro s.src.base.O rs s.src.base.X encs s.selfs) → ℕ
  rid : GR (elimGX intro s.src.base.O rs s.src.base.X encs s.selfs) → ℕ

variable {nom}

/-- KM's run of the Self route. -/
noncomputable abbrev runX (s : SrcX CN RN Ind) (tx : TuneX intro rs encs s) :=
  saturateE (rustSetupE (finLE (elimGX intro s.src.base.O rs s.src.base.X encs s.selfs)
    (symsGX intro s.src.base.O rs s.src.base.X encs s.selfs)) tx.fr tx.rid)

/-- What KM publishes for `A ⊑ B`. -/
def kmEntailsX (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s) (A B : CN) : Prop :=
  match routeX s with
  | .self =>
    PClause.bot ∈ runX s tx (.inl (some (gxname intro s.src.base.O rs s.src.base.X encs s.selfs A))) ∨
      EqGlobal.unitG (.p (.c (gxname intro s.src.base.O rs s.src.base.X encs s.selfs B)) none) ∈
        runX s tx (.inl (some (gxname intro s.src.base.O rs s.src.base.X encs s.selfs A)))
  | .decline => False
  | _ => kmEntailsP s.src ρ t P A B

/-- What KM publishes for consistency. -/
def kmConsistentX (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s) : Prop :=
  match routeX s with
  | .self => PClause.bot ∉ runX s tx (.inl none)
  | .decline => False
  | _ => kmConsistentP s.src ρ t P

/-- The hypotheses of the Self route (those of `km_sriqgx_entails_iff`). -/
structure SelfHyp (s : SrcX CN RN Ind) (tx : TuneX intro rs encs s) : Prop where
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
  loop : ∃ Lr : RSym RN → Prop,
    ∀ oc ∈ kmSGX intro s.src.base.O rs s.src.base.X (mkS encs) s.selfs, LoopOK Lr oc

theorem kmEntailsX_nil {s : SrcX CN RN Ind} (h : s.selfs = []) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s)
    (A B : CN) : kmEntailsX s ρ t P tx A B ↔ kmEntailsP s.src ρ t P A B := by
  unfold kmEntailsX routeX
  rw [if_pos h]
  cases routeP s.src <;> exact Iff.rfl

theorem kmConsistentX_nil {s : SrcX CN RN Ind} (h : s.selfs = []) (ρ : Ind → Ind)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s) :
    kmConsistentX s ρ t P tx ↔ kmConsistentP s.src ρ t P := by
  unfold kmConsistentX routeX
  rw [if_pos h]
  cases routeP s.src <;> exact Iff.rfl

theorem routeX_self {s : SrcX CN RN Ind} (hs : s.selfs ≠ []) (hD : routeX s ≠ .decline) :
    routeX s = .self ∧ TBoxOnly s.src.base ∧ s.src.sames = [] := by
  unfold routeX at hD ⊢
  rw [if_neg hs] at hD ⊢
  by_cases ht : TBoxOnly s.src.base ∧ s.src.sames = []
  · rw [if_pos ht]; exact ⟨rfl, ht⟩
  · rw [if_neg ht] at hD; exact absurd rfl hD

/-- **All CB routes with Self, subsumption**: for every source the router
does not decline, `A ⊑ B` between class names that are not nominals holds
iff KM's published answer of the route the router picks says so, under that
route's hypotheses. -/
theorem km_composedX_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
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
    (hX : routeX s = .self → SelfHyp s tx)
    (hA : ¬ NomName nom s.src.base.S A) (hB : ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsX s ρ t P tx A B := by
  by_cases hs : s.selfs = []
  · rw [fentailsX_nil nom hs, kmEntailsX_nil hs]
    exact km_composedP_entails s.src ρ hq t P (hS hs) (hT hs) (hG hs) (hP hs) (hPQ hs) hA hB
  · obtain ⟨hr, ht⟩ := routeX_self hs hD
    have H := hX hr
    obtain ⟨Lr, hL⟩ := H.loop
    unfold kmEntailsX
    rw [hr, fentailsX_self nom ht]
    exact (km_sriqgx_entails_iff hL H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT H.card
      H.inv H.self A B).symm

/-- **All CB routes with Self, consistency.** -/
theorem km_composedX_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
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
    (hX : routeX s = .self → SelfHyp s tx) :
    FConsistentX nom s ↔ kmConsistentX s ρ t P tx := by
  by_cases hs : s.selfs = []
  · rw [fconsistentX_nil nom hs, kmConsistentX_nil hs]
    exact km_composedP_consistent s.src ρ hq t P (hT hs) (hG hs) (hP hs) (hPs hs) (hPc hs)
  · obtain ⟨hr, ht⟩ := routeX_self hs hD
    have H := hX hr
    obtain ⟨Lr, hL⟩ := H.loop
    unfold kmConsistentX
    rw [hr, fconsistentX_self nom ht]
    exact (km_sriqgx_consistent_iff hL H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT H.card
      H.inv H.self).symm

end EndToEnd

end ContextCalculus.CBAlg.ComposedX
