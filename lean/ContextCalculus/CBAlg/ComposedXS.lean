import ContextCalculus.CBAlg.ComposedXN
import ContextCalculus.CBAlg.AtLeastSRI

/-!
# The router with at-least restrictions, an RBox and an ABox

`ComposedXN`'s at-least route (`.atl`) needs an empty RBox.  `AtLeastSRI`
covers at-least restrictions with an RBox of role inclusions, chains and
transitivity (KM's marker encoding) and an ABox of class-name and role
assertions on KM's ground route.  `routeXS` sends those sources (`AtlSOK`:
no Self, nominals, negative or identity assertions; a non-empty RBox;
class assertions of class names), when `ComposedI`'s router would send
them to the ground run, to that route (`.atlS`), and every other source
where `ComposedXN` sends it.

* **`km_composedXS_entails`**, **`km_composedXS_consistent`**: for every
  source the router does not decline, the source answer iff the published
  answer of the picked route, under that route's hypotheses.
-/

namespace ContextCalculus.CBAlg.ComposedXS

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with at-least restrictions, an RBox and individuals that the new
route takes. -/
def AtlSOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ AtLeastOnly s.src.base.X ∧ s.src.base.Rb ≠ ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = [] ∧
    ∀ p ∈ s.src.base.Ab.cas, ∃ A, p.1 = .atom A

def AtlSRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ AtlSOK s

inductive RouteXS | xn : RouteXN → RouteXS | atlS

open Classical in
/-- **The router with at-least restrictions, an RBox and individuals**: the
new route first, then `routeXN`. -/
noncomputable def routeXS (s : SrcX CN RN Ind) : RouteXS :=
  if AtlSRoute s then .atlS else .xn (routeXN s)

variable (nom : Ind → CN)

theorem fmodelX_atlS {s : SrcX CN RN Ind} (h : AtlSOK s) {D : Type} (I : DInterp CN RN D)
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

theorem fentailsX_atlS {s : SrcX CN RN Ind} (h : AtlSOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atlS nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atlS nom h I ind).1 hm) d hA

theorem ind_of_atlS {s : SrcX CN RN Ind} (h : AtlSRoute s) : Nonempty Ind := by
  obtain ⟨hg, -, -, -, -, hS, hn, hd, hsa, -⟩ := h
  have hT : ¬ TBoxOnly s.src.base := by
    intro hT; unfold routeI at hg; rw [if_pos ⟨hT, hsa⟩] at hg; cases hg
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_atlS {s : SrcX CN RN Ind} (h : AtlSRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X s.src.base.Rb s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_atlS nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_atlS h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_atlS nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The clauses of the new route: KM's clauses with the marker families,
without the inequation clauses. -/
abbrev LS_ (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN)) (s : SrcX CN RN Ind) :=
  dropNe (kmSG intro s.src.base.O rs s.src.base.X (mkS encs))

abbrev AS_ (s : SrcX CN RN Ind) := trAS (MK := ℕ × ℕ) s.src.base.Ab

/-- The engine's interning and ground order of the new route. -/
structure TuneS (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (s : SrcX CN RN Ind) where
  fr : FinOf (symsF (LS_ intro rs encs s)) → ℕ
  rr : FinOf (symsRG (LS_ intro rs encs s) (AS_ s)) → ℕ
  bwd : FinOf (symsRG (LS_ intro rs encs s) (AS_ s)) → Bool
  fwd : FinOf (symsRG (LS_ intro rs encs s) (AS_ s)) → Bool
  ordG : GA (FinOf (symsF (LS_ intro rs encs s)))
      (FinOf (symsCG (LS_ intro rs encs s) (AS_ s) (namesEX CN RN)))
      (FinOf (symsRG (LS_ intro rs encs s) (AS_ s))) Ind →
    GA (FinOf (symsF (LS_ intro rs encs s)))
      (FinOf (symsCG (LS_ intro rs encs s) (AS_ s) (namesEX CN RN)))
      (FinOf (symsRG (LS_ intro rs encs s) (AS_ s))) Ind → Prop

noncomputable abbrev runS (s : SrcX CN RN Ind) (ts : TuneS intro rs encs s) :=
  kmGRun (LS_ intro rs encs s) (AS_ s) (namesEX CN RN) ts.fr ts.rr ts.bwd ts.fwd ts.ordG

/-- The hypotheses of the new route (those of `km_atlS_abox_run_*`). -/
structure AtlSHyp (s : SrcX CN RN Ind) (ts : TuneS intro rs encs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  tr : ∀ oc ∈ trG intro s.src.base.O rs s.src.base.X, TrAdm encs s.src.base.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trG intro s.src.base.O rs s.src.base.X) s.src.base.Rb e ∧
    EncAdm s.src.base.Rb e
  mir : Mirror ivS s.src.base.Rb
  subT : ∀ p ∈ s.src.base.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.src.base.O rs
  inv : InvBridged s.src.base.Rb rs
  ab : AtomicAB rs s.src.base.Ab
  irr : ∀ a, ¬ ts.ordG a a
  trans : ∀ a b c, ts.ordG a b → ts.ordG b c → ts.ordG a c

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXS (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s) (A B : CN) : Prop :=
  match routeXS s with
  | .atlS =>
    PClause.bot ∈ (runS s ts).1 ∨
      PClause.bot ∈ (runS s ts).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈ (runS s ts).2 (.inl (some (pull _ (.inl (.inl A)))))
  | .xn _ => kmEntailsXN s ρ t P tq ta tr tn A B

/-- What is published for consistency. -/
def kmConsistentXS (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s) : Prop :=
  match routeXS s with
  | .atlS => PClause.bot ∉ (runS s ts).1
  | .xn _ => kmConsistentXN s ρ t P tq ta tr tn

theorem routeXS_xn {s : SrcX CN RN Ind} (h : ¬ AtlSRoute s) : routeXS s = .xn (routeXN s) := by
  unfold routeXS; rw [if_neg h]

theorem routeXS_atlS {s : SrcX CN RN Ind} (h : AtlSRoute s) : routeXS s = .atlS := by
  unfold routeXS; rw [if_pos h]

/-- **All CB routes with at-least restrictions, an RBox and individuals,
subsumption.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlSRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXS_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) {A B : CN}
    (hD : routeXS s ≠ .xn (.xr (.xa (.x .decline))))
    (hS : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : routeXS s = .atlS → AtlSHyp s ts)
    (hA : ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A) (hB : ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXS s ρ t P tq ta tr tn ts A B := by
  unfold kmEntailsXS
  by_cases hr : AtlSRoute s
  · have H := hXS (routeXS_atlS hr)
    rw [routeXS_atlS hr, fentailsX_atlS nom hr.2]
    exact km_atlS_abox_run_entails rfl rfl hr.2.2.2.1 H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
      H.inv H.ab H.irr H.trans A B
  · rw [routeXS_xn hr]
    exact km_composedXN_entails s ρ hq t P tq ta tr tn (fun h => hD (by rw [routeXS_xn hr, h])) (hS hr) (hT hr)
      (hG hr) (hP hr) (hPQ hr) (hX hr) (hXA hr) (hXR hr) (hXN hr) (hA hr) (hB hr)

/-- **All CB routes with at-least restrictions, an RBox and individuals,
consistency.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlSRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXS_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s)
    (hD : routeXS s ≠ .xn (.xr (.xa (.x .decline))))
    (hT : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : routeXS s = .atlS → AtlSHyp s ts) :
    FConsistentX nom s ↔ kmConsistentXS s ρ t P tq ta tr tn ts := by
  unfold kmConsistentXS
  by_cases hr : AtlSRoute s
  · have H := hXS (routeXS_atlS hr)
    rw [routeXS_atlS hr, fconsistentX_atlS nom hr]
    exact km_atlS_abox_run_consistent rfl rfl hr.2.2.2.1 H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
      H.inv H.ab H.irr H.trans
  · rw [routeXS_xn hr]
    exact km_composedXN_consistent s ρ hq t P tq ta tr tn (fun h => hD (by rw [routeXS_xn hr, h])) (hT hr) (hG hr)
      (hP hr) (hPs hr) (hPc hr) (hX hr) (hXA hr) (hXR hr) (hXN hr)

end EndToEnd

end ContextCalculus.CBAlg.ComposedXS
