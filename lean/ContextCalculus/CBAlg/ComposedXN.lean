import ContextCalculus.CBAlg.ComposedXR
import ContextCalculus.CBAlg.AtLeastGround

/-!
# The router with at-least restrictions and an ABox

`ComposedXR`'s ground route needs `X = []` (`GroundHyp.noX`): no theorem
covered number restrictions together with individuals.  `AtLeastGround`
covers at-least restrictions `A ⊑ ≥ n r.C` with an ABox of class and role
assertions on KM's ground route, with the Skolem inequation clauses left
out (`engine/src/ineqdrop.rs`), for ALCHI without an RBox of chains,
without Self, nominals, negative role assertions or identity assertions
(`AtlOK`).  `routeXN` sends those sources, when `ComposedI`'s router would
send them to the ground run, to that route (`.atl`) and every other source
where `ComposedXR` sends it.

* **`km_composedXN_entails`**, **`km_composedXN_consistent`**: for every
  source the router does not decline, the source answer iff the published
  answer of the picked route, under that route's hypotheses.
-/

namespace ContextCalculus.CBAlg.ComposedXN

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources with at-least restrictions and individuals that the new route
takes. -/
def AtlOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ AtLeastOnly s.src.base.X ∧ s.src.base.Rb = ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = []

def AtlRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ AtlOK s

inductive RouteXN | xr : RouteXR → RouteXN | atl

open Classical in
/-- **The router with at-least restrictions and individuals**: the new
route first, then `routeXR`. -/
noncomputable def routeXN (s : SrcX CN RN Ind) : RouteXN :=
  if AtlRoute s then .atl else .xr (routeXR s)

variable (nom : Ind → CN)

theorem fmodelX_atl {s : SrcX CN RN Ind} (h : AtlOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGA I ind s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] := by
  obtain ⟨hx, -, -, hR, hS, hn, hd, hsa⟩ := h
  constructor
  · rintro ⟨⟨⟨hm, -, -, -⟩, -⟩, -⟩
    rw [hR] at hm
    exact hm
  · intro hm
    refine ⟨⟨⟨by rw [hR]; exact hm, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [NomNeg.NomOK, hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h
    · rw [hx]; intro _ h; cases h

theorem fentailsX_atl {s : SrcX CN RN Ind} (h : AtlOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atl nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_atl nom h I ind).1 hm) d hA

theorem ind_of_atl {s : SrcX CN RN Ind} (h : AtlRoute s) : Nonempty Ind := by
  obtain ⟨hg, -, -, -, -, hS, hn, hd, hsa⟩ := h
  have hT : ¬ TBoxOnly s.src.base := by
    intro hT; unfold routeI at hg; rw [if_pos ⟨hT, hsa⟩] at hg; cases hg
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_atl {s : SrcX CN RN Ind} (h : AtlRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_atl nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_atl h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_atl nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The clauses of the new route: KM's clauses without the inequation
clauses. -/
abbrev LN_ (intro : Concept CN RN → Bool) (rs : List RN) (s : SrcX CN RN Ind) :=
  dropNe (trQA intro s.src.base.O rs s.src.base.X s.src.base.Ab)

abbrev AN_ (s : SrcX CN RN Ind) := trAQ s.src.base.Ab

/-- The engine's interning and ground order of the new route. -/
structure TuneN (intro : Concept CN RN → Bool) (rs : List RN) (s : SrcX CN RN Ind) where
  fr : FinOf (symsF (LN_ intro rs s)) → ℕ
  rr : FinOf (symsRG (LN_ intro rs s) (AN_ s)) → ℕ
  bwd : FinOf (symsRG (LN_ intro rs s) (AN_ s)) → Bool
  fwd : FinOf (symsRG (LN_ intro rs s) (AN_ s)) → Bool
  ordG : GA (FinOf (symsF (LN_ intro rs s)))
      (FinOf (symsCG (LN_ intro rs s) (AN_ s) (namesE CN RN)))
      (FinOf (symsRG (LN_ intro rs s) (AN_ s))) Ind →
    GA (FinOf (symsF (LN_ intro rs s)))
      (FinOf (symsCG (LN_ intro rs s) (AN_ s) (namesE CN RN)))
      (FinOf (symsRG (LN_ intro rs s) (AN_ s))) Ind → Prop

noncomputable abbrev runN (s : SrcX CN RN Ind) (tn : TuneN intro rs s) :=
  kmGRun (LN_ intro rs s) (AN_ s) (namesE CN RN) tn.fr tn.rr tn.bwd tn.fwd tn.ordG

/-- The hypotheses of the new route (those of `km_atl_abox_run_*`). -/
structure AtlHyp (s : SrcX CN RN Ind) (tn : TuneN intro rs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  ab : ABoxOK rs s.src.base.Ab
  irr : ∀ a, ¬ tn.ordG a a
  trans : ∀ a b c, tn.ordG a b → tn.ordG b c → tn.ordG a c

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXN (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (A B : CN) : Prop :=
  match routeXN s with
  | .atl =>
    PClause.bot ∈ (runN s tn).1 ∨
      PClause.bot ∈ (runN s tn).2 (.inl (some (pull _ (.inl A)))) ∨
      unitC (.cx (pull _ (.inl B))) ∈ (runN s tn).2 (.inl (some (pull _ (.inl A))))
  | .xr _ => kmEntailsXR s ρ t P tq ta tr A B

/-- What is published for consistency. -/
def kmConsistentXN (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) : Prop :=
  match routeXN s with
  | .atl => PClause.bot ∉ (runN s tn).1
  | .xr _ => kmConsistentXR s ρ t P tq ta tr

theorem routeXN_xr {s : SrcX CN RN Ind} (h : ¬ AtlRoute s) : routeXN s = .xr (routeXR s) := by
  unfold routeXN; rw [if_neg h]

theorem routeXN_atl {s : SrcX CN RN Ind} (h : AtlRoute s) : routeXN s = .atl := by
  unfold routeXN; rw [if_pos h]

/-- **All CB routes with at-least restrictions and individuals,
subsumption.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXN_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) {A B : CN}
    (hD : routeXN s ≠ .xr (.xa (.x .decline)))
    (hS : ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : routeXN s = .atl → AtlHyp s tn)
    (hA : ¬ AtlRoute s → ¬ NomName nom s.src.base.S A) (hB : ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXN s ρ t P tq ta tr tn A B := by
  unfold kmEntailsXN
  by_cases hr : AtlRoute s
  · have H := hXN (routeXN_atl hr)
    rw [routeXN_atl hr, fentailsX_atl nom hr.2]
    exact km_atl_abox_run_entails rfl rfl hr.2.2.2.1 H.cov H.neg H.cg H.ng H.ab H.irr H.trans A B
  · rw [routeXN_xr hr]
    exact km_composedXR_entails s ρ hq t P tq ta tr (fun h => hD (by rw [routeXN_xr hr, h])) (hS hr) (hT hr)
      (hG hr) (hP hr) (hPQ hr) (hX hr) (hXA hr) (hXR hr) (hA hr) (hB hr)

/-- **All CB routes with at-least restrictions and individuals,
consistency.**
The hypotheses of the other routes are asked for only off the new route
(`¬ AtlRoute s`): unguarded, the inherited `hG` (`GroundHyp`, field
`noX : X = []`) could not be met by the new route's sources and the
statement would say nothing about them (fortieth session). -/
theorem km_composedXN_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (hD : routeXN s ≠ .xr (.xa (.x .decline)))
    (hT : ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : routeXN s = .atl → AtlHyp s tn) :
    FConsistentX nom s ↔ kmConsistentXN s ρ t P tq ta tr tn := by
  unfold kmConsistentXN
  by_cases hr : AtlRoute s
  · have H := hXN (routeXN_atl hr)
    rw [routeXN_atl hr, fconsistentX_atl nom hr]
    exact km_atl_abox_run_consistent rfl rfl hr.2.2.2.1 H.cov H.neg H.cg H.ng H.ab H.irr H.trans
  · rw [routeXN_xr hr]
    exact km_composedXR_consistent s ρ hq t P tq ta tr (fun h => hD (by rw [routeXN_xr hr, h])) (hT hr) (hG hr)
      (hP hr) (hPs hr) (hPc hr) (hX hr) (hXA hr) (hXR hr)

end EndToEnd

end ContextCalculus.CBAlg.ComposedXN
