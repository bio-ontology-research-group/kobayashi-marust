import ContextCalculus.CBAlg.FrontSRIQG
import ContextCalculus.CBAlg.NomSRIDiff

/-!
# One statement over the union of the proved fragments

The engine's router (docs/NOMINALS-CB.md, frontend/profile.rs) sends an
ontology without an ABox, nominal individuals, negative role assertions and
identity assertions to the CB TBox run, and every other ontology to the
`nominals` route with its ground context.  This module states the answers
of both routes against **one** source semantics (`FModel`: TBox, number
restrictions, RBox, ABox, nominals, negative role assertions,
`DifferentIndividuals`) and proves them exact on the union of the fragments
of `FrontSRIQG.km_sriqg_enc_*` (the TBox route: ALCHI, number restrictions
with inverses and complex fillers over simple roles, chains and
transitivity) and `NomSRIDiff.km_nsriD_run_*` (the `nominals` route: the same
RBox, an ABox of class-name and role assertions, nominals of negative
polarity, negative role assertions, `DifferentIndividuals`; no number
restrictions).

* `route`: the router's choice, decided by the source alone.
* `km_composed_consistent`, `km_composed_entails`: consistency and every
  subsumption between non-nominal class names are the readout of the run
  the router picks, the CB run with the engine's literal order and the
  central strategy, or the run with the ground context.

Not in the union: positive nominals, number restrictions together with an
ABox, `SameIndividual` (proved separately through the eager quotient,
`SameInd.km_same_run_*`, for an ABox without the other assertions), Self,
data properties.
-/

namespace ContextCalculus.CBAlg.Composed

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- A source ontology: TBox, number restrictions, RBox, ABox, the
individuals used as nominals, negative role assertions,
`DifferentIndividuals` pairs. -/
structure Src (CN RN Ind : Type) where
  O : List (Axiom CN RN)
  X : List (CAxG CN RN)
  Rb : RBox (RSym RN)
  Ab : ABox CN RN Ind
  S : List Ind
  negs : List (RN × Ind × Ind)
  diffs : List (Ind × Ind)

variable (nom : Ind → CN)

/-- The source semantics of the union. -/
def FModel {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (s : Src CN RN Ind) : Prop :=
  SModelGA I ind s.O s.X s.Rb s.Ab [] ∧ NomOK nom s.S I ind ∧
    (∀ p ∈ s.negs, ¬ I.role p.1 (ind p.2.1) (ind p.2.2)) ∧ ∀ p ∈ s.diffs, ind p.1 ≠ ind p.2

def FConsistent (s : Src CN RN Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Nonempty D ∧ FModel nom I ind s

def FEntails (s : Src CN RN Ind) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), FModel nom I ind s →
    ∀ d, I.conc A d → I.conc B d

/-- The router: no individual anywhere means the CB TBox run. -/
def TBoxOnly (s : Src CN RN Ind) : Prop :=
  s.Ab.cas = [] ∧ s.Ab.ras = [] ∧ s.S = [] ∧ s.negs = [] ∧ s.diffs = []

instance (s : Src CN RN Ind) : Decidable (TBoxOnly s) := by
  unfold TBoxOnly; infer_instance

inductive Route | tbox | ground

def route (s : Src CN RN Ind) : Route := if TBoxOnly s then .tbox else .ground

/-! ## The TBox route has the source answers of the union -/

theorem fentails_tbox {s : Src CN RN Ind} (h : TBoxOnly s) (A B : CN) :
    FEntails nom s A B ↔ SGEntails s.O s.X s.Rb A B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor
  · intro hE D I hm d hA
    refine hE D I (fun _ => d) ⟨⟨hm, ?_, ?_, fun _ h => by cases h⟩, ?_, ?_, ?_⟩ d hA
    · rw [h1]; intro _ h; cases h
    · rw [h2]; intro _ h; cases h
    · rw [h3]; intro _ h; cases h
    · rw [h4]; intro _ h; cases h
    · rw [h5]; intro _ h; cases h
  · intro hE D I ind hm d hA; exact hE D I hm.1.1 d hA

theorem fconsistent_tbox {s : Src CN RN Ind} (h : TBoxOnly s) :
    FConsistent nom s ↔ SGConsistent s.O s.X s.Rb := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor
  · rintro ⟨D, I, ind, hne, hm⟩; exact ⟨D, I, hne, hm.1.1⟩
  · rintro ⟨D, I, ⟨d⟩, hm⟩
    refine ⟨D, I, fun _ => d, ⟨d⟩, ⟨hm, ?_, ?_, fun _ h => by cases h⟩, ?_, ?_, ?_⟩
    · rw [h1]; intro _ h; cases h
    · rw [h2]; intro _ h; cases h
    · rw [h3]; intro _ h; cases h
    · rw [h4]; intro _ h; cases h
    · rw [h5]; intro _ h; cases h

/-! ## The ground route has the source answers of the union -/

/-- Outside the TBox route some individual is named, so every model is
nonempty. -/
theorem nonempty_of {s : Src CN RN Ind} (h : ¬ TBoxOnly s) {D : Type} (ind : Ind → D) :
    Nonempty D := by
  by_contra hD
  apply h
  have hD' : ∀ o : Ind, False := fun o => hD ⟨ind o⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hc : s.Ab.cas with
    | nil => rfl
    | cons p _ => exact (hD' p.2).elim
  · cases hc : s.Ab.ras with
    | nil => rfl
    | cons p _ => exact (hD' p.2.1).elim
  · cases hc : s.S with
    | nil => rfl
    | cons p _ => exact (hD' p).elim
  · cases hc : s.negs with
    | nil => rfl
    | cons p _ => exact (hD' p.2.1).elim
  · cases hc : s.diffs with
    | nil => rfl
    | cons p _ => exact (hD' p.1).elim

theorem fmodel_ground {s : Src CN RN Ind} (hX : s.X = []) {D : Type} {I : DInterp CN RN D}
    {ind : Ind → D} :
    FModel nom I ind s ↔ SModelN nom s.S I ind s.O s.Rb s.Ab s.negs ∧ ∀ p ∈ s.diffs, ind p.1 ≠ ind p.2 := by
  unfold FModel SModelN
  rw [hX]
  exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩

theorem fentails_ground {s : Src CN RN Ind} (hX : s.X = []) (A B : CN) :
    FEntails nom s A B ↔ SEntailsND nom s.S s.O s.Rb s.Ab s.negs s.diffs A B := by
  constructor
  · intro hE D I ind hm hd; exact hE D I ind ((fmodel_ground nom hX).2 ⟨hm, hd⟩)
  · intro hE D I ind hm
    obtain ⟨h1, h2⟩ := (fmodel_ground nom hX).1 hm
    exact hE D I ind h1 h2

theorem fconsistent_ground {s : Src CN RN Ind} (hX : s.X = []) (h : ¬ TBoxOnly s) :
    FConsistent nom s ↔ SConsistentND nom s.S s.O s.Rb s.Ab s.negs s.diffs := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩
    obtain ⟨h1, h2⟩ := (fmodel_ground nom hX).1 hm
    exact ⟨D, I, ind, h1, h2⟩
  · rintro ⟨D, I, ind, h1, h2⟩
    exact ⟨D, I, ind, nonempty_of h ind, (fmodel_ground nom hX).2 ⟨h1, h2⟩⟩

/-! ## The composed theorems -/

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] (intro : Concept CN RN → Bool) (rs : List RN)
  (encs : List (Enc CN RN))

/-- The clauses of the ground route. -/
abbrev LG (s : Src CN RN Ind) : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN)) :=
  frB (tcN nom intro s.O rs s.negs) (mkS encs)

/-- The facts of the ground route. -/
abbrev AG (s : Src CN RN Ind) : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind) :=
  trASN nom s.S s.Ab

/-- The tuning data of the two runs: the engine's Skolem and role ranks of
the TBox run, and the ranks, offer flags and ground order of the ground run.
Any values give the theorems below. -/
structure Tune (s : Src CN RN Ind) where
  fr : GF (kmSG intro s.O rs s.X (mkS encs)) → ℕ
  rid : GR (kmSG intro s.O rs s.X (mkS encs)) → ℕ
  gfr : FinOf (symsF (LG nom intro rs encs s)) → ℕ
  grr : FinOf (symsRG (LG nom intro rs encs s) (AG nom s)) → ℕ
  bwd : FinOf (symsRG (LG nom intro rs encs s) (AG nom s)) → Bool
  fwd : FinOf (symsRG (LG nom intro rs encs s) (AG nom s)) → Bool
  ordG : GA (FinOf (symsF (LG nom intro rs encs s)))
      (FinOf (symsCG (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)))
      (FinOf (symsRG (LG nom intro rs encs s) (AG nom s))) Ind →
    GA (FinOf (symsF (LG nom intro rs encs s)))
      (FinOf (symsCG (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)))
      (FinOf (symsRG (LG nom intro rs encs s) (AG nom s))) Ind → Prop

variable {nom intro rs encs}

/-- What KM publishes for consistency: the `⊤` context of the TBox run is
free of the empty clause, or the ground context of the ground run is. -/
def kmConsistent (s : Src CN RN Ind) (t : Tune nom intro rs encs s) : Prop :=
  match route s with
  | .tbox => PClause.bot ∉ saturateE (rustSetupE (finLE (kmSG intro s.O rs s.X (mkS encs))
      (symsSG intro s.O rs s.X encs)) t.fr t.rid) (.inl none)
  | .ground => PClause.bot ∉ (kmGRun (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)
      t.gfr t.grr t.bwd t.fwd t.ordG).1

/-- What KM publishes for `A ⊑ B`. -/
def kmEntails (s : Src CN RN Ind) (t : Tune nom intro rs encs s) (A B : CN) : Prop :=
  match route s with
  | .tbox =>
    PClause.bot ∈ saturateE (rustSetupE (finLE (kmSG intro s.O rs s.X (mkS encs))
      (symsSG intro s.O rs s.X encs)) t.fr t.rid) (.inl (some (sgname intro s.O rs s.X encs A))) ∨
    EqGlobal.unitG (.p (.c (sgname intro s.O rs s.X encs B)) none) ∈
      saturateE (rustSetupE (finLE (kmSG intro s.O rs s.X (mkS encs))
        (symsSG intro s.O rs s.X encs)) t.fr t.rid) (.inl (some (sgname intro s.O rs s.X encs A)))
  | .ground =>
    PClause.bot ∈ (kmGRun (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)
        t.gfr t.grr t.bwd t.fwd t.ordG).1 ∨
      PClause.bot ∈ (kmGRun (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)
        t.gfr t.grr t.bwd t.fwd t.ordG).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈
        (kmGRun (LG nom intro rs encs s) (AG nom s) (namesEX CN RN)
          t.gfr t.grr t.bwd t.fwd t.ordG).2 (.inl (some (pull _ (.inl (.inl A)))))

/-- The hypotheses of the TBox route (`km_sriqg_enc_*`). -/
structure TBoxHyp (s : Src CN RN Ind) (t : Tune nom intro rs encs s) : Prop where
  fr : Function.Injective t.fr
  rid : Function.Injective t.rid
  cov : Covers s.O rs
  neg : NegCover intro s.O
  cg : ∀ ax ∈ s.X, CovG rs ax
  ng : ∀ ax ∈ s.X, NegG intro ax
  tr : ∀ oc ∈ trG intro s.O rs s.X, TrAdm encs s.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trG intro s.O rs s.X) s.Rb e ∧ EncAdm s.Rb e
  mir : Mirror ivS s.Rb
  subT : ∀ p ∈ s.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.O rs
  card : CardSimpleG s.Rb s.X
  inv : InvBridged s.Rb rs

/-- The hypotheses of the ground route (`km_nsriD_run_*`). -/
structure GroundHyp (s : Src CN RN Ind) (t : Tune nom intro rs encs s) : Prop where
  noX : s.X = []
  inj : Function.Injective nom
  cov : Covers s.O rs
  neg : NegCover intro s.O
  tr : ∀ oc ∈ tcN nom intro s.O rs s.negs, TrAdm encs s.Rb rs oc
  enc : ∀ e ∈ encs, EncOK (tcN nom intro s.O rs s.negs) s.Rb e ∧ EncAdm s.Rb e
  mir : Mirror ivS s.Rb
  subT : ∀ p ∈ s.Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro s.O rs
  inv : InvBridged s.Rb rs
  ab : AtomicAB rs s.Ab
  src : SrcNegS nom s.S s.O s.Ab s.negs
  diff : ∀ p ∈ s.diffs, p.1 ≠ p.2
  irr : ∀ a, ¬ t.ordG a a
  trans : ∀ a b c, t.ordG a b → t.ordG b c → t.ordG a c

/-- **The union, consistency.**  For every source in the union of the two
fragments (the hypotheses of the route the router picks), the ontology is
consistent iff KM's published readout of that route says so. -/
theorem km_composed_consistent (s : Src CN RN Ind) (t : Tune nom intro rs encs s)
    (hT : TBoxOnly s → TBoxHyp s t) (hG : ¬ TBoxOnly s → GroundHyp s t) :
    FConsistent nom s ↔ kmConsistent s t := by
  unfold kmConsistent route
  by_cases h : TBoxOnly s
  · rw [if_pos h, fconsistent_tbox nom h]
    have H := hT h
    exact (km_sriqg_enc_consistent_iff H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
      H.card H.inv).symm
  · rw [if_neg h]
    have H := hG h
    rw [fconsistent_ground nom H.noX h]
    exact km_nsriD_run_consistent rfl rfl H.inj H.cov H.neg H.tr H.enc H.mir H.subT H.inv H.ab
      H.src H.diff H.irr H.trans

/-- **The union, subsumption** between class names that are not nominals. -/
theorem km_composed_entails (s : Src CN RN Ind) (t : Tune nom intro rs encs s)
    (hT : TBoxOnly s → TBoxHyp s t) (hG : ¬ TBoxOnly s → GroundHyp s t) {A B : CN}
    (hA : ¬ NomName nom s.S A) (hB : ¬ NomName nom s.S B) :
    FEntails nom s A B ↔ kmEntails s t A B := by
  unfold kmEntails route
  by_cases h : TBoxOnly s
  · rw [if_pos h, fentails_tbox nom h]
    have H := hT h
    exact (km_sriqg_enc_entails_iff H.fr H.rid H.cov H.neg H.cg H.ng H.tr H.enc H.mir H.subT
      H.card H.inv A B).symm
  · rw [if_neg h]
    have H := hG h
    rw [fentails_ground nom H.noX]
    exact km_nsriD_run_entails rfl rfl H.inj H.cov H.neg H.tr H.enc H.mir H.subT H.inv H.ab
      H.src H.diff H.irr H.trans hA hB

end EndToEnd

end ContextCalculus.CBAlg.Composed
