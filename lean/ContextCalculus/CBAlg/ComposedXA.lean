import ContextCalculus.CBAlg.ComposedXL
import ContextCalculus.CBAlg.GroundSelf

/-!
# The router with Self and individuals

`ComposedX.routeX` declines every source with Self axioms and individuals.
`GroundSelf` covers one such class: ALCHI axioms with Self axioms and an
ABox of class and role assertions, without number restrictions, RBox,
nominals, negative role assertions, `DifferentIndividuals` or
`SameIndividual` (`SelfAOK`).  `routeXA` sends those sources to KM's ground
route on the loop-free instances (`.selfA`) and every other source where
`routeX` sends it.

* `fmodelX_selfA`: on such a source the union's models are the models of
  `GroundSelf`'s source semantics.
* **`km_composedXA_entails`**, **`km_composedXA_consistent`**: for every
  source the new router does not decline, the source answer iff KM's
  published answer of the picked route, under that route's hypotheses
  (`SelfAHyp` for the new route; `km_composedXL_*` for the others).
* Non-vacuity: `nv_routeXA` (`B ⊑ ⊥`, `∃r.Self ⊑ B`, `r(a, a)`: declined by
  `routeX`, taken by `routeXA`), `nv_selfAHyp` (its hypotheses hold and the
  source is inconsistent).
-/

namespace ContextCalculus.CBAlg.ComposedXA

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- The class of sources with Self and individuals that the ground route
takes: no number restrictions, no RBox, no nominals, no negative role
assertions, no identity assertions. -/
def SelfAOK (s : SrcX CN RN Ind) : Prop :=
  s.src.base.X = [] ∧ s.src.base.Rb.sub = [] ∧ s.src.base.Rb.chain = [] ∧ s.src.base.S = [] ∧
    s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = []

/-- The new route: Self axioms, individuals, `SelfAOK`. -/
def SelfARoute (s : SrcX CN RN Ind) : Prop := s.selfs ≠ [] ∧ ¬ TBoxOnly s.src.base ∧ SelfAOK s

instance (s : SrcX CN RN Ind) : Decidable (SelfARoute s) := by
  unfold SelfARoute SelfAOK; infer_instance

inductive RouteXA | x : Route6 → RouteXA | selfA

/-- **The router with Self and individuals.** -/
noncomputable def routeXA (s : SrcX CN RN Ind) : RouteXA :=
  if SelfARoute s then .selfA else .x (routeX s)

/-- The new route takes only sources that `routeX` declined. -/
theorem routeX_of_selfA {s : SrcX CN RN Ind} (h : SelfARoute s) : routeX s = .decline := by
  unfold routeX
  rw [if_neg h.1, if_neg (fun h' => h.2.1 h'.1)]

variable (nom : Ind → CN)

theorem fmodelX_selfA {s : SrcX CN RN Ind} (h : SelfAOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ DModelAX I ind s.src.base.O s.selfs s.src.base.Ab := by
  obtain ⟨hX, hsub, hch, hS, hn, hd, hsa⟩ := h
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hm, -⟩, -⟩, hca, hra, -⟩, -, -, -⟩, -⟩, hx⟩
    exact ⟨⟨hm, hca, hra⟩, hx⟩
  · rintro ⟨⟨hm, hca, hra⟩, hx⟩
    refine ⟨⟨⟨⟨⟨⟨hm, ?_⟩, ?_, ?_⟩, hca, hra, fun _ h => by cases h⟩, ?_, ?_, ?_⟩, ?_⟩, hx⟩
    · rw [hX]; intro _ h; cases h
    · rw [hsub]; intro _ h; cases h
    · rw [hch]; intro _ h; cases h
    · rw [hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h

theorem fentailsX_selfA {s : SrcX CN RN Ind} (h : SelfAOK s) (A B : CN) :
    FEntailsX nom s A B ↔ DEntailsAX s.src.base.O s.selfs s.src.base.Ab A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_selfA nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_selfA nom h I ind).1 hm) d hA

/-- An ABox with an assertion names an individual. -/
theorem ind_of_abox {s : SrcX CN RN Ind} (h : SelfARoute s) : Nonempty Ind := by
  obtain ⟨-, hT, -, -, -, hS, hn, hd, -⟩ := h
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_selfA {s : SrcX CN RN Ind} (h : SelfARoute s) :
    FConsistentX nom s ↔ DConsistentAX s.src.base.O s.selfs s.src.base.Ab := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_selfA nom h.2.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_abox h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_selfA nom h.2.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The clauses and facts of the new route. -/
abbrev LA_ (intro : Concept CN RN → Bool) (rs : List RN) (s : SrcX CN RN Ind) :=
  elimS (trTX intro s.src.base.O rs s.selfs s.src.base.Ab)

abbrev AA_ (s : SrcX CN RN Ind) := (trA (CN := CN) (RN := RN) s.src.base.Ab).map renA

/-- The engine's interning and ground order of the new route. -/
structure TuneA (intro : Concept CN RN → Bool) (rs : List RN) (s : SrcX CN RN Ind) where
  fr : FinOf (symsF (LA_ intro rs s)) → ℕ
  rr : FinOf (symsRG (LA_ intro rs s) (AA_ s)) → ℕ
  bwd : FinOf (symsRG (LA_ intro rs s) (AA_ s)) → Bool
  fwd : FinOf (symsRG (LA_ intro rs s) (AA_ s)) → Bool
  ordG : GA (FinOf (symsF (LA_ intro rs s))) (FinOf (symsCG (LA_ intro rs s) (AA_ s) (namesX CN RN)))
      (FinOf (symsRG (LA_ intro rs s) (AA_ s))) Ind →
    GA (FinOf (symsF (LA_ intro rs s))) (FinOf (symsCG (LA_ intro rs s) (AA_ s) (namesX CN RN)))
      (FinOf (symsRG (LA_ intro rs s) (AA_ s))) Ind → Prop

/-- KM's run of the new route. -/
noncomputable abbrev runA (s : SrcX CN RN Ind) (ta : TuneA intro rs s) :=
  kmGRun (LA_ intro rs s) (AA_ s) (namesX CN RN) ta.fr ta.rr ta.bwd ta.fwd ta.ordG

/-- The hypotheses of the new route (those of `km_aboxX_run_*`). -/
structure SelfAHyp (s : SrcX CN RN Ind) (ta : TuneA intro rs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  ab : ABoxOK rs s.src.base.Ab
  self : ∀ x ∈ s.selfs, RoleOK rs x.role
  irr : ∀ a, ¬ ta.ordG a a
  trans : ∀ a b c, ta.ordG a b → ta.ordG b c → ta.ordG a c

variable {nom}

/-- What KM publishes for `A ⊑ B`. -/
def kmEntailsXA (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s) (ta : TuneA intro rs s) (A B : CN) : Prop :=
  match routeXA s with
  | .selfA =>
    PClause.bot ∈ (runA s ta).1 ∨ PClause.bot ∈ (runA s ta).2 (.inl (some (pull _ (.inl (.inl A))))) ∨
      unitC (.cx (pull _ (.inl (.inl B)))) ∈ (runA s ta).2 (.inl (some (pull _ (.inl (.inl A)))))
  | .x _ => kmEntailsX s ρ t P tx A B

/-- What KM publishes for consistency. -/
def kmConsistentXA (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s) (ta : TuneA intro rs s) : Prop :=
  match routeXA s with
  | .selfA => PClause.bot ∉ (runA s ta).1
  | .x _ => kmConsistentX s ρ t P tx

/-- **All CB routes with Self and individuals, subsumption**: for every
source the router does not decline, `A ⊑ B` between class names that are not
nominals holds iff KM's published answer of the picked route says so, under
that route's hypotheses. -/
theorem km_composedXA_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s)
    (ta : TuneA intro rs s) {A B : CN} (hD : routeXA s ≠ .x .decline)
    (hS : s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) → TBoxHyp (renS ρ s.src.base) t)
    (hG : s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : routeX s = .self → SelfHypS s tx)
    (hXA : routeXA s = .selfA → SelfAHyp s ta)
    (hA : ¬ NomName nom s.src.base.S A) (hB : ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXA s ρ t P tx ta A B := by
  unfold kmEntailsXA
  by_cases hr : SelfARoute s
  · have hr' : routeXA s = .selfA := by unfold routeXA; rw [if_pos hr]
    have H := hXA hr'
    rw [hr', fentailsX_selfA nom hr.2.2]
    exact km_aboxX_run_entails rfl rfl H.cov H.neg H.ab H.self H.irr H.trans A B
  · have hr' : routeXA s = .x (routeX s) := by unfold routeXA; rw [if_neg hr]
    rw [hr']
    exact km_composedXL_entails s ρ hq t P tx (fun h => hD (by rw [hr', h])) hS hT hG hP hPQ hX hA hB

/-- **All CB routes with Self and individuals, consistency.** -/
theorem km_composedXA_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tx : TuneX intro rs encs s)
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
    (hX : routeX s = .self → SelfHypS s tx)
    (hXA : routeXA s = .selfA → SelfAHyp s ta) :
    FConsistentX nom s ↔ kmConsistentXA s ρ t P tx ta := by
  unfold kmConsistentXA
  by_cases hr : SelfARoute s
  · have hr' : routeXA s = .selfA := by unfold routeXA; rw [if_pos hr]
    have H := hXA hr'
    rw [hr', fconsistentX_selfA nom hr]
    exact km_aboxX_run_consistent rfl rfl H.cov H.neg H.ab H.self H.irr H.trans
  · have hr' : routeXA s = .x (routeX s) := by unfold routeXA; rw [if_neg hr]
    rw [hr']
    exact km_composedXL_consistent s ρ hq t P tx (fun h => hD (by rw [hr', h])) hT hG hP hPs hPc hX

end EndToEnd

/-! ## Non-vacuity -/

section NV

/-- `B ⊑ ⊥`, `∃r.Self ⊑ B`, ABox `r(a, a)` as a source of the union. -/
def asx : SrcX Unit Unit Unit :=
  ⟨⟨⟨[.sub (.atom ()) .bot], [], ⟨[], []⟩, ⟨[], [(.name (), (), ())]⟩, [], [], []⟩, []⟩,
    [.sup (.name ()) ()]⟩

/-- **The new route is taken**: `routeX` declines the source, `routeXA`
sends it to the ground route with Self. -/
theorem nv_routeXA : routeX asx = .decline ∧ routeXA asx = .selfA := by
  have h : SelfARoute asx := ⟨by simp [asx], fun h => by simp [asx, TBoxOnly] at h,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨routeX_of_selfA h, by unfold routeXA; rw [if_pos h]⟩

/-- **Its hypotheses hold** for every interning with the empty ground order,
and the source is inconsistent, so by `km_composedXA_consistent` KM's
published answer on this route is "inconsistent". -/
theorem nv_selfAHyp (ta : TuneA (fun _ => false) [] asx) (hord : ∀ a b, ¬ ta.ordG a b) :
    SelfAHyp asx ta ∧ ¬ FConsistentX (fun _ => ()) asx := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun a => hord a a, fun a b _ h _ => (hord a b h).elim⟩, ?_⟩
  · intro ax hax
    simp only [asx, List.mem_singleton] at hax
    subst hax
    exact ⟨trivial, trivial⟩
  · intro ax hax
    simp only [asx, List.mem_singleton] at hax
    subst hax
    trivial
  · exact ⟨fun p hp => by simp [asx] at hp, fun p hp => by
      simp only [asx, List.mem_singleton] at hp; subst hp; trivial⟩
  · intro x hx
    simp only [asx, List.mem_singleton] at hx
    subst hx
    trivial
  · intro h
    have hr : SelfARoute asx := ⟨by simp [asx], fun h => by simp [asx, TBoxOnly] at h,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨D, I, ind, ⟨⟨hM, -, hra⟩, hX⟩⟩ := (fconsistentX_selfA _ hr).1 h
    have hr' : I.role () (ind ()) (ind ()) := hra _ (List.mem_singleton_self _)
    have hB := hX _ (List.mem_singleton_self _) (ind ()) hr'
    exact hM _ (List.mem_singleton_self _) (ind ()) hB

end NV

end ContextCalculus.CBAlg.ComposedXA
