import ContextCalculus.CBAlg.ComposedXD

/-!
# Positive nominals with an ABox on the positive route

A source with a TBox nominal of positive polarity and an ABox (class or role
assertions), without number restrictions, Self, identity or negative
assertions, went from `routeP` to `.ground` (`PosRoute` asks for an empty
ABox), whose hypothesis `GroundHyp.src` (`SrcNegS`: every nominal of negative
polarity) such a source cannot meet: the composed theorems said nothing
about it (52 of the 1,708 admitted corpus inputs, section 0 of
`docs/CB-ALGORITHM-PROOF.md`).

An assertion is a nominal axiom: `C(a)` is `{a} ⊑ C`, `r(a, b)` is
`{a} ⊑ ∃r.{b}`. `toPos` writes the ABox that way and makes every individual
a nominal; the nominal names of individuals that were not nominals are
fresh (`OutS`), so the two sources have the same class answers:

* **`smodelPS_of_fmodelX`**, **`fmodelX_of_smodelPS`**: the two directions
  of the model correspondence (the fresh names are reinterpreted as the
  singletons of their individuals; this needs `nom` injective).
* **`fentailsX_posA`**, **`fconsistentX_posA`**: entailment between class
  names that are not fresh nominal names, and consistency, agree with the
  positive route's semantics `SEntailsPS`, `SConsistentPS` of `toPos`.
* `routeXP`: the new route `.posA` first, then `routeXD`;
  **`km_composedXP_entails`**, **`km_composedXP_consistent`**: KM's answer on
  `.posA` is the positive route's readout for `toPos s`, under that route's
  hypotheses for `toPos s` (`PosHyp`, `PosQHyp`: the run conditions of the
  positive route, as for `.pos`); `GroundHyp` is asked for only off `.posA`.
-/

namespace ContextCalculus.CBAlg.ComposedXP

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg NomSRI NomSRIDiff FrontTrans EqRust EqProc
  Composed ComposedI ComposedP FrontPos FrontPosS Redirect EngineLoop SoundB GroundSk PredK
  FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL GroundSelf ComposedXA
  FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN AtLeastSRI ComposedXS
  AtLeastSRIC ComposedXSC GroundEqRoute ComposedXD

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-! ## Names that do not occur -/

/-- No name satisfying `P` occurs in the concept. -/
def GFree (P : CN → Prop) : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => ¬ P A
  | .not C => GFree P C
  | .and C E => GFree P C ∧ GFree P E
  | .or C E => GFree P C ∧ GFree P E
  | .ex _ C => GFree P C
  | .all _ C => GFree P C

/-- No name satisfying `P` occurs in the axiom. -/
def AxFree (P : CN → Prop) : Axiom CN RN → Prop
  | .sub C E => GFree P C ∧ GFree P E
  | .rsub _ _ => True

theorem evalR_congr {D : Type} {I J : DInterp CN RN D} (hr : J.role = I.role) (R : Role RN) (d e : D) :
    Front.evalR J R d e ↔ Front.evalR I R d e := by
  cases R <;> simp [Front.evalR, hr]

theorem gext_congr {D : Type} {I J : DInterp CN RN D} {P : CN → Prop} (hr : J.role = I.role)
    (hc : ∀ A, ¬ P A → ∀ d, J.conc A d ↔ I.conc A d) :
    ∀ (C : GConcept CN RN), GFree P C → ∀ d, gext J C d ↔ gext I C d := by
  intro C
  induction C with
  | top => intro _ d; simp [gext]
  | bot => intro _ d; simp [gext]
  | atom A => intro h d; exact hc A h d
  | not C ih => intro h d; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h d; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h d; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h d; simp only [gext]
    constructor
    · rintro ⟨e, he, hC⟩; exact ⟨e, (evalR_congr hr R d e).1 he, (ih h e).1 hC⟩
    · rintro ⟨e, he, hC⟩; exact ⟨e, (evalR_congr hr R d e).2 he, (ih h e).2 hC⟩
  | all R C ih =>
    intro h d; simp only [gext]
    constructor
    · intro hA e he; exact (ih h e).1 (hA e ((evalR_congr hr R d e).2 he))
    · intro hA e he; exact (ih h e).2 (hA e ((evalR_congr hr R d e).1 he))

theorem dmodel_congr {D : Type} {I J : DInterp CN RN D} {P : CN → Prop} (hr : J.role = I.role)
    (hc : ∀ A, ¬ P A → ∀ d, J.conc A d ↔ I.conc A d) {O : List (Axiom CN RN)}
    (hO : ∀ ax ∈ O, AxFree P ax) (hm : DModel I O) : DModel J O := by
  intro ax hax
  have h := hm ax hax
  have hf := hO ax hax
  cases ax with
  | sub C E =>
    intro d hC
    exact (gext_congr hr hc E hf.2 d).2 (h d ((gext_congr hr hc C hf.1 d).1 hC))
  | rsub R S =>
    intro d e hR
    exact (evalR_congr hr S d e).2 (h d e ((evalR_congr hr R d e).1 hR))

/-! ## The ABox as nominal axioms -/

/-- `C(a)` as `{a} ⊑ C`, `r(a, b)` as `{a} ⊑ ∃r.{b}`. -/
def abAx (nom : Ind → CN) (Ab : ABox CN RN Ind) : List (Axiom CN RN) :=
  Ab.cas.map (fun p => .sub (.atom (nom p.2)) p.1) ++
    Ab.ras.map (fun p => .sub (.atom (nom p.2.1)) (.ex p.1 (.atom (nom p.2.2))))

/-- The nominal names of individuals that are not nominals of the source. -/
def OutS (nom : Ind → CN) (S : List Ind) (A : CN) : Prop := ∃ o, o ∉ S ∧ nom o = A

variable [Fintype Ind]

/-- The source with its ABox written as nominal axioms and every individual
a nominal. -/
noncomputable def toPos (nom : Ind → CN) (s : SrcX CN RN Ind) : SrcI CN RN Ind :=
  ⟨⟨s.src.base.O ++ abAx nom s.src.base.Ab, [], s.src.base.Rb, ⟨[], []⟩,
    (Finset.univ : Finset Ind).toList, [], []⟩, []⟩

/-- The sources of the new route: a positive nominal (the ground route's
`SrcNegS` fails), an ABox, no number restriction, Self, identity or negative
assertion, and the nominal names of the other individuals fresh. -/
def PosAOK (nom : Ind → CN) (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.sames = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧
    s.src.base.X = [] ∧ s.src.base.S ≠ [] ∧ (s.src.base.Ab.cas ≠ [] ∨ s.src.base.Ab.ras ≠ []) ∧
    ¬ SrcNegS nom s.src.base.S s.src.base.O s.src.base.Ab s.src.base.negs ∧
    (∀ ax ∈ s.src.base.O, AxFree (OutS nom s.src.base.S) ax) ∧
    ∀ p ∈ s.src.base.Ab.cas, GFree (OutS nom s.src.base.S) p.1

/-- `toPos` is a positive-route source. -/
theorem posRoute_toPos {nom : Ind → CN} {s : SrcX CN RN Ind} (h : PosAOK nom s) :
    PosRoute (toPos nom s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun o => by simp [toPos], ?_⟩
  obtain ⟨o, -⟩ := List.exists_mem_of_ne_nil _ h.2.2.2.2.2.1
  intro he
  have : o ∈ (toPos nom s).base.S := by simp [toPos]
  rw [he] at this; simp at this

/-! ## The model correspondence -/

/-- The fresh nominal names reinterpreted as the singletons of their
individuals. -/
def extI (nom : Ind → CN) (S : List Ind) {D : Type} (I : DInterp CN RN D) (ind : Ind → D) :
    DInterp CN RN D :=
  ⟨fun A d => (∃ o, o ∉ S ∧ nom o = A ∧ d = ind o) ∨ (¬ OutS nom S A ∧ I.conc A d), I.role⟩

theorem extI_free {nom : Ind → CN} {S : List Ind} {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (A : CN) (hA : ¬ OutS nom S A) (d : D) : (extI nom S I ind).conc A d ↔ I.conc A d := by
  simp only [extI]
  constructor
  · rintro (⟨o, ho, he, -⟩ | ⟨-, h⟩)
    · exact absurd ⟨o, ho, he⟩ hA
    · exact h
  · intro h; exact Or.inr ⟨hA, h⟩

theorem extI_nom {nom : Ind → CN} (hinj : Function.Injective nom) {S : List Ind} {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (hN : NomNeg.NomOK nom S I ind) (o : Ind) (d : D) :
    (extI nom S I ind).conc (nom o) d ↔ d = ind o := by
  by_cases ho : o ∈ S
  · have hA : ¬ OutS nom S (nom o) := by
      rintro ⟨o', ho', he⟩; rw [hinj he] at ho'; exact ho' ho
    rw [extI_free _ hA]; exact hN o ho d
  · simp only [extI]
    constructor
    · rintro (⟨o', -, he, hd⟩ | ⟨hA, -⟩)
      · rw [hinj he] at hd; exact hd
      · exact absurd ⟨o, ho, rfl⟩ hA
    · intro hd; exact Or.inl ⟨o, ho, rfl, hd⟩

theorem rI_role {D : Type} {I J : DInterp CN RN D} (hr : J.role = I.role) : rI J = rI I := by
  cases I
  cases J
  simp only at hr
  subst hr
  rfl

variable (nom : Ind → CN)

/-- **From a model of the source to a model of `toPos`.** -/
theorem smodelPS_of_fmodelX (hinj : Function.Injective nom) {s : SrcX CN RN Ind} (h : PosAOK nom s)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom I ind s) :
    SModelPS nom (extI nom s.src.base.S I ind) ind (s.src.base.O ++ abAx nom s.src.base.Ab)
      s.src.base.Rb := by
  obtain ⟨-, -, -, -, -, -, -, -, hO, hC⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨hD, -⟩, hR⟩, hcas, hras, -⟩, hN, -, -⟩, -⟩, -⟩ := hm
  have hr : (extI nom s.src.base.S I ind).role = I.role := rfl
  have hc : ∀ A, ¬ OutS nom s.src.base.S A → ∀ d, (extI nom s.src.base.S I ind).conc A d ↔ I.conc A d :=
    fun A hA d => extI_free A hA d
  have hnom := extI_nom hinj hN (I := I)
  refine ⟨⟨⟨?_, fun ax h => by simp at h⟩, by rw [rI_role hr]; exact hR⟩, hnom⟩
  intro ax hax
  rcases List.mem_append.1 hax with hax | hax
  · exact dmodel_congr hr hc hO hD ax hax
  · simp only [abAx, List.mem_append, List.mem_map] at hax
    rcases hax with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · intro d hd
      simp only [gext] at hd
      rw [(hnom p.2 d).1 hd]
      exact (gext_congr hr hc p.1 (hC p hp) _).2 (hcas p hp)
    · intro d hd
      simp only [gext] at hd ⊢
      rw [(hnom p.2.1 d).1 hd]
      exact ⟨ind p.2.2, (evalR_congr hr p.1 _ _).2 (hras p hp), (hnom p.2.2 _).2 rfl⟩

/-- **From a model of `toPos` to a model of the source.** -/
theorem fmodelX_of_smodelPS {s : SrcX CN RN Ind} (h : PosAOK nom s) {D : Type} {I : DInterp CN RN D}
    {ind : Ind → D}
    (hm : SModelPS nom I ind (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb) :
    FModelX nom I ind s := by
  obtain ⟨hs, hsa, hn, hd, hx, -, -, -, -, -⟩ := h
  obtain ⟨⟨⟨hD, -⟩, hR⟩, hN⟩ := hm
  have hab : ∀ ax ∈ abAx nom s.src.base.Ab, _ := fun ax hax => hD ax (List.mem_append_right _ hax)
  refine ⟨⟨⟨⟨⟨⟨fun ax hax => hD ax (List.mem_append_left _ hax), by rw [hx]; simp⟩, hR⟩, ?_, ?_,
    by simp [IdHolds]⟩, fun o _ d => hN o d, by rw [hn]; simp, by rw [hd]; simp⟩, by rw [hsa]; simp⟩,
    by rw [hs]; simp⟩
  · intro p hp
    have hm : (Axiom.sub (.atom (nom p.2)) p.1 : Axiom CN RN) ∈ abAx nom s.src.base.Ab :=
      List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    have := hab _ hm
    exact this (ind p.2) ((hN p.2 _).2 rfl)
  · intro p hp
    have hm : (Axiom.sub (.atom (nom p.2.1)) (.ex p.1 (.atom (nom p.2.2))) : Axiom CN RN) ∈
        abAx nom s.src.base.Ab :=
      List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    have := hab _ hm
    obtain ⟨e, he, hb⟩ := this (ind p.2.1) ((hN p.2.1 _).2 rfl)
    simp only [gext] at hb
    rw [(hN p.2.2 e).1 hb] at he
    exact he

/-- **Entailment on the new route.** -/
theorem fentailsX_posA (hinj : Function.Injective nom) {s : SrcX CN RN Ind} (h : PosAOK nom s) {A B : CN}
    (hA : ¬ OutS nom s.src.base.S A) (hB : ¬ OutS nom s.src.base.S B) :
    FEntailsX nom s A B ↔
      SEntailsPS nom (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb A B := by
  constructor
  · intro hE D I ind hm d hd
    exact hE D I ind (fmodelX_of_smodelPS nom h hm) d hd
  · intro hE D I ind hm d hd
    have := hE D _ ind (smodelPS_of_fmodelX nom hinj h hm) d ((extI_free A hA d).2 hd)
    exact (extI_free B hB d).1 this

/-- **Consistency on the new route.** -/
theorem fconsistentX_posA (hinj : Function.Injective nom) {s : SrcX CN RN Ind} (h : PosAOK nom s) :
    FConsistentX nom s ↔
      SConsistentPS nom (s.src.base.O ++ abAx nom s.src.base.Ab) s.src.base.Rb := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩
    exact ⟨D, _, ind, smodelPS_of_fmodelX nom hinj h hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o, -⟩ := List.exists_mem_of_ne_nil _ h.2.2.2.2.2.1
    exact ⟨D, I, ind, ⟨ind o⟩, fmodelX_of_smodelPS nom h hm⟩

/-! ## The router -/

inductive RouteXP | xd : RouteXD → RouteXP | posA

open Classical in
/-- **The router with positive nominals and an ABox**: the new route first,
then `routeXD`. -/
noncomputable def routeXP (s : SrcX CN RN Ind) : RouteXP :=
  if PosAOK nom s then .posA else .xd (routeXD s)

theorem routeXP_posA {s : SrcX CN RN Ind} (h : PosAOK nom s) : routeXP nom s = .posA := by
  unfold routeXP; rw [if_pos h]

theorem routeXP_xd {s : SrcX CN RN Ind} (h : ¬ PosAOK nom s) : routeXP nom s = .xd (routeXD s) := by
  unfold routeXP; rw [if_neg h]

/-- **Before this route, its sources reached the ground run**, whose
hypothesis `GroundHyp.src` they fail. -/
theorem routeXD_of_posA {s : SrcX CN RN Ind} (h : PosAOK nom s) :
    routeXD s = .xe (.xsc (.xs (.xn (.xr (.xa (.x .ground)))))) ∧
      ¬ SrcNegS nom s.src.base.S s.src.base.O s.src.base.Ab s.src.base.negs := by
  obtain ⟨hs, hsa, hn, hd, hx, hS, hab, hneg, -, -⟩ := h
  refine ⟨?_, hneg⟩
  have hgap : ¬ GapRoute s := fun g => g.2.2.1 hx
  have he : ¬ EqRoute s := fun e => e.2.2.1 hx
  have hc : ¬ AtlSCRoute s := fun e => e.2.1.2.1 hx
  have hS' : ¬ AtlSRoute s := fun e => e.2.2.1 hx
  have ha : ¬ AtlRoute s := fun e => e.2.2.1 hx
  have hA : ¬ SelfARoute s := fun e => e.1 hs
  have hR : ¬ SelfRRoute s := fun e => e.1 hs
  have hI : routeI s.src = .ground := by
    unfold routeI
    have h1 : ¬ (TBoxOnly s.src.base ∧ s.src.sames = []) := by
      rintro ⟨⟨hc1, hr1, -⟩, -⟩; rcases hab with h | h <;> contradiction
    have h2 : ¬ PosOK s.src := fun p => hS p.1
    rw [if_neg h1, if_neg h2]
  have hP : routeP s.src = .ground := by
    unfold routeP; rw [hI]
    have : ¬ PosRoute s.src := fun p => by rcases hab with h | h; exact h p.2.2.2.2.1; exact h p.2.2.2.2.2.1
    simp [this]
  rw [routeXD_xe hgap]
  unfold routeXE; rw [if_neg he]
  unfold routeXSC; rw [if_neg hc]
  unfold routeXS; rw [if_neg hS']
  unfold routeXN; rw [if_neg ha]
  unfold routeXR; rw [if_neg hA, if_neg hR]
  unfold routeX; rw [if_pos hs, hP]

section EndToEnd

variable [Fintype CN] [Fintype RN] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

variable {nom}

/-- What is published for `A ⊑ B`: on the new route, the positive route's
readout for `toPos s`. -/
def kmEntailsXP (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (A B : CN) : Prop :=
  match routeXP nom s with
  | .posA => ∃ c ∈ P.R.SE (P.q A), c.neg ⊆ {qa A} ∧ c.pos ⊆ {qa B}
  | .xd _ => kmEntailsXD s ρ t P tq ta tr tn ts tc te A B

/-- What is published for consistency. -/
def kmConsistentXP (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) : Prop :=
  match routeXP nom s with
  | .posA => PClause.bot ∉ P.SG
  | .xd _ => kmConsistentXD s ρ t P tq ta tr tn ts tc te

/-- **All CB routes with positive nominals and an ABox, subsumption.** As
`km_composedXD_entails` off the new route (its `hG` asked for only there);
on the new route the positive route's hypotheses for `toPos s`. -/
theorem km_composedXP_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) {A B : CN}
    (hD0 : routeXD s ≠ .decline)
    (hD : routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hS : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ PosAOK nom s → ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] →
      routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) → GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te)
    (hA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A)
    (hB : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B)
    (hinj : PosAOK nom s → Function.Injective nom)
    (hPA : PosAOK nom s → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P)
    (hPAQ : PosAOK nom s → PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P A B)
    (hAo : PosAOK nom s → ¬ OutS nom s.src.base.S A) (hBo : PosAOK nom s → ¬ OutS nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXP s ρ t P tq ta tr tn ts tc te A B := by
  unfold kmEntailsXP
  by_cases hp : PosAOK nom s
  · rw [routeXP_posA nom hp, fentailsX_posA nom (hinj hp) hp (hAo hp) (hBo hp)]
    have H := hPA hp
    have HQ := hPAQ hp
    exact (km_posnom_sroiq_entails intro H.cov H.neg H.tr H.enc H.mir H.subT H.inv H.ok HQ.root
      HQ.hQ HQ.sound HQ.hB).symm
  · rw [routeXP_xd nom hp]
    exact km_composedXD_entails s ρ hq t P tq ta tr tn ts tc te hD0 hD hS hT (hG hp) hP hPQ hX hXA hXR
      hXN hXS hXC hXE hA hB

/-- **All CB routes with positive nominals and an ABox, consistency.** -/
theorem km_composedXP_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (hD0 : routeXD s ≠ .decline)
    (hD : routeXD s ≠ .xe (.xsc (.xs (.xn (.xr (.xa (.x .decline)))))))
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ PosAOK nom s → ¬ GapRoute s → ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] →
      routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) → GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te)
    (hinj : PosAOK nom s → Function.Injective nom)
    (hPA : PosAOK nom s → PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) (toPos nom s) P)
    (hPAs : PosAOK nom s → ∀ c ∈ P.SG,
      ValidB (frS intro (toPos nom s).base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPAc : PosAOK nom s → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro (toPos nom s).base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    FConsistentX nom s ↔ kmConsistentXP s ρ t P tq ta tr tn ts tc te := by
  unfold kmConsistentXP
  by_cases hp : PosAOK nom s
  · rw [routeXP_posA nom hp, fconsistentX_posA nom (hinj hp) hp]
    have H := hPA hp
    obtain ⟨o, -⟩ := List.exists_mem_of_ne_nil _ hp.2.2.2.2.2.1
    exact (km_posnom_sroiq_consistent intro H.cov H.neg H.tr H.enc H.mir H.subT H.inv o
      (hPAs hp) (hPAc hp)).symm
  · rw [routeXP_xd nom hp]
    exact km_composedXD_consistent s ρ hq t P tq ta tr tn ts tc te hD0 hD hT (hG hp) hP hPs hPc hX hXA
      hXR hXN hXS hXC hXE

end EndToEnd

end ContextCalculus.CBAlg.ComposedXP
