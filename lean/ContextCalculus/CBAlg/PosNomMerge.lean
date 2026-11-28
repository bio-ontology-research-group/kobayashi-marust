import ContextCalculus.CBAlg.NomNeg

/-!
# Positive nominals: merging elements into an individual

For nominals of any polarity (`A ⊑ ∃r.{o}`, `A ⊑ {o}`, `hasValue` on the
right), KM's DL8 `__nom__o(x) → x ≈ o` makes an element whose context
derives `x ≈ o` the individual `o` itself.  The model construction of the
paper identifies such an element with `o`.  This module isolates that step
semantically, for ALCHI axioms (role inclusions, inverse roles; no number
restrictions, no chains) with an ABox and negative role assertions:

* `gext_quot`, `quot_model`: the quotient of a model by an equivalence that
  preserves every concept (a filtration) is a model, and every element keeps
  its concepts;
* `merge_modelN`: a model of the clauses **without** DL8 (the nominal names
  as ordinary names, DL7 `nom o ∋ o`, KM's guard for each negative
  assertion) in which all elements of each `nom o` have the same concepts
  (`Uniform`) becomes, by merging every `nom o` into one element, a model
  with the nominal semantics;
* `posnom_consistent_iff`, `posnom_entails_iff`: the ontology with nominals
  (any polarity) has exactly the answers of the DL8-free semantics
  restricted to uniform models.

So completeness of the engine for positive nominals reduces to: from a
closed state, build a model of the DL8-free clauses in which every element
whose context derives `x ≈ o` has exactly the concepts of `o` (the job of
r-Succ, r-Pred and Join); `merge_modelN` does the rest.  That model
construction itself is not done here.
-/

namespace ContextCalculus.CBAlg.PosNomMerge

open ContextCalculus.CBAlg Front FrontABox NomNeg

set_option linter.unusedSectionVars false

variable {CN RN Ind D : Type}

/-! ## Filtration -/

section Quot

variable (I : DInterp CN RN D) (s : Setoid D)

/-- The quotient interpretation: a class has a name or a role pair when some
member does. -/
def quotI : DInterp CN RN (Quotient s) :=
  ⟨fun A q => ∃ d, ⟦d⟧ = q ∧ I.conc A d, fun r q₁ q₂ => ∃ d e, ⟦d⟧ = q₁ ∧ ⟦e⟧ = q₂ ∧ I.role r d e⟩

variable {I s}

theorem evalR_quot (R : Role RN) (d e : D) :
    evalR (quotI I s) R ⟦d⟧ ⟦e⟧ ↔ ∃ d' e', s.r d' d ∧ s.r e' e ∧ evalR I R d' e' := by
  cases R with
  | name r =>
    constructor
    · rintro ⟨d', e', h1, h2, h⟩
      exact ⟨d', e', Quotient.exact h1, Quotient.exact h2, h⟩
    · rintro ⟨d', e', h1, h2, h⟩
      exact ⟨d', e', Quotient.sound h1, Quotient.sound h2, h⟩
  | inv r =>
    constructor
    · rintro ⟨e', d', h1, h2, h⟩
      exact ⟨d', e', Quotient.exact h2, Quotient.exact h1, h⟩
    · rintro ⟨d', e', h1, h2, h⟩
      exact ⟨e', d', Quotient.sound h2, Quotient.sound h1, h⟩

/-- The equivalence preserves every concept. -/
def Pres (I : DInterp CN RN D) (s : Setoid D) : Prop :=
  ∀ d e, s.r d e → ∀ C : GConcept CN RN, gext I C d ↔ gext I C e

theorem gext_quot (hp : Pres I s) (C : GConcept CN RN) :
    ∀ d, gext (quotI I s) C ⟦d⟧ ↔ gext I C d := by
  induction C with
  | top => intro d; exact Iff.rfl
  | bot => intro d; exact Iff.rfl
  | atom A =>
    intro d
    constructor
    · rintro ⟨d', h, hA⟩
      exact (hp d' d (Quotient.exact h) (.atom A)).1 hA
    · intro h; exact ⟨d, rfl, h⟩
  | not C ih => intro d; exact not_congr (ih d)
  | and C E ih1 ih2 => intro d; exact and_congr (ih1 d) (ih2 d)
  | or C E ih1 ih2 => intro d; exact or_congr (ih1 d) (ih2 d)
  | ex R C ih =>
    intro d
    constructor
    · rintro ⟨q, hq, hc⟩
      induction q using Quotient.inductionOn with
      | h e =>
        obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq
        have he' : gext I C e' := (hp e' e h2 C).2 ((ih e).1 hc)
        exact (hp d' d h1 (.ex R C)).1 ⟨e', hR, he'⟩
    · rintro ⟨e, hR, hc⟩
      exact ⟨⟦e⟧, (evalR_quot R d e).2 ⟨d, e, s.refl _, s.refl _, hR⟩, (ih e).2 hc⟩
  | all R C ih =>
    intro d
    constructor
    · intro h e hR
      exact (ih e).1 (h ⟦e⟧ ((evalR_quot R d e).2 ⟨d, e, s.refl _, s.refl _, hR⟩))
    · intro h q hq
      induction q using Quotient.inductionOn with
      | h e =>
        obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq
        have hd' : gext I (.all R C) d' := (hp d' d h1 (.all R C)).2 h
        exact (ih e).2 ((hp e' e h2 C).1 (hd' e' hR))

/-- **The quotient of a model by a concept-preserving equivalence is a
model.** -/
theorem quot_model (hp : Pres I s) {O : List (Axiom CN RN)} (hm : DModel I O) :
    DModel (quotI I s) O := by
  intro ax hax
  have h := hm ax hax
  cases ax with
  | sub C E =>
    intro q hq
    induction q using Quotient.inductionOn with
    | h d => exact (gext_quot hp E d).2 (h d ((gext_quot hp C d).1 hq))
  | rsub R T =>
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h d =>
      induction q₂ using Quotient.inductionOn with
      | h e =>
        obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq
        exact (evalR_quot T d e).2 ⟨d', e', h1, h2, h _ _ hR⟩

end Quot

/-! ## Merging the nominals -/

variable (nom : Ind → CN) (S : List Ind)

/-- All elements of each nominal name have the same concepts. -/
def Uniform (I : DInterp CN RN D) : Prop :=
  ∀ o ∈ S, ∀ d e, I.conc (nom o) d → I.conc (nom o) e → ∀ C : GConcept CN RN, gext I C d ↔ gext I C e

/-- A model of the clauses without DL8: the axioms, the ABox, DL7, and KM's
guard `nom a(x) ∧ r(x, y) ∧ nom b(y) → ⊥` for each negative assertion. -/
def Model8 (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) : Prop :=
  DModelA I ind O Ab ∧ (∀ o ∈ S, I.conc (nom o) (ind o)) ∧
    ∀ p ∈ negs, ∀ d e, I.conc (nom p.2.1) d → I.role p.1 d e → ¬ I.conc (nom p.2.2) e

/-- Two elements are linked when they share a nominal name. -/
def link (I : DInterp CN RN D) (d e : D) : Prop := ∃ o ∈ S, I.conc (nom o) d ∧ I.conc (nom o) e

/-- The merging equivalence: the equivalence closure of `link`. -/
def mergeS (I : DInterp CN RN D) : Setoid D := ⟨Relation.EqvGen (link nom S I), Relation.EqvGen.is_equivalence _⟩

variable {nom S}

theorem merge_pres {I : DInterp CN RN D} (hu : Uniform nom S I) : Pres I (mergeS nom S I) := by
  intro d e h
  induction h with
  | rel d e hl => obtain ⟨o, ho, h1, h2⟩ := hl; exact hu o ho d e h1 h2
  | refl => exact fun _ => Iff.rfl
  | symm _ _ _ ih => exact fun C => (ih C).symm
  | trans _ _ _ _ _ ih1 ih2 => exact fun C => (ih1 C).trans (ih2 C)

/-- **Merging every nominal name into one element gives the nominal
semantics.** -/
theorem merge_modelN {I : DInterp CN RN D} {ind : Ind → D} {O : List (Axiom CN RN)}
    {Ab : ABox CN RN Ind} {negs : List (RN × Ind × Ind)} (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S)
    (hm : Model8 nom S I ind O Ab negs) (hu : Uniform nom S I) :
    DModelN nom S (quotI I (mergeS nom S I)) (fun o => ⟦ind o⟧) O Ab negs := by
  have hp := merge_pres hu
  refine ⟨⟨quot_model hp hm.1.1, fun p hp' => ?_, fun p hp' => ?_⟩, fun o ho q => ?_, fun p hp' => ?_⟩
  · exact (gext_quot hp p.1 (ind p.2)).2 (hm.1.2.1 p hp')
  · exact (evalR_quot p.1 _ _).2 ⟨_, _, (mergeS nom S I).refl _, (mergeS nom S I).refl _, hm.1.2.2 p hp'⟩
  · induction q using Quotient.inductionOn with
    | h d =>
      constructor
      · rintro ⟨d', hd, hn⟩
        rw [← hd]
        exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨o, ho, hn, hm.2.1 o ho⟩)
      · intro h
        exact ⟨ind o, h.symm, hm.2.1 o ho⟩
  · rintro ⟨d', e', h1, h2, hR⟩
    have ha : I.conc (nom p.2.1) d' :=
      (hp d' (ind p.2.1) (Quotient.exact h1) (.atom _)).2 (hm.2.1 _ (hS p hp').1)
    have hb : I.conc (nom p.2.2) e' :=
      (hp e' (ind p.2.2) (Quotient.exact h2) (.atom _)).2 (hm.2.1 _ (hS p hp').2)
    exact hm.2.2 p hp' d' e' ha hR hb

/-- A nominal model is a uniform model of the clauses without DL8. -/
theorem model8_of_N {I : DInterp CN RN D} {ind : Ind → D} {O : List (Axiom CN RN)}
    {Ab : ABox CN RN Ind} {negs : List (RN × Ind × Ind)} (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S)
    (hm : DModelN nom S I ind O Ab negs) : Model8 nom S I ind O Ab negs ∧ Uniform nom S I := by
  refine ⟨⟨hm.1, fun o ho => (hm.2.1 o ho _).2 rfl, fun p hp d e hd hR he => ?_⟩, ?_⟩
  · rw [(hm.2.1 _ (hS p hp).1 d).1 hd, (hm.2.1 _ (hS p hp).2 e).1 he] at hR
    exact hm.2.2 p hp hR
  · intro o ho d e hd he C
    rw [(hm.2.1 o ho d).1 hd, (hm.2.1 o ho e).1 he]

/-- Consistency over uniform models of the clauses without DL8. -/
def Consistent8 (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) :
    Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Model8 nom S I ind O Ab negs ∧ Uniform nom S I

def Entails8 (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind))
    (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Model8 nom S I ind O Ab negs →
    Uniform nom S I → ∀ d, I.conc A d → I.conc B d

/-- **Nominals of any polarity: consistency** is consistency over uniform
models of the clauses without DL8. -/
theorem posnom_consistent_iff {O : List (Axiom CN RN)} {Ab : ABox CN RN Ind}
    {negs : List (RN × Ind × Ind)} (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S) :
    DConsistentN nom S O Ab negs ↔ Consistent8 (nom := nom) (S := S) O Ab negs := by
  constructor
  · rintro ⟨D, I, ind, hm⟩; exact ⟨D, I, ind, model8_of_N hS hm⟩
  · rintro ⟨D, I, ind, hm, hu⟩; exact ⟨_, _, _, merge_modelN hS hm hu⟩

/-- **Nominals of any polarity: subsumption** between any class names. -/
theorem posnom_entails_iff {O : List (Axiom CN RN)} {Ab : ABox CN RN Ind}
    {negs : List (RN × Ind × Ind)} (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S) (A B : CN) :
    DEntailsN nom S O Ab negs A B ↔ Entails8 (nom := nom) (S := S) O Ab negs A B := by
  constructor
  · intro h D I ind hm hu d hA
    have := h _ _ _ (merge_modelN hS hm hu) ⟦d⟧ (gext_quot (merge_pres hu) (.atom A) d |>.2 hA)
    exact (gext_quot (merge_pres hu) (.atom B) d).1 this
  · intro h D I ind hm d hA
    obtain ⟨h1, h2⟩ := model8_of_N hS hm
    exact h D I ind h1 h2 d hA

end ContextCalculus.CBAlg.PosNomMerge
