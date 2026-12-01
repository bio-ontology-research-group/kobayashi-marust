import ContextCalculus.CBAlg.PosNomMerge

/-!
# Positive nominals: for KM's normal form, the names are enough

`PosNomMerge.merge_modelN` merges the elements of each nominal name when
they have the same **concepts** (every `GConcept`, nested existentials
included).  A model built from a closed engine state does not give that
directly: what the paper's construction controls is the **label** of an
element, i.e. its concept names.  This module shows that for the axiom
shapes KM's normal form produces (definers make every axiom shallow), equal
labels suffice:

* `IsBool`: a Boolean combination of names; `BodyOK`: a Boolean body or
  `∃R.C` with `C` Boolean; `UpC`: positive combinations of Boolean concepts
  and existentials; `ShallowAx`: a Boolean body with an `UpC` head or a
  head `∀R.C` (`C` Boolean), or an existential body with an `UpC` head, or
  a role inclusion.
* `quot_modelS`: the quotient of a model of shallow axioms by an
  equivalence that preserves concept **names** (`PresA`) is a model, and
  every element keeps its names (`gext_quot_bool`).
* `merge_modelNS`: a model of the clauses without DL8 in which all elements
  of each nominal name have the same names (`AUniform`) becomes a model with
  the nominal semantics; the ABox may assert `UpC` concepts.
* `posnomS_consistent_iff`, `posnomS_entails_iff`: for shallow axioms, the
  ontology with nominals of any polarity has exactly the answers of the
  DL8-free semantics over name-uniform models.

So the engine-side obligation for positive nominals is: from a closed
state, a model of the DL8-free clauses in which every element of `nom o`
has the label of `o`.  The counterexample `NVPosNom.nv_nom1_nonuniform`
shows the obligation cannot be dropped; `NVPosNomS` shows the shallow
hypothesis holds on the `nom1` witness.
-/

namespace ContextCalculus.CBAlg.PosNomShallow

open ContextCalculus.CBAlg Front FrontABox NomNeg PosNomMerge

set_option linter.unusedSectionVars false

variable {CN RN Ind D : Type}

/-! ## Shapes -/

/-- A Boolean combination of concept names. -/
def IsBool : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .not C => IsBool C
  | .and C E => IsBool C ∧ IsBool E
  | .or C E => IsBool C ∧ IsBool E
  | .ex _ _ => False
  | .all _ _ => False

/-- Positive combinations of Boolean concepts and existentials. -/
def UpC : GConcept CN RN → Prop
  | .and C E => UpC C ∧ UpC E
  | .or C E => UpC C ∧ UpC E
  | .ex _ C => UpC C
  | C => IsBool C

/-- The axiom shapes of KM's normal form. -/
def ShallowAx : Axiom CN RN → Prop
  | .sub C E =>
    (IsBool C ∧ (UpC E ∨ ∃ R F, E = .all R F ∧ IsBool F)) ∨
      (∃ R F, C = .ex R F ∧ IsBool F ∧ UpC E)
  | .rsub _ _ => True

/-! ## Quotients that preserve names -/

section Quot

variable {I : DInterp CN RN D} {s : Setoid D}

/-- The equivalence preserves every concept name. -/
def PresA (I : DInterp CN RN D) (s : Setoid D) : Prop :=
  ∀ d e, s.r d e → ∀ A, I.conc A d ↔ I.conc A e

theorem gext_quot_bool (hp : PresA I s) :
    ∀ (C : GConcept CN RN), IsBool C → ∀ d, gext (quotI I s) C ⟦d⟧ ↔ gext I C d
  | .top, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .atom A, _, d => by
    constructor
    · rintro ⟨d', h, hA⟩; exact (hp d' d (Quotient.exact h) A).1 hA
    · intro h; exact ⟨d, rfl, h⟩
  | .not C, h, d => not_congr (gext_quot_bool hp C h d)
  | .and C E, h, d => and_congr (gext_quot_bool hp C h.1 d) (gext_quot_bool hp E h.2 d)
  | .or C E, h, d => or_congr (gext_quot_bool hp C h.1 d) (gext_quot_bool hp E h.2 d)

/-- Boolean concepts are constant on classes. -/
theorem bool_pres (hp : PresA I s) {C : GConcept CN RN} (hC : IsBool C) {d e : D}
    (h : s.r d e) : gext I C d ↔ gext I C e := by
  rw [← gext_quot_bool hp C hC d, ← gext_quot_bool hp C hC e, Quotient.sound h]

theorem gext_quot_up (hp : PresA I s) :
    ∀ (C : GConcept CN RN), UpC C → ∀ d, gext I C d → gext (quotI I s) C ⟦d⟧
  | .top, _, _, _ => trivial
  | .bot, _, _, h => h
  | .atom A, h, d, hA => (gext_quot_bool hp (.atom A) h d).2 hA
  | .not C, h, d, hC => (gext_quot_bool hp (.not C) h d).2 hC
  | .and C E, h, d, hd => ⟨gext_quot_up hp C h.1 d hd.1, gext_quot_up hp E h.2 d hd.2⟩
  | .or C E, h, d, hd => hd.elim (fun h1 => .inl (gext_quot_up hp C h.1 d h1))
      (fun h2 => .inr (gext_quot_up hp E h.2 d h2))
  | .ex R C, h, d, ⟨e, hR, hC⟩ =>
    ⟨⟦e⟧, (evalR_quot R d e).2 ⟨d, e, s.refl _, s.refl _, hR⟩, gext_quot_up hp C h e hC⟩
  | .all _ _, h, _, _ => h.elim

/-- **The quotient of a model of shallow axioms by a name-preserving
equivalence is a model.** -/
theorem quot_modelS (hp : PresA I s) {O : List (Axiom CN RN)} (hsh : ∀ ax ∈ O, ShallowAx ax)
    (hm : DModel I O) : DModel (quotI I s) O := by
  intro ax hax
  have h := hm ax hax
  have hs := hsh ax hax
  cases ax with
  | sub C E =>
    intro q hq
    induction q using Quotient.inductionOn with
    | h d =>
      rcases hs with ⟨hC, hE | ⟨R, F, rfl, hF⟩⟩ | ⟨R, F, rfl, hF, hE⟩
      · exact gext_quot_up hp E hE d (h d ((gext_quot_bool hp C hC d).1 hq))
      · intro q' hq'
        induction q' using Quotient.inductionOn with
        | h e =>
          obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq'
          have hCd' : gext I C d' := (bool_pres hp hC h1).2 ((gext_quot_bool hp C hC d).1 hq)
          have hFe' : gext I F e' := h d' hCd' e' hR
          exact (gext_quot_bool hp F hF e).2 ((bool_pres hp hF h2).1 hFe')
      · obtain ⟨q', hq', hFq⟩ := hq
        induction q' using Quotient.inductionOn with
        | h e =>
          obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq'
          have hFe' : gext I F e' := (bool_pres hp hF h2).2 ((gext_quot_bool hp F hF e).1 hFq)
          have := gext_quot_up hp E hE d' (h d' ⟨e', hR, hFe'⟩)
          rwa [Quotient.sound h1] at this
  | rsub R T =>
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h d =>
      induction q₂ using Quotient.inductionOn with
      | h e =>
        obtain ⟨d', e', h1, h2, hR⟩ := (evalR_quot R d e).1 hq
        exact (evalR_quot T d e).2 ⟨d', e', h1, h2, h _ _ hR⟩

end Quot

/-! ## Merging the nominals by their names -/

variable (nom : Ind → CN) (S : List Ind)

/-- All elements of each nominal name have the same concept names. -/
def AUniform (I : DInterp CN RN D) : Prop :=
  ∀ o ∈ S, ∀ d e, I.conc (nom o) d → I.conc (nom o) e → ∀ A, I.conc A d ↔ I.conc A e

variable {nom S}

theorem uniform_aUniform {I : DInterp CN RN D} (hu : Uniform nom S I) : AUniform nom S I :=
  fun o ho d e hd he A => hu o ho d e hd he (.atom A)

theorem merge_presA {I : DInterp CN RN D} (hu : AUniform nom S I) : PresA I (mergeS nom S I) := by
  intro d e h
  induction h with
  | rel d e hl => obtain ⟨o, ho, h1, h2⟩ := hl; exact hu o ho d e h1 h2
  | refl => exact fun _ => Iff.rfl
  | symm _ _ _ ih => exact fun A => (ih A).symm
  | trans _ _ _ _ _ ih1 ih2 => exact fun A => (ih1 A).trans (ih2 A)

/-- **Merging by names gives the nominal semantics** (shallow axioms,
`UpC` class assertions). -/
theorem merge_modelNS {I : DInterp CN RN D} {ind : Ind → D} {O : List (Axiom CN RN)}
    {Ab : ABox CN RN Ind} {negs : List (RN × Ind × Ind)} (hsh : ∀ ax ∈ O, ShallowAx ax)
    (hup : ∀ p ∈ Ab.cas, UpC p.1) (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S)
    (hm : Model8 nom S I ind O Ab negs) (hu : AUniform nom S I) :
    DModelN nom S (quotI I (mergeS nom S I)) (fun o => ⟦ind o⟧) O Ab negs := by
  have hp := merge_presA hu
  refine ⟨⟨quot_modelS hp hsh hm.1.1, fun p hp' => ?_, fun p hp' => ?_⟩, fun o ho q => ?_,
    fun p hp' => ?_⟩
  · exact gext_quot_up hp p.1 (hup p hp') (ind p.2) (hm.1.2.1 p hp')
  · exact (evalR_quot p.1 _ _).2 ⟨_, _, (mergeS nom S I).refl _, (mergeS nom S I).refl _,
      hm.1.2.2 p hp'⟩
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
      (hp d' (ind p.2.1) (Quotient.exact h1) _).2 (hm.2.1 _ (hS p hp').1)
    have hb : I.conc (nom p.2.2) e' :=
      (hp e' (ind p.2.2) (Quotient.exact h2) _).2 (hm.2.1 _ (hS p hp').2)
    exact hm.2.2 p hp' d' e' ha hR hb

def Consistent8A (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) :
    Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Model8 nom S I ind O Ab negs ∧
    AUniform nom S I

def Entails8A (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind))
    (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), Model8 nom S I ind O Ab negs →
    AUniform nom S I → ∀ d, I.conc A d → I.conc B d

/-- **Shallow axioms, nominals of any polarity: consistency** is
consistency over name-uniform models of the clauses without DL8. -/
theorem posnomS_consistent_iff {O : List (Axiom CN RN)} {Ab : ABox CN RN Ind}
    {negs : List (RN × Ind × Ind)} (hsh : ∀ ax ∈ O, ShallowAx ax) (hup : ∀ p ∈ Ab.cas, UpC p.1)
    (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S) :
    DConsistentN nom S O Ab negs ↔ Consistent8A (nom := nom) (S := S) O Ab negs := by
  constructor
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨h1, h2⟩ := model8_of_N hS hm
    exact ⟨D, I, ind, h1, uniform_aUniform h2⟩
  · rintro ⟨D, I, ind, hm, hu⟩; exact ⟨_, _, _, merge_modelNS hsh hup hS hm hu⟩

/-- **Shallow axioms: subsumption** between any class names. -/
theorem posnomS_entails_iff {O : List (Axiom CN RN)} {Ab : ABox CN RN Ind}
    {negs : List (RN × Ind × Ind)} (hsh : ∀ ax ∈ O, ShallowAx ax) (hup : ∀ p ∈ Ab.cas, UpC p.1)
    (hS : ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S) (A B : CN) :
    DEntailsN nom S O Ab negs A B ↔ Entails8A (nom := nom) (S := S) O Ab negs A B := by
  constructor
  · intro h D I ind hm hu d hA
    have hp := merge_presA hu
    have := h _ _ _ (merge_modelNS hsh hup hS hm hu) ⟦d⟧ ((gext_quot_bool hp (.atom A) trivial d).2 hA)
    exact (gext_quot_bool hp (.atom B) trivial d).1 this
  · intro h D I ind hm d hA
    obtain ⟨h1, h2⟩ := model8_of_N hS hm
    exact h D I ind h1 (uniform_aUniform h2) d hA

end ContextCalculus.CBAlg.PosNomShallow
