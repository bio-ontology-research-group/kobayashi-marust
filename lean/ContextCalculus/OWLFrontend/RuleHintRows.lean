import ContextCalculus.OWLFrontend.HintWitnessA
import ContextCalculus.OWLFrontend.EdgeStrengthen

/-!
# Hint rows for source ontologies with keys and DL-safe rules

Ground the rules over the source's named individuals **before** adding a row's
counterexample witnesses. Adding those individuals before grounding would
change the DL-safe variable domain. Every model accepted for the encoded
ontology restricts to a model of the original rules and object keys, with
exactly the same class, property and individual interpretation.

This transports all nine existing `HintRowSpec` forms, including batches, to
the source semantics. It does not claim that a hint exists for every true
negative answer or extend the grounding grammar (data keys remain declined).
-/

namespace ContextCalculus.OWLFrontend

open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

/-- The meaning of a certified row on the original ontology with rules. -/
def HintRowSpec.HoldsR (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    (R : OntologyR) : HintRowSpec → Prop
  | .consistent => ConsistentAtR (owl2MapP pat) bi R
  | .nontype C a => ¬ EntailsAtR (owl2MapP pat) bi R (.classAssertion (.cls C) (.named a))
  | .nonsame a b => ¬ EntailsAtR (owl2MapP pat) bi R (.sameIndividual [.named a, .named b])
  | .nonsub A B => ¬ EntailsSubCER (owl2MapP pat) bi R (.cls A) (.cls B)
  | .nondiff a b => ¬ EntailsAtR (owl2MapP pat) bi R (.differentIndividuals [.named a, .named b])
  | .nonrole r a b => ¬ EntailsAtR (owl2MapP pat) bi R (.objectPropertyAssertion r (.named a) (.named b))
  | .nonnrole r a b =>
      ¬ EntailsAtR (owl2MapP pat) bi R (.negativeObjectPropertyAssertion r (.named a) (.named b))
  | .nonsubs A Bs => ∀ B ∈ Bs, ¬ EntailsSubCER (owl2MapP pat) bi R (.cls A) (.cls B)
  | .nontypes a Cs => ∀ C ∈ Cs, ¬ EntailsAtR (owl2MapP pat) bi R (.classAssertion (.cls C) (.named a))

/-- Any model-preserving restriction transports every negative row. -/
theorem holdsR_of_models (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {R : OntologyR} {O : Ontology}
    (hm : ∀ (D : Type) (I : Interp (owl2MapP pat) D), OWL.Model O I → ModelR bi R I)
    {r : HintRowSpec} (h : r.Holds pat O) : r.HoldsR pat bi R := by
  have ha : ∀ ax, EntailsAtR (owl2MapP pat) bi R ax → EntailsAt (owl2MapP pat) O ax :=
    fun ax he D _ I hI => he D I (hm D I hI)
  have hs : ∀ A B, EntailsSubCER (owl2MapP pat) bi R (.cls A) (.cls B) →
      EntailsSubAt (owl2MapP pat) O A B :=
    fun A B he D _ I hI => by
      simpa only [Interp.ext] using he D I (hm D I hI)
  cases r with
  | consistent =>
      obtain ⟨D, hD, I, hI⟩ := h
      exact ⟨D, hD, I, hm D I hI⟩
  | nontype C a => exact fun he => h (ha _ he)
  | nonsame a b => exact fun he => h (ha _ he)
  | nonsub A B => exact fun he => h (hs A B he)
  | nondiff a b => exact fun he => h (ha _ he)
  | nonrole r a b => exact fun he => h (ha _ he)
  | nonnrole r a b => exact fun he => h (ha _ he)
  | nonsubs A Bs => exact fun B hB he => h B hB (hs A B he)
  | nontypes a Cs => exact fun C hC he => h C hC (ha _ he)

/-- Encode source rules first; retain the existing sound edge strengthening. -/
def rulesHintSource (R : OntologyR) : Option Ontology :=
  (rulesOntoK R).map fun O => if hasEdgeAx O then edgeOff O else O

theorem modelR_of_rulesHintSource (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {O : Ontology}
    (h : rulesHintSource R = some O) (D : Type) (I : Interp (owl2MapP pat) D)
    (hI : OWL.Model O I) : ModelR bi R I := by
  obtain ⟨O', hO', rfl⟩ := Option.map_eq_some_iff.1 h
  apply modelR_of_rulesOntoK bi hO' I
  split_ifs at hI
  · exact model_of_edgeOff hI
  · exact hI

/-- One ordinary hint row, on the already encoded source. -/
def rulesHintRowAns (R : OntologyR) (r : HintRowSpec) (hint : RawHint) : Option Bool :=
  (rulesHintSource R).bind fun O => hintRowAns O r hint

theorem rulesHintRowAns_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {r : HintRowSpec} {hint : RawHint}
    (h : rulesHintRowAns R r hint = some true) : r.HoldsR pat bi R := by
  obtain ⟨O, hO, hh⟩ := Option.bind_eq_some_iff.1 h
  exact holdsR_of_models pat bi (modelR_of_rulesHintSource pat bi hO)
    (hintRowAns_sound pat hh)

/-- Class-IRI rows use the OWL meanings of Thing and Nothing. The premises
are exactly the class-name exclusions enforced by the existing row parser. -/
theorem rulesHintNonSubC_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {A B : IRI} {hint : RawHint}
    (h : rulesHintRowAns R (.nonsub A B) hint = some true)
    (hA : A ≠ Parse.owlNothing) (hB : B ≠ Parse.owlThing) :
    ¬ EntailsSubCER (owl2MapP pat) bi R (clsOf A) (clsOf B) := by
  obtain ⟨O, hO, hh⟩ := Option.bind_eq_some_iff.1 h
  exact fun he => hintNonSubC_sound pat hh hA hB fun D _ I hI =>
    he D I (modelR_of_rulesHintSource pat bi hO D I hI)

theorem rulesHintNonSubsC_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {A : IRI} {Bs : List IRI} {hint : RawHint}
    (h : rulesHintRowAns R (.nonsubs A Bs) hint = some true) (hA : A ≠ Parse.owlNothing) :
    ∀ B ∈ Bs, B ≠ Parse.owlThing → ¬ EntailsSubCER (owl2MapP pat) bi R (clsOf A) (clsOf B) := by
  obtain ⟨O, hO, hh⟩ := Option.bind_eq_some_iff.1 h
  intro B hB hBt he
  exact hintNonSubsC_sound pat hh hA B hB hBt fun D _ I hI =>
    he D I (modelR_of_rulesHintSource pat bi hO D I hI)

theorem rulesHintNonTypeC_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {C a : IRI} {hint : RawHint}
    (h : rulesHintRowAns R (.nontype C a) hint = some true) (hC : C ≠ Parse.owlThing) :
    ¬ EntailsAtR (owl2MapP pat) bi R (.classAssertion (clsOf C) (.named a)) := by
  obtain ⟨O, hO, hh⟩ := Option.bind_eq_some_iff.1 h
  exact fun he => hintNonTypeC_sound pat hh hC fun D _ I hI =>
    he D I (modelR_of_rulesHintSource pat bi hO D I hI)

theorem rulesHintNonTypesC_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {a : IRI} {Cs : List IRI} {hint : RawHint}
    (h : rulesHintRowAns R (.nontypes a Cs) hint = some true) :
    ∀ C ∈ Cs, C ≠ Parse.owlThing →
      ¬ EntailsAtR (owl2MapP pat) bi R (.classAssertion (clsOf C) (.named a)) := by
  obtain ⟨O, hO, hh⟩ := Option.bind_eq_some_iff.1 h
  intro C hC hCt he
  exact hintNonTypesC_sound pat hh C hC hCt fun D _ I hI =>
    he D I (modelR_of_rulesHintSource pat bi hO D I hI)

/-- The batched implementation reuses the translation for each requested row. -/
def rulesHintRowsB (R : OntologyR) (r : HintRowSpec) (hints : List RawHint) : List (Option Bool) :=
  match rulesHintSource R with
  | none => hints.map fun _ => none
  | some O => hintRowsB O r hints

theorem rulesHintRowsB_eq (R : OntologyR) (r : HintRowSpec) (hints : List RawHint) :
    rulesHintRowsB R r hints = hints.map (rulesHintRowAns R r) := by
  unfold rulesHintRowsB rulesHintRowAns
  cases h : rulesHintSource R with
  | none => rfl
  | some O => exact hintRowsB_eq O r hints

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.holdsR_of_models
#print axioms ContextCalculus.OWLFrontend.modelR_of_rulesHintSource
#print axioms ContextCalculus.OWLFrontend.rulesHintRowAns_sound
#print axioms ContextCalculus.OWLFrontend.rulesHintRowsB_eq
#print axioms ContextCalculus.OWLFrontend.rulesHintNonSubC_sound
#print axioms ContextCalculus.OWLFrontend.rulesHintNonSubsC_sound
#print axioms ContextCalculus.OWLFrontend.rulesHintNonTypeC_sound
#print axioms ContextCalculus.OWLFrontend.rulesHintNonTypesC_sound
