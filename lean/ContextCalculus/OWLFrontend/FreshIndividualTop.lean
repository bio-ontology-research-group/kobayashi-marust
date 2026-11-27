import ContextCalculus.OWL.FreshIndividual
import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries
import ContextCalculus.OWLFrontend.GeneralRulePublication
import ContextCalculus.OWLFrontend.GeneralQueryPublication

/-! Top-class extraction through an unconstrained named query individual.
The original ontology is never extended before its keys/rules are read. -/
namespace ContextCalculus.OWLFrontend.FreshIndividualTop
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open ContextCalculus.OWL.FreshIndividual

/-- Original-source equivalence at every fixed datatype map and built-in
reading. The query name is absent from the source named domain and from CE. -/
theorem entails_type_iff_top (DM : DatatypeMap) (bi : BuiltIns DM)
    (R : OntologyR) (CE : ClassExpr) (a : IRI)
    (hR : a ∉ R.named) (hCE : a ∉ CE.namedIndividuals) :
    EntailsAtR DM bi R (.classAssertion CE (.named a)) ↔
      EntailsAtR DM bi R (.subClassOf .thing CE) := by
  constructor
  · intro h Dom _ I hI y _
    have hJ := (modelR_reassign bi I a y hR).2 hI
    have htype := h Dom (reassign I a y) hJ
    change (reassign I a y).ext CE ((reassign I a y).ind (.named a)) at htype
    simpa only [reassign_self,ext_reassign I a y CE hCE] using htype
  · intro h Dom _ I hI
    exact h Dom I hI (I.ind (.named a)) (by simp only [Interp.ext])

/-- Named classes, including a literal IRI that resembles a builtin spelling,
contain no individual names. Only source freshness is needed. -/
theorem entails_named_type_iff_top (DM : DatatypeMap) (bi : BuiltIns DM)
    (R : OntologyR) (C a : IRI) (hR : a ∉ R.named) :
    EntailsAtR DM bi R (.classAssertion (.cls C) (.named a)) ↔
      EntailsAtR DM bi R (.subClassOf .thing (.cls C)) :=
  entails_type_iff_top DM bi R (.cls C) a hR (by simp [ClassExpr.namedIndividuals])

theorem ordinary_entails_type_iff_top (DM : DatatypeMap) (O : Ontology)
    (CE : ClassExpr) (a : IRI) (hO : a ∉ O.namedIndividuals)
    (hCE : a ∉ CE.namedIndividuals) :
    EntailsAt DM O (.classAssertion CE (.named a)) ↔
      EntailsAt DM O (.subClassOf .thing CE) := by
  have h := entails_type_iff_top DM (fun _ _ => False) ⟨O,[]⟩ CE a
    (by simpa [OntologyR.named] using hO) hCE
  simpa only [EntailsAtR,EntailsAt,modelR_nil] using h

/-- Every class expression is below Thing, so the checked inclusion is exactly
membership of the top equivalence node, not merely one side of equivalence. -/
theorem entails_top_iff_equivalent (DM : DatatypeMap) (bi : BuiltIns DM)
    (R : OntologyR) (CE : ClassExpr) :
    EntailsAtR DM bi R (.subClassOf .thing CE) ↔
      EntailsAtR DM bi R (.equivalentClasses [.thing,CE]) := by
  constructor
  · intro h D _ I hI c hc d hd y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact hy
    · exact h D I hI y hy
    · simp only [Interp.ext]
    · exact hy
  · intro h D _ I hI y hy
    exact h D I hI .thing (by simp) CE (by simp) y hy

/-- An actual accepted positive or negative typed query answer is exactly the
original top-inclusion bit. Grounding still belongs to typedQuery's original R. -/
theorem typedQuery_top_sound (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {CE : ClassExpr} {a : IRI}
    {hint : Option RawHint} {v : Bool} (hR : a ∉ R.named) (hCE : a ∉ CE.namedIndividuals)
    (h : GeneralRules.typedQuery R (.type CE (.named a)) hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing CE) :=
  (GeneralRules.typedQuery_sound pat bi h).trans
    (entails_type_iff_top (owl2MapP pat) bi R CE a hR hCE)

theorem typedQuery_top_false_iff (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) {R : OntologyR} {CE : ClassExpr} {a : IRI}
    {hint : Option RawHint} {v : Bool} (hR : a ∉ R.named) (hCE : a ∉ CE.namedIndividuals)
    (h : GeneralRules.typedQuery R (.type CE (.named a)) hint = some v) :
    v = false ↔ ¬ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing CE) := by
  have ht := typedQuery_top_sound pat bi hR hCE h
  cases v <;> simp_all

/-- Complete top-equivalence classification over an explicit exact class
signature: all bits, including absent/false top classes, must be checked. The
signature premise identifies the requested universe rather than inferring one
from the candidate. A single source-fresh name can be reused for every class. -/
theorem complete_top_bits (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    (R : OntologyR) (classes : List IRI) (bits : IRI → Bool)
    (a : IRI) (hint : IRI → Option RawHint)
    (hsig : ∀ C, C ∈ classes ↔ C ∈ GeneralRulePublication.classNames R) (hR : a ∉ R.named)
    (hcheck : ∀ C ∈ classes,
      GeneralRules.typedQuery R (.type (.cls C) (.named a)) (hint C) = some (bits C)) :
    (∀ C ∈ GeneralRulePublication.classNames R, bits C = true ↔
      EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing (.cls C))) ∧
    (∀ C ∈ GeneralRulePublication.classNames R, bits C = false ↔
      ¬ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing (.cls C))) := by
  constructor
  · intro C hC
    exact typedQuery_top_sound pat bi hR (by simp [ClassExpr.namedIndividuals])
      (hcheck C ((hsig C).2 hC))
  · intro C hC
    exact typedQuery_top_false_iff pat bi hR (by simp [ClassExpr.namedIndividuals])
      (hcheck C ((hsig C).2 hC))

/-- The signature is supplied by an actually accepted whole-classification
candidate, rather than an unchecked Java list. -/
theorem checked_classification_top_bits (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) (R : OntologyR) (p : FiniteCover.Publication)
    (hints : GeneralRulePublication.Hints) (bits : IRI → Bool) (a : IRI)
    (hint : IRI → Option RawHint)
    (hp : GeneralRulePublication.checkPublication R p hints = some true)
    (hR : a ∉ R.named)
    (hcheck : ∀ C ∈ p.names,
      GeneralRules.typedQuery R (.type (.cls C) (.named a)) (hint C) = some (bits C)) :
    (∀ C ∈ GeneralRulePublication.classNames R, bits C = true ↔
      EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing (.cls C))) ∧
    (∀ C ∈ GeneralRulePublication.classNames R, bits C = false ↔
      ¬ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing (.cls C))) :=
  complete_top_bits pat bi R p.names bits a hint
    (GeneralRulePublication.checkPublication_sound pat bi hp).1 hR hcheck

/-- The existing exact-text query checker can certify either top bit. The
freshness hypotheses concern its actual parsed original source and expression. -/
theorem checked_top_claim (pat : String → String → Prop) (bi : BuiltIns (owl2MapP pat))
    {source query : String} {p : GeneralQueryPublication.Claim} {R : OntologyR}
    {CE : ClassExpr} {a : IRI} {hint : Option RawHint}
    (hp : GeneralQueryPublication.prepare source query = .ok (R,.type CE (.named a)))
    (hR : a ∉ R.named) (hCE : a ∉ CE.namedIndividuals)
    (h : GeneralQueryPublication.checkPublication source query p hint = .ok true) :
    p.source = source ∧ p.query = query ∧
      (p.answer = true ↔ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing CE)) ∧
      (p.answer = false ↔ ¬ EntailsAtR (owl2MapP pat) bi R (.subClassOf .thing CE)) := by
  simp only [GeneralQueryPublication.checkPublication,hp] at h
  cases hc : GeneralQueryPublication.checkClaim source query R (.type CE (.named a)) p hint with
  | none => simp [hc] at h
  | some v =>
    have hv : v = true := by simpa [hc] using h
    subst v
    obtain ⟨hs,hq,hv⟩ := (GeneralQueryPublication.checkClaim_true_iff _ _ _ _ _ _).1 hc
    exact ⟨hs,hq,typedQuery_top_sound pat bi hR hCE hv,typedQuery_top_false_iff pat bi hR hCE hv⟩

end ContextCalculus.OWLFrontend.FreshIndividualTop
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.entails_type_iff_top
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.entails_named_type_iff_top
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.ordinary_entails_type_iff_top
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.typedQuery_top_sound
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.typedQuery_top_false_iff
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.complete_top_bits

#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.checked_classification_top_bits
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.checked_top_claim

#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.entails_top_iff_equivalent
