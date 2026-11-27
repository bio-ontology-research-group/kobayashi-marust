import ContextCalculus.OWLFrontend.FreshIndividualTop

/-! Semantic reductions to the existing typed class-assertion query boundary.
The source ontology, its rule grounding domain, datatype map and built-ins stay
fixed. Freshness is required only for the universal subsumption reduction. -/
namespace ContextCalculus.OWLFrontend.QueryReductions
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes

/-- Positive data assertions are exactly has-value class assertions, including
named/anonymous individuals and top/bottom data properties. -/
theorem data_assertion_iff (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR)
    (p : DataProp) (a : Individual) (l : Literal) :
    EntailsAtR DM bi R (.dataPropertyAssertion p a l) ↔
      EntailsAtR DM bi R (.classAssertion (.dataHasValue p l) a) := by
  simp only [EntailsAtR, Interp.sat, Interp.ext]

/-- Negation remains open-world: absence of a positive assertion alone does
not establish the negative assertion. The checked complement is necessary. -/
theorem negative_data_assertion_iff (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR)
    (p : DataProp) (a : Individual) (l : Literal) :
    EntailsAtR DM bi R (.negativeDataPropertyAssertion p a l) ↔
      EntailsAtR DM bi R (.classAssertion (.not (.dataHasValue p l)) a) := by
  simp only [EntailsAtR, Interp.sat, Interp.ext]

/-- Arbitrary class inclusion is a universal Boolean class expression. -/
theorem subclass_iff_top (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR)
    (c d : ClassExpr) :
    EntailsAtR DM bi R (.subClassOf c d) ↔
      EntailsAtR DM bi R (.subClassOf .thing (.or [.not c,d])) := by
  classical
  constructor
  · intro h D _ I hI x _
    simp only [Interp.ext]
    by_cases hc : I.ext c x
    · exact ⟨d,by simp, h D I hI x hc⟩
    · exact ⟨.not c,by simp,by simpa only [Interp.ext] using hc⟩
  · intro h D _ I hI x hc
    have hh := h D I hI x (by simp only [Interp.ext])
    simp only [Interp.ext] at hh
    obtain ⟨e,he,hext⟩ := hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [Interp.ext] at hext
      exact False.elim (hext hc)
    · exact hext

/-- A query-only fresh name turns that universal expression into an existing
class-assertion query without declaring the name in the original source. -/
theorem subclass_iff_fresh_type (DM : DatatypeMap) (bi : BuiltIns DM) (R : OntologyR)
    (c d : ClassExpr) (a : IRI) (hR : a ∉ R.named)
    (hc : a ∉ c.namedIndividuals) (hd : a ∉ d.namedIndividuals) :
    EntailsAtR DM bi R (.subClassOf c d) ↔
      EntailsAtR DM bi R (.classAssertion (.or [.not c,d]) (.named a)) := by
  rw [subclass_iff_top]
  exact (FreshIndividualTop.entails_type_iff_top DM bi R (.or [.not c,d]) a hR
    (by simpa [ClassExpr.namedIndividuals] using And.intro hc hd)).symm

/-- Existing typed-query acceptance certifies both polarities of a positive
or negative data assertion, rather than interpreting checker failure as false. -/
theorem checked_data_assertion (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) (R : OntologyR) (p : DataProp)
    (a : Individual) (l : Literal) (hint : Option RawHint) (v : Bool)
    (h : GeneralRules.typedQuery R (.type (.dataHasValue p l) a) hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.dataPropertyAssertion p a l) := by
  exact (GeneralRules.typedQuery_sound pat bi h).trans (data_assertion_iff _ _ _ _ _ _).symm

theorem checked_negative_data_assertion (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) (R : OntologyR) (p : DataProp)
    (a : Individual) (l : Literal) (hint : Option RawHint) (v : Bool)
    (h : GeneralRules.typedQuery R (.type (.not (.dataHasValue p l)) a) hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.negativeDataPropertyAssertion p a l) := by
  exact (GeneralRules.typedQuery_sound pat bi h).trans (negative_data_assertion_iff _ _ _ _ _ _).symm

theorem checked_subclass (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) (R : OntologyR) (c d : ClassExpr)
    (a : IRI) (hint : Option RawHint) (v : Bool) (hR : a ∉ R.named)
    (hc : a ∉ c.namedIndividuals) (hd : a ∉ d.namedIndividuals)
    (h : GeneralRules.typedQuery R (.type (.or [.not c,d]) (.named a)) hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.subClassOf c d) := by
  exact (GeneralRules.typedQuery_sound pat bi h).trans
    (subclass_iff_fresh_type _ _ _ _ _ _ hR hc hd).symm

end ContextCalculus.OWLFrontend.QueryReductions
#print axioms ContextCalculus.OWLFrontend.QueryReductions.data_assertion_iff
#print axioms ContextCalculus.OWLFrontend.QueryReductions.negative_data_assertion_iff
#print axioms ContextCalculus.OWLFrontend.QueryReductions.subclass_iff_top
#print axioms ContextCalculus.OWLFrontend.QueryReductions.subclass_iff_fresh_type
#print axioms ContextCalculus.OWLFrontend.QueryReductions.checked_data_assertion
#print axioms ContextCalculus.OWLFrontend.QueryReductions.checked_negative_data_assertion
#print axioms ContextCalculus.OWLFrontend.QueryReductions.checked_subclass
