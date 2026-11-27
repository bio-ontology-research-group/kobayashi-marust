import ContextCalculus.OWLFrontend.FreshIndividualTop

/-! Kernel checks for the fresh-name boundary, including the two necessary
freshness conditions and preservation of the original DL-safe named scope. -/
namespace ContextCalculus.OWLFrontend.FreshIndividualTop.Tests
open ContextCalculus.OWL

private def bi : BuiltIns DatatypeMap.trivial := fun _ _ => False
private def witness : Interp DatatypeMap.trivial Bool where
  cls _ x := x = false
  role _ _ _ := False
  ind _ := false
  dprop _ _ _ := False
  dtype _ _ := False

private def asserted : OntologyR := ⟨⟨[.classAssertion (.cls "C") (.named "a")]⟩,[]⟩
private def emptySource : OntologyR := ⟨⟨[]⟩,[]⟩

/-- Without source freshness, an asserted type is not a universal class. -/
theorem source_freshness_is_necessary :
    EntailsAtR DatatypeMap.trivial bi asserted (.classAssertion (.cls "C") (.named "a")) ∧
      ¬ EntailsAtR DatatypeMap.trivial bi asserted (.subClassOf .thing (.cls "C")) := by
  constructor
  · intro D _ I hI
    exact hI.1 (.classAssertion (.cls "C") (.named "a")) (by simp [asserted])
  · intro h
    have hI : ModelR bi asserted witness := by
      simp [ModelR,asserted,Interp.sat,Interp.ext,witness]
    have bad := h Bool witness hI true (by simp [Interp.ext])
    simp [Interp.ext,witness] at bad

/-- Even with an empty source, CE must not name the query individual: the
assertion a∈{a} always holds while Thing⊑{a} need not hold. -/
theorem expression_freshness_is_necessary :
    EntailsAtR DatatypeMap.trivial bi emptySource
      (.classAssertion (.oneOf [.named "a"]) (.named "a")) ∧
      ¬ EntailsAtR DatatypeMap.trivial bi emptySource
        (.subClassOf .thing (.oneOf [.named "a"])) := by
  constructor
  · intro D _ I _
    simp [Interp.sat,Interp.ext]
  · intro h
    have hI : ModelR bi emptySource witness := by simp [ModelR,emptySource]
    have bad := h Bool witness hI true (by simp [Interp.ext])
    simp [Interp.ext,witness] at bad

private def namedRule : DLRule :=
  ⟨[.cls .thing (.var "x")],[.cls (.cls "C") (.var "x")]⟩
private def ruleOnly : OntologyR := ⟨⟨[]⟩,[namedRule]⟩
private def declaredProbe : OntologyR := ⟨⟨[.declareNamedIndividual "a"]⟩,[namedRule]⟩

/-- The rule is vacuous over the original empty named domain. -/
theorem empty_named_rule_does_not_entail_top :
    ¬ EntailsAtR DatatypeMap.trivial bi ruleOnly (.subClassOf .thing (.cls "C")) := by
  intro h
  have hI : ModelR bi ruleOnly witness := by
    constructor
    · simp [ruleOnly]
    · intro ρ hρ
      have he : ρ = namedRule := by simpa [ruleOnly] using hρ
      subst ρ
      intro σ δ hσ _
      have bad := hσ "x" (by simp [namedRule,DLRule.ivars,RAtom.ivars,IArg.vars])
      simp [Interp.IsNamed,OntologyR.named,Ontology.namedIndividuals,ruleOnly,namedRule,
        DLRule.named,RAtom.named,ClassExpr.namedIndividuals,IArg.named] at bad
  have bad := h Bool witness hI true (by simp [Interp.ext])
  simp [Interp.ext,witness] at bad

/-- Adding the probe declaration before reading the rule changes the answer.
The certified top probe therefore queries the unextended original source. -/
theorem declaring_probe_changes_rule_scope :
    EntailsAtR DatatypeMap.trivial bi declaredProbe
      (.classAssertion (.cls "C") (.named "a")) := by
  intro D _ I hI
  have hr := hI.2 namedRule (by simp [declaredProbe])
  let σ : IRI → D := fun _ => I.ind (.named "a")
  let δ : IRI → DatatypeMap.trivial.Val := fun _ => ()
  have hn : ∀ v ∈ namedRule.ivars, I.IsNamed declaredProbe.named (σ v) := by
    intro v _
    refine ⟨"a",?_,rfl⟩
    simp [declaredProbe,OntologyR.named,Ontology.namedIndividuals,Axiom.namedIndividuals]
  have hb : ∀ atom ∈ namedRule.body, atom.sat bi I σ δ := by
    intro atom hm
    have he : atom = .cls .thing (.var "x") := by simpa [namedRule] using hm
    subst atom; simp [RAtom.sat,Interp.ext]
  have hc := hr σ δ hn hb (.cls (.cls "C") (.var "x")) (by simp [namedRule])
  exact hc

#guard ruleOnly.named == []
#guard declaredProbe.named == ["a"]
#guard GeneralRulePublication.classNames ruleOnly == ["C"]
#guard ! (ruleOnly.named.contains "a")
#guard (.oneOf [Individual.named "a"] : ClassExpr).namedIndividuals == ["a"]
#guard (.oneOf [Individual.anon "a"] : ClassExpr).namedIndividuals == []
#guard (RAtom.cls (.oneOf [.named "nested"]) (.ind (.named "constant"))).named == ["nested","constant"]
#guard (Axiom.hasKey (.oneOf [.named "key-nominal"]) [] []).namedIndividuals == ["key-nominal"]

end ContextCalculus.OWLFrontend.FreshIndividualTop.Tests
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.Tests.source_freshness_is_necessary
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.Tests.expression_freshness_is_necessary
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.Tests.empty_named_rule_does_not_entail_top
#print axioms ContextCalculus.OWLFrontend.FreshIndividualTop.Tests.declaring_probe_changes_rule_scope
