import ContextCalculus.OWLFrontend.FreshRoleQueries

namespace ContextCalculus.OWLFrontend.FreshRoleQueries.Tests
open ContextCalculus.OWL
private def bi : BuiltIns DatatypeMap.trivial := fun _ _ => False
private def source : OntologyR := ⟨⟨[.irreflexive (.named "r")]⟩,[]⟩
private def witness : Interp DatatypeMap.trivial Bool where
  cls _ _ := False
  role _ x y := x ≠ y
  ind _ := false
  dprop _ _ _ := False
  dtype _ _ := False

/-- Reusing the same fresh name probes only diagonal pairs: an irreflexive
role passes that test even though it can have off-diagonal edges. -/
theorem distinct_names_are_necessary :
    EntailsAtR DatatypeMap.trivial bi source
      (.classAssertion (inclusionClass (.named "r") .bot "a") (.named "a")) ∧
    ¬ EntailsAtR DatatypeMap.trivial bi source (.subObjectPropertyOf [.named "r"] .bot) := by
  constructor
  · intro D _ I hI
    apply (ext_inclusionClass I (.named "r") .bot "a" (I.ind (.named "a"))).2
    intro hr
    exact False.elim (hI.1 (.irreflexive (.named "r")) (by simp [source]) _ hr)
  · intro h
    have hI : ModelR bi source witness := by
      simp [ModelR,source,Interp.sat,Interp.prop,witness]
    have bad := (singleton_role_axiom witness source.named (.named "r") .bot).1
      (h Bool witness hI) false true (by simp [Interp.prop,witness])
    exact bad

#guard source.named == []
#guard (inclusionClass .top .bot "b").namedIndividuals == []
#guard (inclusionClass (.named "r") (.named "s") "b").namedIndividuals == ["b","b"]
#guard (valueClass (.named "owl:topObjectProperty") "b").namedIndividuals == ["b"]

end ContextCalculus.OWLFrontend.FreshRoleQueries.Tests
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.Tests.distinct_names_are_necessary
