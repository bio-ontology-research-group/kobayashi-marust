import ContextCalculus.SROIQ.FiniteAutomatonEncoding
import ContextCalculus.SROIQ.ReflexiveRoleLanguage
import ContextCalculus.SROIQ.RoleGrammarCongruence

/-! Actual finite-state chain elimination for a hierarchy with no stack rank.
The source adds a nontrivial universal restriction to the reflexive cyclic
role hierarchy. Its direct encoding has 21 clauses and no complex chains;
no semantic role rewrite or raw-stack exploration is used by this encoder. -/
namespace ContextCalculus.SROIQ.ReflexiveAutomatonEncoding
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Clause Ontology models satClause)
open AutomatonClosureObstacle (a b c d)
open ReflexiveRoleCollapse
open FiniteAutomaton

/-- Two concept names make the universal restriction semantically nontrivial. -/
def source : Ontology (Fin 2) (Fin 4) :=
  cycle a b c d ++ [.allRight 0 a 1]

def machine : Family 4 Bool where
  states := [false,true]
  complete s := by cases s <;> simp
  start _ := true
  step S s R := s && (Example.forward R == Example.forward S)
  final _ s := s

theorem machine_dfa (R : RoleT (Fin 4)) : machine.dfa R = Example.automaton R := rfl

/-- Adding concept constraints does not alter the role-word grammar. -/
theorem source_language (w : List (RoleT (Fin 4))) (R : RoleT (Fin 4)) :
    Gen source w R ↔ Gen Example.original w R := by
  apply gen_iff_of_chains
  intro body S
  simp [source,Example.original,cycle]

theorem exact_source : Exact source machine := by
  intro q _ w
  rw [machine_dfa]
  exact (Example.automaton_exact q.2.1 w).trans (source_language w q.2.1).symm

theorem simple_counts : SimpleCounts source := by
  intro X k R Y h
  simp [source,cycle] at h

theorem accepted_regularity : Proc.regularB source = true := by decide +kernel
theorem no_synthesized_rank : Ranked.synthesisCheck source = false := by decide +kernel

def encoded := encode source machine

theorem encoded_size : encoded.length = 21 := by decide +kernel

theorem encoded_shape : SRIQ.IsALCHIQ encoded := encode_isALCHIQ source machine

theorem model_exists_iff (D : Type) :
    (∃ I : Interp D (Fin 2) (Fin 4), models I source) ↔
      ∃ J : Interp D (Name 2 4 Bool) (Fin 4), models J encoded :=
  FiniteAutomaton.model_exists_iff exact_source simple_counts

theorem subsumption_iff (X Y : Fin 2) : SRIQ.EntailsSub source X Y ↔
    SRIQ.EntailsSub encoded (.inl X) (.inl Y) :=
  encode_correct exact_source simple_counts X Y

/-- Reflexivity makes the source universal clause imply X ⊑ Y. -/
theorem source_entails : SRIQ.EntailsSub source 0 1 := by
  intro D _ I hI x hx
  have hall := hI (.allRight 0 a 1) (by simp [source])
  have hrefl := hI (.chain [] a) (by simp [source,cycle])
  exact hall x hx x (hrefl x x rfl)

theorem encoded_entails : SRIQ.EntailsSub encoded (.inl 0) (.inl 1) :=
  (subsumption_iff 0 1).1 source_entails

/-- The example is consistent; the implication is not vacuous. -/
theorem source_has_model : ∃ I : Interp Unit (Fin 2) (Fin 4), models I source := by
  let I : Interp Unit (Fin 2) (Fin 4) := { c := fun _ _ => True, r := fun _ _ _ => True }
  refine ⟨I,?_⟩
  intro cl hcl
  simp only [source,cycle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hcl
  rcases hcl with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
    simp [satClause,Interp.rt,I,a,b,c,d]

theorem encoded_has_model : ∃ J : Interp Unit (Name 2 4 Bool) (Fin 4), models J encoded :=
  (model_exists_iff Unit).1 source_has_model

end ContextCalculus.SROIQ.ReflexiveAutomatonEncoding
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.exact_source
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.encoded_size
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.encoded_shape
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.model_exists_iff
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.subsumption_iff
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.encoded_entails
#print axioms ContextCalculus.SROIQ.ReflexiveAutomatonEncoding.encoded_has_model
