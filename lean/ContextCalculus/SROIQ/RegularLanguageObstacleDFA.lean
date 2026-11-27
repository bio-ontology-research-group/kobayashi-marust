import ContextCalculus.SROIQ.RegularLanguageObstacle
import Mathlib.Computability.DFA

/-! # The accepted hierarchy has no exact finite word automaton

Distinct prefixes `C^i` must reach distinct states: the suffix `A (D C)^i`
distinguishes the prefix `C^i` from every `C^j` with `i ≠ j`.
This is a statement about exact recognition of the generated word language.
It does not assert undecidability of ontology reasoning.
-/

namespace ContextCalculus.SROIQ.RegularLanguageObstacle

open ContextCalculus.SRI (RoleT)

/-- Any exact deterministic recognizer needs infinitely many distinct states. -/
theorem prefix_states_injective {State : Type*} (M : DFA (RoleT (Fin 6)) State)
    (hExact : ∀ w, w ∈ M.accepts ↔ Gen ontology w a) :
    Function.Injective (fun i : Nat => M.eval (List.replicate i c)) := by
  intro i j hij
  have heval : M.eval (slice i i) = M.eval (slice j i) := by
    simpa only [slice, List.append_assoc, DFA.eval, DFA.evalFrom_of_append] using
      congrArg (fun state => M.evalFrom state ([a] ++ suffix i)) hij
  have hi : M.eval (slice i i) ∈ M.accept :=
    M.mem_accepts.1 ((hExact _).2 (gen_balanced i))
  have hj : slice j i ∈ M.accepts := M.mem_accepts.2 (heval ▸ hi)
  exact ((gen_slice_iff j i).1 ((hExact _).1 hj)).symm

theorem no_finite_dfa {State : Type*} [Finite State] (M : DFA (RoleT (Fin 6)) State) :
    ¬ (∀ w, w ∈ M.accepts ↔ Gen ontology w a) := by
  intro hExact
  exact not_injective_infinite_finite _ (prefix_states_injective M hExact)

/-- Nonregularity in Mathlib's standard finite-automaton sense. -/
theorem language_not_regular :
    ¬ Language.IsRegular {w : List (RoleT (Fin 6)) | Gen ontology w a} := by
  rintro ⟨State, hFinite, M, hM⟩
  letI := hFinite
  apply no_finite_dfa M
  intro w
  rw [hM]
  rfl

/-- The existing ontology-order predicate does not guarantee regular role
languages. Both halves refer to the same fixed six-role ontology. -/
theorem accepted_nonregular_language :
    Proc.Regular ontology ∧
      ¬ Language.IsRegular {w : List (RoleT (Fin 6)) | Gen ontology w a} :=
  ⟨regular, language_not_regular⟩

end ContextCalculus.SROIQ.RegularLanguageObstacle

#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.prefix_states_injective
#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.no_finite_dfa
#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.language_not_regular
#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.accepted_nonregular_language
