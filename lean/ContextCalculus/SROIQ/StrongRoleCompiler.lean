import ContextCalculus.SROIQ.ListedRoleAutomaton
import ContextCalculus.SROIQ.RoleEquivalenceLanguage
import ContextCalculus.SROIQ.RegularLanguageObstacleDFA

/-! Automatic finite automata after hierarchy-equivalence normalization.

A strong ranking is compatible with the entire role hierarchy and with
inverse roles. Ordinary production children and the nonrecursive tails of
left/right recursion are strictly lower; transitivity and empty productions
need no lower children. The definition inspects normalized grammar rules,
not reachable states. It differs from the existing overpermissive Regular
predicate. Its compiler constructs every state/transition from the source.
-/
namespace ContextCalculus.SROIQ.StrongRoleCompiler
open ContextCalculus.SRI (RoleT Interp)
open ContextCalculus.SRIQ (Ontology RoleLe models)
open Proc (RT)
open RoleEquivalenceNormalize (normalize)
open FiniteAutomaton
variable {n m : Nat} {D : Type}

/-- Numeric witness for a strict, inverse-compatible role order on equivalence
classes. The production condition ignores the recursive occurrence itself:
`pushedBody` is the whole ordinary body, the right prefix, the left suffix,
or empty for reflexivity/transitivity. -/
structure StrongRanking (O : Ontology (Fin n) (Fin m)) (rank : RT m → Nat) : Prop where
  inverse : ∀ R, rank R.flip = rank R
  hierarchy : ∀ R S, RoleLe O R S → rank R ≤ rank S
  strictHierarchy : ∀ R S, RoleLe O R S → ¬ RoleLe O S R → rank R < rank S
  production : ∀ entry ∈ rules (normalize O),
    ∀ R ∈ Ranked.pushedBody entry.1 entry.2, rank R < rank entry.1

/-- A strong source order guarantees termination of the exact role-machine
construction, including simultaneous left/right recursion and transitivity. -/
theorem synthesis_of_strong {O : Ontology (Fin n) (Fin m)} {rank : RT m → Nat}
    (h : StrongRanking O rank) : Ranked.synthesisCheck (normalize O) = true := by
  apply Ranked.synthesis_complete (ranking := rank)
  apply Ranked.stackRank_of_dependencies
  intro S R hR
  simp only [Ranked.pushDependencies,List.mem_toFinset,List.mem_flatMap,List.mem_append] at hR
  obtain ⟨⟨T,body⟩,hr,hR | hR⟩ := hR
  · split_ifs at hR with hc
    · simp only [Bool.and_eq_true] at hc
      simp only [List.mem_singleton] at hR
      subst R
      apply h.strictHierarchy T S (RoleEquivalenceNormalize.roleLe_normalize_iff.1 (Proc.leB_iff.1 hc.1))
      intro hrev
      have hb := Proc.leB_iff.2 (RoleEquivalenceNormalize.roleLe_normalize_iff.2 hrev)
      simp [hb] at hc
    · simp at hR
  · split_ifs at hR with he
    · exact (h.production (T,body) hr R hR).trans_le
        (h.hierarchy T S (RoleEquivalenceNormalize.roleLe_normalize_iff.1 (Proc.eqvB_iff.1 he).1))
    · simp at hR

/-- This is the executable compiler guard, distinct from `Proc.regularB`. -/
def admittedB (O : Ontology (Fin n) (Fin m)) : Bool := Ranked.synthesisCheck (normalize O)

def compiled (O : Ontology (Fin n) (Fin m)) := ListedRoleAutomaton.compiled (normalize O)

theorem compiled_exact {O : Ontology (Fin n) (Fin m)} (h : admittedB O = true)
    (R : RT m) (w : List (RT m)) :
    w ∈ ((compiled O).dfa R).accepts ↔ Gen O w R :=
  (ListedRoleAutomaton.compiled_exact h R w).trans
    (RoleEquivalenceNormalize.gen_normalize_iff O w R)

theorem compiled_from_strong {O : Ontology (Fin n) (Fin m)} {rank : RT m → Nat}
    (h : StrongRanking O rank) (R : RT m) (w : List (RT m)) :
    w ∈ ((compiled O).dfa R).accepts ↔ Gen O w R :=
  compiled_exact (synthesis_of_strong h) R w

/-- Every admitted role language is regular in the standard finite-DFA sense.
This is a consequence of the constructed machine, not an assumed property. -/
theorem admitted_languages_regular {O : Ontology (Fin n) (Fin m)}
    (h : admittedB O = true) (R : RT m) :
    Language.IsRegular {w : List (RT m) | Gen O w R} := by
  let M := compiled O
  letI := Fintype.ofList M.states M.complete
  refine ⟨_,inferInstance,M.dfa R,?_⟩
  ext w
  exact compiled_exact h R w

def encode (O : Ontology (Fin n) (Fin m)) := FiniteAutomaton.encode (normalize O) (compiled O)

theorem encode_shape (O : Ontology (Fin n) (Fin m)) : SRIQ.IsALCHIQ (encode O) :=
  FiniteAutomaton.encode_isALCHIQ _ _

theorem model_exists_iff {O : Ontology (Fin n) (Fin m)}
    (h : admittedB O = true) (hc : SimpleCounts O) :
    (∃ I : Interp D (Fin n) (Fin m), models I O) ↔
      ∃ J, models (D := D) J (encode O) := by
  unfold encode compiled
  rw [← FiniteAutomaton.model_exists_iff (ListedRoleAutomaton.compiled_certificate h)
    (RoleEquivalenceNormalize.simpleCounts_normalize hc)]
  simp only [RoleEquivalenceNormalize.models_normalize_iff]

theorem encode_correct {O : Ontology (Fin n) (Fin m)}
    (h : admittedB O = true) (hc : SimpleCounts O) (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔ SRIQ.EntailsSub (encode O) (.inl a) (.inl b) := by
  unfold encode compiled
  rw [← FiniteAutomaton.encode_correct (ListedRoleAutomaton.compiled_certificate h)
    (RoleEquivalenceNormalize.simpleCounts_normalize hc)]
  simp only [SRIQ.EntailsSub,RoleEquivalenceNormalize.models_normalize_iff]

namespace Tests
open SRIQ (Clause)
def s : RT 3 := .pos 0
def t : RT 3 := .pos 1
def aliasS : RT 3 := .pos 2

/-- Both directions of recursion, transitivity, reflexivity, and a recursive
alias all occur together. Canonicalization is necessary for the alias case. -/
def mixed : Ontology (Fin 1) (Fin 3) :=
  [.chain [s] aliasS, .chain [aliasS] s, .chain [aliasS,aliasS] aliasS,
   .chain [s,t] aliasS, .chain [t,aliasS] s, .chain [] s]

def rank : RT 3 → Nat
  | .pos r | .inv r => if r = 1 then 0 else 1

theorem mixed_strong : StrongRanking mixed rank := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R; cases R <;> rfl
  · intro R S h
    have hh : ∀ R S : RT 3, Proc.leB mixed R S = true → rank R ≤ rank S := by decide +kernel
    exact hh R S (Proc.leB_iff.2 h)
  · intro R S h hn
    have hh : ∀ R S : RT 3,
        Proc.leB mixed R S = true → Proc.leB mixed S R = false → rank R < rank S := by decide +kernel
    apply hh R S (Proc.leB_iff.2 h)
    cases hb : Proc.leB mixed S R
    · rfl
    · exact (hn (Proc.leB_iff.1 hb)).elim
  · decide +kernel

theorem mixed_raw_rank_rejected : Ranked.synthesisCheck mixed = false := by decide +kernel

theorem mixed_compiler_accepted : admittedB mixed = true := synthesis_of_strong mixed_strong

theorem mixed_language_exact (R : RT 3) (w : List (RT 3)) :
    w ∈ ((compiled mixed).dfa R).accepts ↔ Gen mixed w R :=
  compiled_from_strong mixed_strong R w
/-- The existing regularity predicate accepts this hierarchy, but no exact
finite automaton exists. The new compiler therefore cannot admit it. -/
theorem nonregular_rejected : admittedB RegularLanguageObstacle.ontology = false := by
  cases h : admittedB RegularLanguageObstacle.ontology
  · rfl
  · exact (RegularLanguageObstacle.language_not_regular
      (admitted_languages_regular h RegularLanguageObstacle.a)).elim

end Tests
end ContextCalculus.SROIQ.StrongRoleCompiler
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.synthesis_of_strong
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.compiled_exact
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.compiled_from_strong
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.model_exists_iff
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.encode_correct
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Tests.mixed_strong
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Tests.mixed_raw_rank_rejected
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Tests.mixed_compiler_accepted
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Tests.mixed_language_exact

#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.admitted_languages_regular
#print axioms ContextCalculus.SROIQ.StrongRoleCompiler.Tests.nonregular_rejected
