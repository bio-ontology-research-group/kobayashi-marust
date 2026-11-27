import ContextCalculus.SROIQ.FiniteAutomatonEncoding
import Mathlib.Computability.EpsilonNFA

/-! Constructive epsilon elimination and determinization for finite role
machines. Epsilon closure uses the proved finite-graph fixed point, with a
bound derived from the actual state cardinality. There is no caller-chosen
fuel. Deterministic states are explicitly enumerated finite subsets. -/
namespace ContextCalculus.SROIQ.FiniteAutomaton
open Proc (RT)
variable {m : Nat} {State : Type} [DecidableEq State]

structure EpsilonFamily (m : Nat) (State : Type) where
  states : List State
  complete : ∀ s, s ∈ states
  start : RT m → Finset State
  step : RT m → State → Option (RT m) → Finset State
  final : RT m → Finset State

def EpsilonFamily.enfa (M : EpsilonFamily m State) (R : RT m) : εNFA (RT m) State where
  start := M.start R
  step s a := M.step R s a
  accept := M.final R

def EpsilonFamily.close (M : EpsilonFamily m State) (R : RT m) (A : Finset State) : Finset State :=
  letI : Fintype State := Fintype.ofList M.states M.complete
  Proc.closeF (fun s => M.step R s none) A

theorem EpsilonFamily.close_correct (M : EpsilonFamily m State) (R : RT m) (A : Finset State) :
    (↑(M.close R A) : Set State) = (M.enfa R).εClosure (↑A) := by
  letI : Fintype State := Fintype.ofList M.states M.complete
  ext y
  change y ∈ Proc.closeF (fun s => M.step R s none) A ↔ _
  rw [Proc.mem_closeF]
  constructor
  · rintro ⟨x,hx,hp⟩
    induction hp with
    | refl => exact .base x hx
    | tail _ he ih => exact εNFA.εClosure.step _ _ he ih
  · intro h
    induction h with
    | base x hx => exact ⟨x,hx,.refl⟩
    | step x y he hx ih =>
      obtain ⟨z,hz,hp⟩ := ih
      exact ⟨z,hz,hp.tail he⟩

def EpsilonFamily.next (M : EpsilonFamily m State) (R : RT m)
    (A : Finset State) (letter : RT m) : Finset State :=
  A.biUnion fun s => M.close R (M.step R s (some letter))

theorem EpsilonFamily.next_correct (M : EpsilonFamily m State) (R : RT m)
    (A : Finset State) (letter : RT m) :
    (↑(M.next R A letter) : Set State) = (M.enfa R).stepSet (↑A) letter := by
  ext y
  simp only [next,Finset.mem_coe,Finset.mem_biUnion,εNFA.mem_stepSet_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  exact Set.ext_iff.1 (M.close_correct R (M.step R s (some letter))) y

/-- Every finite subset has a representative in this executable powerset list. -/
def EpsilonFamily.subsets (M : EpsilonFamily m State) : List (Finset State) :=
  M.states.dedup.sublists.map List.toFinset

theorem EpsilonFamily.subsets_complete (M : EpsilonFamily m State) (A : Finset State) :
    A ∈ M.subsets := by
  apply List.mem_map.2
  refine ⟨M.states.dedup.filter (fun s => s ∈ A), ?_, ?_⟩
  · exact List.mem_sublists.2 List.filter_sublist
  · ext s
    simp only [List.mem_toFinset,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨M.complete s,h⟩⟩

/-- Fully computed DFA, ready for the generic chain encoder. -/
def EpsilonFamily.compile (M : EpsilonFamily m State) : Family m (Finset State) where
  states := M.subsets
  complete := M.subsets_complete
  start R := M.close R (M.start R)
  step := M.next
  final R A := decide ((A ∩ M.final R).Nonempty)

theorem EpsilonFamily.eval_correct (M : EpsilonFamily m State) (R : RT m)
    (w : List (RT m)) (A : Finset State) :
    (↑((M.compile.dfa R).evalFrom A w) : Set State) = (M.enfa R).toNFA.evalFrom (↑A) w := by
  induction w generalizing A with
  | nil => rfl
  | cons letter w ih =>
    rw [DFA.evalFrom_cons,NFA.evalFrom_cons]
    change (↑((M.compile.dfa R).evalFrom (M.next R A letter) w) : Set State) = _
    rw [ih,M.next_correct]
    rfl

/-- Exact language preservation includes every epsilon path, including the
empty word. Powerset construction introduces no model-language approximation. -/
theorem EpsilonFamily.compile_exact (M : EpsilonFamily m State) (R : RT m)
    (w : List (RT m)) : w ∈ (M.compile.dfa R).accepts ↔ w ∈ (M.enfa R).accepts := by
  rw [DFA.mem_accepts]
  change decide (((M.compile.dfa R).evalFrom (M.close R (M.start R)) w ∩ M.final R).Nonempty) = true ↔ _
  rw [decide_eq_true_eq]
  change (∃ s, s ∈ (M.compile.dfa R).evalFrom (M.close R (M.start R)) w ∩ M.final R) ↔ _
  simp only [Finset.mem_inter]
  have he := M.eval_correct R w (M.close R (M.start R))
  rw [M.close_correct] at he
  change (↑((M.compile.dfa R).evalFrom (M.close R (M.start R)) w) : Set State) = (M.enfa R).eval w at he
  constructor
  · rintro ⟨s,hs,hf⟩
    exact ⟨s,hf,Set.ext_iff.1 he s |>.1 hs⟩
  · rintro ⟨s,hf,hs⟩
    exact ⟨s,Set.ext_iff.1 he s |>.2 hs,hf⟩

/-- Role-language certificates compose directly with the chain encoder. -/
theorem EpsilonFamily.exact_of_language (M : EpsilonFamily m State)
    {n : Nat} (O : SRIQ.Ontology (Fin n) (Fin m))
    (h : ∀ q ∈ universals O, ∀ w, w ∈ (M.enfa q.2.1).accepts ↔ Gen O w q.2.1) :
    Exact O M.compile := by
  intro q hq w
  exact (M.compile_exact q.2.1 w).trans (h q hq w)
end ContextCalculus.SROIQ.FiniteAutomaton
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.close_correct
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.subsets_complete
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.compile_exact
#print axioms ContextCalculus.SROIQ.FiniteAutomaton.EpsilonFamily.exact_of_language
