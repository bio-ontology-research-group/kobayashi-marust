import ContextCalculus.OWL.Datatypes.StringRefinementLength
import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List

/-! Exact cardinality boundary for concrete finite-state word languages.
No arbitrary proposition-valued regex matcher is given an algorithm here. -/

namespace ContextCalculus.OWL.Datatypes.FiniteDFA

variable {A S : Type} (M : DFA A S)

/-- A nonempty loop reached from the start and from which acceptance is reached. -/
def ProductiveCycle : Prop :=
  ∃ q pre loop suffix, M.eval pre = q ∧ loop ≠ [] ∧
    M.evalFrom q loop = q ∧ M.evalFrom q suffix ∈ M.accept

def repeatWord (word : List A) : Nat → List A
  | 0 => []
  | n + 1 => word ++ repeatWord word n

theorem repeatWord_length (word : List A) (n : Nat) :
    (repeatWord word n).length = n * word.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

theorem eval_repeatWord {q : S} {word : List A} (h : M.evalFrom q word = q) (n : Nat) :
    M.evalFrom q (repeatWord word n) = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatWord, M.evalFrom_of_append, h, ih]

theorem productiveCycle_infinite (h : ProductiveCycle M) : M.accepts.Infinite := by
  obtain ⟨q, pre, loop, suffix, hp, hn, hl, hs⟩ := h
  let f := fun n => pre ++ repeatWord loop n ++ suffix
  have hf : Function.Injective f := by
    intro n m he
    have hlen := congrArg List.length he
    simp only [f, List.length_append, repeatWord_length] at hlen
    exact Nat.mul_right_cancel (List.length_pos_iff.2 hn) (by omega)
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro word ⟨n, rfl⟩
  change M.evalFrom M.start (pre ++ repeatWord loop n ++ suffix) ∈ M.accept
  rw [M.evalFrom_of_append, M.evalFrom_of_append, show M.evalFrom M.start pre = q from hp,
    eval_repeatWord M hl]
  exact hs

theorem productiveCycle_of_long [Fintype S] {word : List A}
    (hw : word ∈ M.accepts) (hn : Fintype.card S ≤ word.length) : ProductiveCycle M := by
  obtain ⟨q, pre, loop, suffix, -, -, hne, hp, hl, hs⟩ :=
    M.evalFrom_split (s := M.start) hn rfl
  exact ⟨q, pre, loop, suffix, hp, hne, hl, hs.symm ▸ hw⟩

theorem length_lt_of_no_cycle [Fintype S] (h : ¬ ProductiveCycle M) {word : List A}
    (hw : word ∈ M.accepts) : word.length < Fintype.card S := by
  by_contra hn
  exact h (productiveCycle_of_long M hw (by omega))

theorem finite_of_no_cycle [Finite A] [Fintype S] (h : ¬ ProductiveCycle M) :
    M.accepts.Finite :=
  (List.finite_length_lt A (Fintype.card S)).subset fun _ hw => length_lt_of_no_cycle M h hw

/-- Infinitude has a genuine reached and productive nonempty-cycle witness. -/
theorem infinite_iff_productiveCycle [Finite A] [Fintype S] :
    M.accepts.Infinite ↔ ProductiveCycle M := by
  constructor
  · intro h
    by_contra hn
    exact h (finite_of_no_cycle M hn)
  · exact productiveCycle_infinite M

/-- Loop deletion bounds an accepted witness of infinitude by twice the state count. -/
theorem bounded_long_witness [Fintype S] {word : List A} (hw : word ∈ M.accepts)
    (hn : Fintype.card S ≤ word.length) :
    ∃ short ∈ M.accepts, Fintype.card S ≤ short.length ∧ short.length < 2 * Fintype.card S := by
  generalize he : word.length = n at hn
  induction n using Nat.strong_induction_on generalizing word with
  | h n ih =>
    by_cases hshort : word.length < 2 * Fintype.card S
    · exact ⟨word, hw, by omega, hshort⟩
    obtain ⟨q, pre, loop, suffix, hx, hpLen, hne, hp, hl, hs⟩ :=
      M.evalFrom_split (s := M.start) (by omega : Fintype.card S ≤ word.length) rfl
    have haccept : pre ++ suffix ∈ M.accepts := by
      change M.evalFrom M.start (pre ++ suffix) ∈ M.accept
      rw [M.evalFrom_of_append, hp, hs]
      exact hw
    have hlength : (pre ++ suffix).length < n := by
      have hpos := List.length_pos_iff.2 hne
      have hlen := congrArg List.length hx
      simp only [List.length_append] at hlen ⊢
      omega
    have hlong : Fintype.card S ≤ (pre ++ suffix).length := by
      have hlen := congrArg List.length hx
      simp only [List.length_append] at hlen ⊢
      omega
    exact ih _ hlength haccept rfl hlong

theorem cycle_iff_bounded_long [Finite A] [Fintype S] :
    ProductiveCycle M ↔ ∃ word ∈ M.accepts,
      Fintype.card S ≤ word.length ∧ word.length < 2 * Fintype.card S := by
  constructor
  · intro h
    have hi := productiveCycle_infinite M h
    have hex : ∃ word ∈ M.accepts, Fintype.card S ≤ word.length := by
      by_contra hn
      push_neg at hn
      exact hi ((List.finite_length_lt A (Fintype.card S)).subset fun word hw => by
        exact hn word hw)
    obtain ⟨word, hw, hn⟩ := hex
    exact bounded_long_witness M hw hn
  · rintro ⟨word, hw, hn, -⟩
    exact productiveCycle_of_long M hw hn

end ContextCalculus.OWL.Datatypes.FiniteDFA

#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.infinite_iff_productiveCycle
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.length_lt_of_no_cycle
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.cycle_iff_bounded_long
