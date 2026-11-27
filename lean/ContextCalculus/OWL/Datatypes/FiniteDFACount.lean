import ContextCalculus.OWL.Datatypes.FiniteDFACardinality

/-! Executable exact word counts for finite DFAs, including finite point removal.
Reference word enumeration is confined to specifications and proofs. -/

namespace ContextCalculus.OWL.Datatypes.FiniteDFA

open scoped BigOperators
open StringRefinement.Length

variable {A S : Type} [Fintype A] [DecidableEq A] (M : DFA A S) [DecidablePred (fun q => q ∈ M.accept)]

def fixedWords (n : Nat) : Finset (List A) :=
  (Finset.univ.filter fun word : Fin n → A => M.eval (List.ofFn word) ∈ M.accept).map
    ⟨List.ofFn, List.ofFn_injective⟩

theorem mem_fixedWords {word : List A} {n : Nat} :
    word ∈ fixedWords M n ↔ word ∈ M.accepts ∧ word.length = n := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 h
    exact ⟨(Finset.mem_filter.1 hf).2, by simp⟩
  · rintro ⟨hw, rfl⟩
    refine Finset.mem_map.2 ⟨fun i : Fin word.length => word[i.val], ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_getElem]
    exact hw

def fixedCount (n : Nat) : Nat :=
  concreteCount M.step (fun q => decide (q ∈ M.accept)) n M.start

theorem fixedWords_card (n : Nat) : (fixedWords M n).card = fixedCount M n := by
  unfold fixedWords fixedCount concreteCount
  rw [Finset.card_map]
  congr 1
  ext word
  simp [DFA.eval, DFA.evalFrom, run]

def prefixWords (bound : Nat) : Finset (List A) :=
  (Finset.range bound).biUnion (fixedWords M)

theorem mem_prefixWords {word : List A} {bound : Nat} :
    word ∈ prefixWords M bound ↔ word ∈ M.accepts ∧ word.length < bound := by
  simp [prefixWords, mem_fixedWords, and_comm, and_left_comm]

theorem prefixWords_card (bound : Nat) :
    (prefixWords M bound).card = ∑ n ∈ Finset.range bound, fixedCount M n := by
  unfold prefixWords
  rw [Finset.card_biUnion]
  · simp_rw [fixedWords_card]
  · intro n hn m hm hne
    apply Finset.disjoint_left.2
    intro word h1 h2
    exact hne (((mem_fixedWords M).1 h1).2.symm.trans ((mem_fixedWords M).1 h2).2)

variable [Fintype S]

def finiteCount : Nat := ∑ n ∈ Finset.range (Fintype.card S), fixedCount M n

theorem accepts_eq_prefix (h : ¬ ProductiveCycle M) :
    (M.accepts : Set (List A)) = (↑(prefixWords M (Fintype.card S)) : Set (List A)) := by
  apply Set.ext
  intro word
  change word ∈ M.accepts ↔ word ∈ prefixWords M (Fintype.card S)
  rw [mem_prefixWords]
  exact ⟨fun hw => ⟨hw, length_lt_of_no_cycle M h hw⟩, And.left⟩

theorem finite_encard (h : ¬ ProductiveCycle M) :
    M.accepts.encard = (finiteCount M : ENat) := by
  rw [accepts_eq_prefix M h, Set.encard_coe_eq_coe_finsetCard, prefixWords_card]
  rfl

/-- A bounded, concrete infinitude test. It examines counts, not a supplied cycle. -/
def infiniteB : Bool := (List.range (Fintype.card S)).any fun i =>
  decide (0 < fixedCount M (Fintype.card S + i))

theorem fixedCount_pos (n : Nat) :
    0 < fixedCount M n ↔ ∃ word ∈ M.accepts, word.length = n := by
  rw [← fixedWords_card, Finset.card_pos]
  simp [Finset.Nonempty, mem_fixedWords]

theorem infiniteB_correct : infiniteB M = true ↔ ProductiveCycle M := by
  rw [cycle_iff_bounded_long]
  simp only [infiniteB, List.any_eq_true, List.mem_range, decide_eq_true_eq, fixedCount_pos]
  constructor
  · rintro ⟨i, hi, word, hw, hn⟩
    exact ⟨word, hw, by omega, by omega⟩
  · rintro ⟨word, hw, hlo, hhi⟩
    exact ⟨word.length - Fintype.card S, by omega, word, hw, by omega⟩

def languageSize : Option Nat := if infiniteB M then none else some (finiteCount M)

theorem languageSize_correct :
    M.accepts.encard = (languageSize M).elim ⊤ (fun n => (n : ENat)) := by
  unfold languageSize
  split_ifs with h
  · simp only [Option.elim_none]
    exact Set.encard_eq_top_iff.2 (productiveCycle_infinite M (infiniteB_correct M |>.1 h))
  · simp only [Option.elim_some]
    exact finite_encard M (fun hc => h ((infiniteB_correct M).2 hc))

def removedCount (excluded : List (List A)) : Nat :=
  (excluded.toFinset.filter fun word => M.eval word ∈ M.accept).card

def languageSizeWithout (excluded : List (List A)) : Option Nat :=
  (languageSize M).map fun n => n - removedCount M excluded

/-- Removing finitely many distinct actual words preserves infinitude and subtracts
only accepted words in the finite case. -/
theorem languageSizeWithout_correct (excluded : List (List A)) :
    ((M.accepts : Set (List A)) \ {word | word ∈ excluded}).encard =
      (languageSizeWithout M excluded).elim ⊤ (fun n => (n : ENat)) := by
  unfold languageSizeWithout languageSize
  split_ifs with h
  · simp only [Option.map_none, Option.elim_none]
    exact Set.encard_eq_top_iff.2
      ((productiveCycle_infinite M ((infiniteB_correct M).1 h)).diff (List.finite_toSet _))
  · have hc : ¬ ProductiveCycle M := fun hc => h ((infiniteB_correct M).2 hc)
    simp only [Option.map_some, Option.elim_some]
    rw [accepts_eq_prefix M hc]
    have he : (↑(prefixWords M (Fintype.card S)) \ {word | word ∈ excluded} : Set (List A)) =
        ↑(prefixWords M (Fintype.card S) \ excluded.toFinset) := by ext word; simp
    calc
      _ = (↑(prefixWords M (Fintype.card S) \ excluded.toFinset) : Set (List A)).encard :=
        congrArg Set.encard he
      _ = _ := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff, prefixWords_card]
        unfold finiteCount removedCount
        congr 3
        ext word
        simp only [Finset.mem_inter, List.mem_toFinset, mem_prefixWords, Finset.mem_filter]
        change (word ∈ excluded ∧ word ∈ M.accepts ∧ word.length < Fintype.card S) ↔
          word ∈ excluded ∧ word ∈ M.accepts
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, length_lt_of_no_cycle M hc h.2⟩⟩

end ContextCalculus.OWL.Datatypes.FiniteDFA

#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.finite_encard
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.infiniteB_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.languageSize_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.languageSizeWithout_correct
