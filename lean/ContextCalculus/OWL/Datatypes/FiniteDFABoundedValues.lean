import ContextCalculus.OWL.Datatypes.FiniteDFAStringValues

/-! Exact bounded word/value counts when the caller proves a syntactic length
bound. The bound is not an exploration budget: all accepted words must fit. -/
namespace ContextCalculus.OWL.Datatypes.FiniteDFA
open StringRefinement.Length
open scoped BigOperators

private theorem bounded_encard {A S : Type} [Fintype A] [DecidableEq A]
    (M : DFA A S) [DecidablePred (fun q => q ∈ M.accept)]
    (bound : Nat) (hb : ∀ w ∈ M.accepts, w.length ≤ bound) (excluded : List (List A)) :
    ((M.accepts : Set (List A)) \ {w | w ∈ excluded}).encard =
      ((∑ n ∈ Finset.range (bound+1), fixedCount M n) - removedCount M excluded : Nat) := by
  have he : ((M.accepts : Set (List A)) \ {w | w ∈ excluded}) =
      (↑(prefixWords M (bound+1) \ excluded.toFinset) : Set (List A)) := by
    apply Set.ext
    intro w
    change (w ∈ M.accepts ∧ w ∉ excluded) ↔ w ∈ prefixWords M (bound+1) \ excluded.toFinset
    rw [Finset.mem_sdiff,mem_prefixWords,List.mem_toFinset]
    exact ⟨fun h => ⟨⟨h.1,by have := hb w h.1; omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,Set.encard_coe_eq_coe_finsetCard,Finset.card_sdiff,prefixWords_card]
  unfold removedCount
  congr 3
  ext w
  simp only [Finset.mem_inter,List.mem_toFinset,mem_prefixWords,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by have := hb w h.2; omega⟩⟩

namespace Machine
variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def boundedSizeWithout (M : Machine C) (alphabet : List C) (classify : A → C)
    (weights : C → Nat) (bound : Nat) (excluded : List (List A)) : Nat :=
  let table := FiniteTransitionTable.tabulate alphabet M.step
  let accepting := Array.ofFn M.accept
  let step := fun i c => FiniteTransitionTable.lookup alphabet table M.start i c
  let accept := fun i => FiniteTransitionTable.accept accepting i
  let counts := (countWindow weights step accept M.start bound).2.toArray
  (∑ n ∈ Finset.range (bound+1), counts.getD n 0) -
    removedCount (classifiedDFA classify step accept M.start) excluded

theorem boundedSizeWithout_correct (M : Machine C) (alphabet : List C)
    (complete : ∀ c, c ∈ alphabet) (classify : A → C) (weights : C → Nat)
    (hw : weights = weight classify) (bound : Nat)
    (hb : ∀ w : List A, M.test (w.map classify) = true → w.length ≤ bound) (excluded : List (List A)) :
    {w : List A | M.test (w.map classify) = true ∧ w ∉ excluded}.encard =
      (M.boundedSizeWithout alphabet classify weights bound excluded : ENat) := by
  simp only [boundedSizeWithout,FiniteTransitionTable.lookup_tabulate alphabet complete,
    FiniteTransitionTable.accept_tabulate]
  have hs : (∑ n ∈ Finset.range (bound+1),
      ((countWindow weights M.step M.accept M.start bound).2.toArray).getD n 0) =
      ∑ n ∈ Finset.range (bound+1), fixedCount (classifiedDFA classify M.step M.accept M.start) n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [countWindow_get _ _ _ _ _ _ (by have := Finset.mem_range.1 hn; omega),
      weightedFixedCount_correct classify M.step M.accept M.start weights hw]
  rw [hs]
  have hb' : ∀ w ∈ (classifiedDFA classify M.step M.accept M.start).accepts, w.length ≤ bound := by
    intro w h
    apply hb w
    simpa only [classifiedDFA,DFA.accepts,DFA.acceptsFrom,DFA.evalFrom,List.foldl_map,
      Set.mem_setOf_eq,test,run] using h
  simpa only [classifiedDFA,DFA.accepts,DFA.acceptsFrom,DFA.evalFrom,List.foldl_map,
    Set.mem_setOf_eq,test,run,Set.mem_diff] using
    bounded_encard (classifiedDFA classify M.step M.accept M.start) bound hb' excluded

theorem boundedSizeWithout_eq (M : Machine C) (alphabet : List C)
    (complete : ∀ c, c ∈ alphabet) (classify : A → C) (weights : C → Nat)
    (hw : weights = weight classify) (bound : Nat)
    (hb : ∀ w : List A, M.test (w.map classify) = true → w.length ≤ bound) (excluded : List (List A)) :
    some (M.boundedSizeWithout alphabet classify weights bound excluded) =
      M.sizeWithout alphabet classify weights excluded := by
  have h := (M.boundedSizeWithout_correct alphabet complete classify weights hw bound hb excluded).symm.trans
    (M.sizeWithout_correct alphabet complete classify weights hw excluded)
  cases he : M.sizeWithout alphabet classify weights excluded <;> simp_all

def boundedValueSize (M : Machine C) (alphabet : List C) (classify : Char → C)
    (weights : C → Nat) (bound : Nat) (points : List (ValOf ℚ)) : Nat :=
  M.boundedSizeWithout alphabet (fun u : Unicode => classify (Char.ofOrdinal u)) weights bound
    ((stringPoints points).map XSDPattern.stringWord)

theorem boundedValueSize_eq (M : Machine C) (alphabet : List C)
    (complete : ∀ c, c ∈ alphabet) (classify : Char → C) (weights : C → Nat)
    (hw : weights = weight (fun u : Unicode => classify (Char.ofOrdinal u))) (bound : Nat)
    (hb : ∀ s, M.stringTest classify s = true → s.length ≤ bound) (points : List (ValOf ℚ)) :
    some (M.boundedValueSize alphabet classify weights bound points) =
      M.valueSize alphabet classify weights points := by
  apply M.boundedSizeWithout_eq alphabet complete _ weights hw bound
  intro w h
  have hh := hb (XSDPattern.wordString w)
  simp only [stringTest,XSDPattern.wordString,String.toList_ofList,List.map_map,
    Function.comp_def,String.length_ofList,List.length_map] at hh
  exact hh h

end Machine
end ContextCalculus.OWL.Datatypes.FiniteDFA
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.boundedSizeWithout_correct
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.boundedSizeWithout_eq
#print axioms ContextCalculus.OWL.Datatypes.FiniteDFA.Machine.boundedValueSize_eq
