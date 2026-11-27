import ContextCalculus.OWL.Datatypes.StringRefinementCells
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Init.Data.Char.Ordinal

/-! # Finite-length counting foundations

Exact weighted counting for finite-alphabet lexers, with an array-backed dynamic
program. The full Unicode scalar alphabet is `Fin Char.numCodePoints`, mapped
bijectively by `Char.ofOrdinal`; no ASCII restriction is made. Connecting a finite
lexer to all six concrete string predicates remains a separate obligation.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

open scoped BigOperators

section Counting
variable {A C S : Type} [Fintype A] [Fintype C] [DecidableEq C]

def run (step : S → A → S) (s : S) {n : Nat} (word : Fin n → A) : S :=
  (List.ofFn word).foldl step s

def concreteCount (step : S → A → S) (accept : S → Bool) (n : Nat) (s : S) : Nat :=
  (Finset.univ.filter fun word : Fin n → A => accept (run step s word) = true).card

theorem concreteCount_sum (step : S → A → S) (accept : S → Bool) (n : Nat) (s : S) :
    concreteCount step accept n s =
      ∑ word : Fin n → A, if accept (run step s word) then 1 else 0 := by
  simp only [concreteCount, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem concreteCount_zero (step : S → A → S) (accept : S → Bool) (s : S) :
    concreteCount step accept 0 s = if accept s then 1 else 0 := by
  rw [concreteCount_sum]
  simp [run]

theorem concreteCount_succ (step : S → A → S) (accept : S → Bool) (n : Nat) (s : S) :
    concreteCount step accept (n + 1) s = ∑ a, concreteCount step accept n (step s a) := by
  simp only [concreteCount_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp
    (fun word => if accept (run step s word) then 1 else 0), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro word _
  simp [run, Fin.consEquiv, List.ofFn_succ]

/-- Multiplicity of each alphabet class, computed from the concrete alphabet. -/
def weight (classify : A → C) (c : C) : Nat := Fintype.card {a // classify a = c}

theorem sum_weight (classify : A → C) (f : C → Nat) :
    (∑ a, f (classify a)) = ∑ c, weight classify c * f c := by
  rw [← Fintype.sum_fiberwise' classify f]
  simp [weight]

def weightedCount (weights : C → Nat) (step : S → C → S) (accept : S → Bool) :
    Nat → S → Nat
  | 0, s => if accept s then 1 else 0
  | n + 1, s => ∑ c, weights c * weightedCount weights step accept n (step s c)

/-- Grouping characters by class preserves exact counts, with no assumptions
about which classes are inhabited. Their multiplicities are derived, not supplied. -/
theorem weightedCount_correct (classify : A → C) (step : S → C → S)
    (accept : S → Bool) (n : Nat) (s : S) :
    weightedCount (weight classify) step accept n s =
      concreteCount (fun s a => step s (classify a)) accept n s := by
  induction n generalizing s with
  | zero => exact (concreteCount_zero ..).symm
  | succ n ih =>
    rw [concreteCount_succ, weightedCount]
    simp_rw [ih]
    exact (sum_weight classify _).symm

/-- Materialize each preceding layer once. Evaluation uses `m * |C|` transitions
per length, rather than recursively enumerating all words. -/
def weightedDP {m : Nat} (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) : Nat → Fin m → Nat
  | 0 => fun s => if accept s then 1 else 0
  | n + 1 =>
    let previous := weightedDP weights step accept n
    let values := Array.ofFn (fun s : Fin m => ∑ c, weights c * previous (step s c))
    fun s => values[s.val]'(by simp [values])

omit [DecidableEq C] in
theorem weightedDP_correct {m : Nat} (weights : C → Nat) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (n : Nat) (s : Fin m) :
    weightedDP weights step accept n s = weightedCount weights step accept n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [weightedDP, weightedCount, ih]

theorem weightedDP_concrete {m : Nat} (classify : A → C) (step : Fin m → C → Fin m)
    (accept : Fin m → Bool) (n : Nat) (s : Fin m) :
    weightedDP (weight classify) step accept n s =
      concreteCount (fun s a => step s (classify a)) accept n s := by
  rw [weightedDP_correct, weightedCount_correct]

end Counting

/-- All 1,112,064 Unicode scalar values, excluding surrogates exactly. -/
abbrev Unicode := Fin Char.numCodePoints

def unicodeEquiv : Unicode ≃ Char where
  toFun := Char.ofOrdinal
  invFun := Char.ordinal
  left_inv _ := Char.ordinal_ofOrdinal
  right_inv _ := Char.ofOrdinal_ordinal

theorem unicode_complete (c : Char) : ∃ u : Unicode, Char.ofOrdinal u = c :=
  ⟨c.ordinal, Char.ofOrdinal_ordinal⟩

/-- Reference enumeration only: the optimized lexer must match these strings. -/
def encodeWord {n : Nat} (word : Fin n → Unicode) : String :=
  String.ofList (List.ofFn fun i => Char.ofOrdinal (word i))

theorem encodeWord_length {n : Nat} (word : Fin n → Unicode) :
    (encodeWord word).length = n := by simp [encodeWord]

theorem encodeWord_injective (n : Nat) : Function.Injective (encodeWord (n := n)) := by
  intro a b h
  have hlist := String.ofList_injective h
  have hfn := List.ofFn_injective hlist
  funext i
  exact Char.ofOrdinal_injective (congrFun hfn i)

theorem encodeWord_surjective_length (s : String) :
    ∃ word : Fin s.length → Unicode, encodeWord word = s := by
  refine ⟨fun i => (s.toList[i.val]'(by simp)).ordinal, ?_⟩
  simp only [encodeWord, Char.ofOrdinal_ordinal]
  change String.ofList (List.ofFn (fun i : Fin s.toList.length => s.toList[i.val])) = s
  rw [List.ofFn_getElem, String.ofList_toList]

def stringsOfLength (n : Nat) : Finset String :=
  Finset.univ.map ⟨encodeWord, encodeWord_injective n⟩

theorem mem_stringsOfLength {s : String} {n : Nat} :
    s ∈ stringsOfLength n ↔ s.length = n := by
  constructor
  · intro h
    obtain ⟨word, _, rfl⟩ := Finset.mem_map.1 h
    exact encodeWord_length word
  · intro h
    obtain ⟨word, hw⟩ := encodeWord_surjective_length s
    subst n
    exact Finset.mem_map.2 ⟨word, Finset.mem_univ _, hw⟩

/-- Exact finite reference cell at a fixed character length. This definition
enumerates `1,112,064 ^ n` words and is not a production counting algorithm. -/
def fixedCell (n : Nat) (accept : (Fin 6 → Bool) → Bool) : Finset String :=
  (stringsOfLength n).filter fun s => xmlString s && accept (signature s.toList)

theorem mem_fixedCell {s : String} {n : Nat} {accept : (Fin 6 → Bool) → Bool} :
    s ∈ fixedCell n accept ↔
      s.length = n ∧ xmlString s = true ∧ accept (signature s.toList) = true := by
  simp [fixedCell, mem_stringsOfLength]

/-- Literal removal subtracts the number of distinct matching points, not the
number of literal spellings or all points indiscriminately. -/
theorem fixedCell_remove_card (n : Nat) (accept : (Fin 6 → Bool) → Bool)
    (points : List String) :
    (fixedCell n accept \ points.toFinset).card =
      (fixedCell n accept).card -
        (points.toFinset.filter fun s => s.length == n && xmlString s &&
          accept (signature s.toList)).card := by
  rw [Finset.card_sdiff]
  congr 1
  congr 1
  ext s
  simp [mem_fixedCell, and_assoc]

/-- No finite alphabet or realizability premise is needed for the actual Unicode
string cell: it is exactly the finite reference set minus the literal points. -/
theorem fixedCell_remove_encard (n : Nat) (accept : (Fin 6 → Bool) → Bool)
    (points : List String) :
    {s : String | s.length = n ∧ xmlString s = true ∧
      accept (signature s.toList) = true ∧ s ∉ points}.encard =
      ((fixedCell n accept \ points.toFinset).card : ENat) := by
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext s
  simp [mem_fixedCell, and_assoc]


/-- Cumulative layers of the proved nested chain at a fixed length. Level zero
is every XML-valid string; level seven is empty. -/
def cumulative (n level : Nat) : Finset String :=
  (stringsOfLength n).filter fun s => xmlString s && decide (level ≤ (profile s.toList).val)

theorem cumulative_mono (n : Nat) {a b : Nat} (h : a ≤ b) :
    cumulative n b ⊆ cumulative n a := by
  intro s hs
  simp only [cumulative, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
  exact ⟨hs.1, hs.2.1, le_trans h hs.2.2⟩

theorem cumulative_kind (n : Nat) (i : Fin 6) :
    cumulative n (i.val + 1) =
      (stringsOfLength n).filter (fun s => xmlString s && signature s.toList i) := by
  ext s
  simp [cumulative, signature_profile, mask]

theorem cumulative_seven (n : Nat) : cumulative n 7 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro s hs
  simp only [cumulative, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hs
  have := (profile s.toList).isLt
  omega

/-- Each exact profile is the difference between adjacent cumulative layers. -/
theorem fixedCell_layer (n : Nat) (level : Fin 7) :
    fixedCell n (fun m => decide (m = mask level)) =
      cumulative n level.val \ cumulative n (level.val + 1) := by
  ext s
  simp only [mem_fixedCell, signature_profile, decide_eq_true_eq,
    mask_injective.eq_iff, Finset.mem_sdiff, cumulative, Finset.mem_filter,
    mem_stringsOfLength, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hxml, hprof⟩
    refine ⟨⟨hlen, hxml, ?_⟩, ?_⟩
    · rw [hprof]
    · rw [hprof]; omega
  · rintro ⟨⟨hlen, hxml, hlo⟩, hhi⟩
    refine ⟨hlen, hxml, Fin.ext ?_⟩
    have hbound : ¬ level.val + 1 ≤ (profile s.toList).val :=
      fun h => hhi ⟨hlen, hxml, h⟩
    omega

/-- The practical reduction: count seven cumulative languages independently.
No product of the six lexical automata is required. -/
theorem fixedCell_layer_card (n : Nat) (level : Fin 7) :
    (fixedCell n (fun m => decide (m = mask level))).card =
      (cumulative n level.val).card - (cumulative n (level.val + 1)).card := by
  rw [fixedCell_layer, Finset.card_sdiff_of_subset (cumulative_mono n (by omega))]


end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.weightedDP_concrete
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.unicode_complete

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.fixedCell_remove_encard
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.fixedCell_remove_card

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.fixedCell_layer_card
