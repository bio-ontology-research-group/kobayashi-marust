import ContextCalculus.OWL.Datatypes.StringSimpleLengthCounters

/-! # Executable cardinality of every refined string profile at every length -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

def cumulativeCount : Nat → Nat → Nat
  | 0, n => 1112033 ^ n
  | 1, n => 1112030 ^ n
  | 2, n => tokenCount n
  | 3, n => if n = 0 then 0 else 971633 ^ n
  | 4, n => if n = 0 then 0 else 971506 * 971633 ^ (n - 1)
  | 5, n => if n = 0 then 0 else 971505 * 971632 ^ (n - 1)
  | 6, n => languageCount n
  | _, _ => 0

theorem stringsOfLength_zero : stringsOfLength 0 = {""} := by
  ext s
  simp [mem_stringsOfLength, ← String.length_toList, List.length_eq_zero_iff,
    String.toList_eq_nil_iff]

theorem cumulativeCount_correct (level : Fin 8) (n : Nat) :
    cumulativeCount level.val n = (cumulative n level.val).card := by
  fin_cases level
  · simpa [cumulativeCount, cumulative] using (xml_length_count n).symm
  · have he := cumulative_kind n (0 : Fin 6)
    norm_num [signature] at he
    change 1112030 ^ n = (cumulative n 1).card
    rw [he]
    simpa using (normalized_length_count n).symm
  · have he := cumulative_kind n (1 : Fin 6)
    norm_num [signature] at he
    change tokenCount n = (cumulative n 2).card
    rw [he]
    simpa using tokenCount_correct n
  · have he := cumulative_kind n (2 : Fin 6)
    norm_num [signature] at he
    change (if n = 0 then 0 else 971633 ^ n) = (cumulative n 3).card
    rw [he]
    cases n with
    | zero => simp [stringsOfLength_zero, Finset.filter_singleton, xmlString, isNmtokenX]
    | succ n => simpa using (nmtoken_length_count n).symm
  · have he := cumulative_kind n (3 : Fin 6)
    norm_num [signature] at he
    change (if n = 0 then 0 else 971506 * 971633 ^ (n - 1)) = (cumulative n 4).card
    rw [he]
    cases n with
    | zero => simp [stringsOfLength_zero, Finset.filter_singleton, xmlString, isNameX]
    | succ n => simpa using (name_length_count n).symm
  · have he := cumulative_kind n (4 : Fin 6)
    norm_num [signature] at he
    change (if n = 0 then 0 else 971505 * 971632 ^ (n - 1)) = (cumulative n 5).card
    rw [he]
    cases n with
    | zero => simp [stringsOfLength_zero, Finset.filter_singleton, xmlString, isNCNameX, isNameX]
    | succ n => simpa using (ncname_length_count n).symm
  · have he := cumulative_kind n (5 : Fin 6)
    norm_num [signature] at he
    change languageCount n = (cumulative n 6).card
    rw [he]
    simpa using languageCount_correct n
  · simp [cumulativeCount, cumulative_seven]

/-- Exact cardinality, with no Unicode or word enumeration in this executable. -/
def profileCount (level : Fin 7) (n : Nat) : Nat :=
  cumulativeCount level.val n - cumulativeCount (level.val + 1) n

theorem profileCount_correct (level : Fin 7) (n : Nat) :
    profileCount level n = (fixedCell n (fun m => decide (m = mask level))).card := by
  rw [fixedCell_layer_card]
  unfold profileCount
  rw [cumulativeCount_correct ⟨level.val, by omega⟩,
    cumulativeCount_correct ⟨level.val + 1, by omega⟩]

theorem length_zero_controls :
    (List.finRange 7).map (fun level => profileCount level 0) = [0, 0, 1, 0, 0, 0, 0] := by
  decide +kernel

theorem length_one_controls :
    (List.finRange 7).map (fun level => profileCount level 1) =
      [3, 1, 140396, 127, 1, 971453, 52] := by
  decide +kernel

end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.profileCount_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.length_one_controls
