import ContextCalculus.OWL.Datatypes.WeightedArrayDP
import ContextCalculus.OWL.Datatypes.StringTokenScanner
import ContextCalculus.OWL.Datatypes.StringLanguageScanner
import ContextCalculus.OWL.Datatypes.StringUnicodeCounts
import Mathlib.Algebra.BigOperators.Fin

/-! # Executable exact string-length counters

Character multiplicities are proved constants for the full Unicode alphabet.
The token and language counters use only four and nineteen states respectively.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

open UnicodeCounts

theorem token_class_zero (c : Char) : (Token.xmlClassify c == 0) = !normalizedXML c := by
  by_cases hx : isXMLChar c = true
  · by_cases hn : Token.normalizedChar c = true
    · simp [Token.xmlClassify, Token.classify, hx, hn, normalizedXML, ← Token.normalizedChar.eq_def]
      split_ifs <;> decide +kernel
    · simp [Token.xmlClassify, Token.classify, hx, hn, normalizedXML, ← Token.normalizedChar.eq_def]
  · simp [Token.xmlClassify, hx, normalizedXML]

theorem token_class_one (c : Char) : (Token.xmlClassify c == 1) = (c == ' ') := by
  by_cases hs : c = ' '
  · subst c; decide +kernel
  · by_cases hx : isXMLChar c = true <;> by_cases hn : Token.normalizedChar c = true <;>
      simp [Token.xmlClassify, Token.classify, hx, hn, hs]

theorem token_class_two (c : Char) :
    (Token.xmlClassify c == 2) = (normalizedXML c && c != ' ') := by
  by_cases hs : c = ' '
  · subst c; decide +kernel
  · by_cases hx : isXMLChar c = true <;> by_cases hn : Token.normalizedChar c = true <;>
      simp [Token.xmlClassify, Token.classify, hx, hn, hs, normalizedXML, ← Token.normalizedChar.eq_def]

def tokenWeights : Fin 3 → Nat := ![34, 1, 1112029]

theorem token_weights : weight (fun u : Unicode => Token.xmlClassify (Char.ofOrdinal u)) =
    tokenWeights := by
  funext i
  fin_cases i
  · change weight (fun u : Unicode => Token.xmlClassify (Char.ofOrdinal u)) 0 = 34
    rw [weight_unicode, funext token_class_zero, alphabetCount_not, normalized_count]
    rfl
  · change weight (fun u : Unicode => Token.xmlClassify (Char.ofOrdinal u)) 1 = 1
    rw [weight_unicode, funext token_class_one, alphabet_singleton]
  · change weight (fun u : Unicode => Token.xmlClassify (Char.ofOrdinal u)) 2 = 1112029
    rw [weight_unicode, funext token_class_two, normalized_nonspace_count]

theorem language_class_zero (c : Char) : (Language.classify c == 0) = Parse.isAlphaC c := by
  by_cases ha : Parse.isAlphaC c = true
  · simp [Language.classify, ha]
  · simp [Language.classify, ha]
    split_ifs <;> decide +kernel

theorem language_class_one (c : Char) : (Language.classify c == 1) = Parse.isDigitC c := by
  by_cases ha : Parse.isAlphaC c = true
  · simp [Language.classify, ha, alpha_not_digit c ha]
  · by_cases hn : Parse.isDigitC c = true
    · simp [Language.classify, ha, hn]
    · simp [Language.classify, ha, hn]
      split_ifs <;> decide +kernel

theorem language_class_two (c : Char) : (Language.classify c == 2) = (c == '-') := by
  by_cases hd : c = '-'
  · subst c; decide +kernel
  · by_cases ha : Parse.isAlphaC c = true <;> by_cases hn : Parse.isDigitC c = true <;>
      simp [Language.classify, ha, hn, hd]

def languageWeights : Fin 4 → Nat := ![52, 10, 1, 1112001]

theorem language_weights : weight (fun u : Unicode => Language.classify (Char.ofOrdinal u)) =
    languageWeights := by
  let cls := fun u : Unicode => Language.classify (Char.ofOrdinal u)
  have h0 : weight cls 0 = 52 := by rw [weight_unicode, funext language_class_zero, alpha_count]
  have h1 : weight cls 1 = 10 := by rw [weight_unicode, funext language_class_one, digit_count]
  have h2 : weight cls 2 = 1 := by rw [weight_unicode, funext language_class_two, alphabet_singleton]
  have ht := weight_total cls
  rw [Fin.sum_univ_four, h0, h1, h2] at ht
  simp only [Fintype.card_fin, Char.numCodePoints] at ht
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change weight cls 3 = 1112001
    omega

def tokenCount (n : Nat) : Nat := weightedDP tokenWeights Token.step Token.accept n 0
def languageCount (n : Nat) : Nat := weightedDP languageWeights Language.step Language.accept n 0

theorem encoded_filter_card (pred : String → Bool) (n : Nat) :
    (Finset.univ.filter fun word : Fin n → Unicode => pred (encodeWord word)).card =
      ((stringsOfLength n).filter fun s => pred s).card := by
  rw [stringsOfLength, Finset.filter_map, Finset.card_map]
  rfl

theorem foldl_unicode {S : Type} (step : S → Char → S) (s : S) {n : Nat}
    (word : Fin n → Unicode) :
    (List.ofFn fun i => Char.ofOrdinal (word i)).foldl step s =
      (List.ofFn word).foldl (fun state u => step state (Char.ofOrdinal u)) s := by
  have hmap : (List.ofFn fun i => Char.ofOrdinal (word i)) = (List.ofFn word).map Char.ofOrdinal := by
    simpa only [Function.comp_def] using (List.map_ofFn (f := word) (g := Char.ofOrdinal)).symm
  rw [hmap, List.foldl_map]


theorem tokenCount_correct (n : Nat) : tokenCount n =
    ((stringsOfLength n).filter fun s => xmlString s && isTokenX s.toList).card := by
  unfold tokenCount
  rw [← token_weights, weightedDP_concrete]
  unfold concreteCount run
  rw [← encoded_filter_card]
  congr 1
  apply Finset.filter_congr
  intro word _
  simp only [encodeWord, xmlString, String.toList_ofList]
  rw [← Token.xml_token_correct, foldl_unicode]

theorem language_xml (cs : List Char) (h : Parse.isLanguageTag cs = true) : cs.all isXMLChar = true := by
  have hn := name_nmtoken (ncname_name (language_ncname h))
  simp only [isNmtokenX, Bool.and_eq_true, List.all_eq_true] at hn
  exact List.all_eq_true.2 fun c hc => name_xml c (hn.2 c hc)

theorem languageCount_correct (n : Nat) : languageCount n =
    ((stringsOfLength n).filter fun s => xmlString s && Parse.isLanguageTag s.toList).card := by
  unfold languageCount
  rw [← language_weights, weightedDP_concrete]
  unfold concreteCount run
  rw [← encoded_filter_card]
  congr 1
  apply Finset.filter_congr
  intro word _
  simp only [encodeWord, xmlString, String.toList_ofList, Bool.and_eq_true]
  have he := Language.language_correct (List.ofFn fun i => Char.ofOrdinal (word i))
  rw [foldl_unicode] at he
  rw [he]
  exact ⟨fun h => ⟨language_xml _ h, h⟩, fun h => h.2⟩

end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.token_weights
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.language_weights
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.tokenCount_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.languageCount_correct
