import ContextCalculus.OWL.Datatypes.PatternCharacterPartition
import ContextCalculus.OWL.Datatypes.StringLengthCounters

/-! Ten full-Unicode character classes jointly refine the character predicates
of all seven untagged string kinds. Counts use existing interval theorems, never
Unicode enumeration. Pattern literal points will be split from these classes. -/
set_option maxRecDepth 1024

namespace ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
open Length Length.UnicodeCounts
open scoped BigOperators

/-- Invalid XML; excluded whitespace; space; ordinary normalized; name-only;
digit; hyphen; colon; ASCII letter; other name-start character. -/
def classify (c : Char) : Fin 10 :=
  if !isXMLChar c then 0
  else if !Token.normalizedChar c then 1
  else if c == ' ' then 2
  else if !isNameCharX c then 3
  else if !isNameStartX c then
    if Parse.isDigitC c then 5 else if c == '-' then 6 else 4
  else if c == ':' then 7 else if Parse.isAlphaC c then 8 else 9

def xml (q : Fin 10) : Bool := q.val != 0
def normalized (q : Fin 10) : Bool := decide (2 ≤ q.val)
def nameChar (q : Fin 10) : Bool := decide (4 ≤ q.val)
def nameStart (q : Fin 10) : Bool := decide (7 ≤ q.val)
def alpha (q : Fin 10) : Bool := q.val == 8
def digit (q : Fin 10) : Bool := q.val == 5
def space (q : Fin 10) : Bool := q.val == 2
def dash (q : Fin 10) : Bool := q.val == 6
def colon (q : Fin 10) : Bool := q.val == 7

theorem alpha_start (c : Char) (h : Parse.isAlphaC c = true) : isNameStartX c = true := by
  simp [isNameStartX,h]

theorem digit_name (c : Char) (h : Parse.isDigitC c = true) : isNameCharX c = true := by
  simp [isNameCharX,h]

theorem digit_not_start (c : Char) (h : Parse.isDigitC c = true) : isNameStartX c = false := by
  apply Bool.eq_false_iff.2
  intro hs
  obtain ⟨u,rfl⟩ := unicode_complete c
  rw [digit_intervals] at h
  rw [start_intervals] at hs
  simp only [intervals,digitIntervals,startIntervals,Finset.mem_union,Finset.mem_Ico,
    Finset.notMem_empty,or_false] at h hs
  omega

/-- All nine observables factor through one class, including XML-invalid scalars. -/
theorem classify_correct (c : Char) :
    xml (classify c) = isXMLChar c ∧
    normalized (classify c) = normalizedXML c ∧
    nameChar (classify c) = isNameCharX c ∧
    nameStart (classify c) = isNameStartX c ∧
    alpha (classify c) = Parse.isAlphaC c ∧
    digit (classify c) = Parse.isDigitC c ∧
    space (classify c) = (c == ' ') ∧
    dash (classify c) = (c == '-') ∧
    colon (classify c) = (c == ':') := by
  have hn := @nameStart_nameChar c
  have hx := name_xml c
  have hnorm := @nameChar_normalized c
  have hsp := @nameChar_not_space c
  have ha := alpha_start c
  have hd := digit_name c
  have hds := digit_not_start c
  have had := alpha_not_digit c
  by_cases htab : c = '\t'
  · subst c; decide +kernel
  by_cases hlf : c = '\n'
  · subst c; decide +kernel
  by_cases hcr : c = '\r'
  · subst c; decide +kernel
  by_cases hspace : c = ' '
  · subst c; decide +kernel
  by_cases hdash : c = '-'
  · subst c; decide +kernel
  by_cases hcolon : c = ':'
  · subst c; decide +kernel
  simp only [classify]
  split_ifs <;>
    simp_all [xml,normalized,nameChar,nameStart,alpha,digit,space,dash,colon,
      normalizedXML,Token.normalizedChar]

def weights : Fin 10 → Nat := ![31,3,1,140396,116,10,1,1,52,971453]

/-- Count a Boolean observable by summing whole character-class fibers. -/
theorem observable_count (p : Fin 10 → Bool) :
    alphabetCount (fun c => p (classify c)) =
      ∑ q : Fin 10, if p q then weight (fun u : Unicode => classify (Char.ofOrdinal u)) q else 0 := by
  unfold alphabetCount
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have he := sum_weight (fun u : Unicode => classify (Char.ofOrdinal u)) (fun q => if p q then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero] using he

private theorem sum10 (f : Fin 10 → Nat) :
    (∑ q, f q) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl

private theorem weights_of_observables (w : Fin 10 → Nat)
    (hx : 1112033 = ∑ q, if xml q then w q else 0)
    (hn : 1112030 = ∑ q, if normalized q then w q else 0)
    (hc : 971633 = ∑ q, if nameChar q then w q else 0)
    (hs : 971506 = ∑ q, if nameStart q then w q else 0)
    (ha : 52 = ∑ q, if alpha q then w q else 0)
    (hd : 10 = ∑ q, if digit q then w q else 0)
    (hp : 1 = ∑ q, if space q then w q else 0)
    (hh : 1 = ∑ q, if dash q then w q else 0)
    (ho : 1 = ∑ q, if colon q then w q else 0)
    (ht : ∑ q, w q = 1112064) : weights = w := by
  rw [sum10] at hx hn hc hs ha hd hp hh ho ht
  norm_num [xml,normalized,nameChar,nameStart,alpha,digit,space,dash,colon] at hx hn hc hs ha hd hp hh ho ht
  funext q
  fin_cases q
  · change 31 = w 0
    omega
  · change 3 = w 1
    omega
  · change 1 = w 2
    omega
  · change 140396 = w 3
    omega
  · change 116 = w 4
    omega
  · change 10 = w 5
    omega
  · change 1 = w 6
    omega
  · change 1 = w 7
    omega
  · change 52 = w 8
    omega
  · change 971453 = w 9
    omega

theorem weights_correct : weights = weight (fun u : Unicode => classify (Char.ofOrdinal u)) := by
  have ht := weight_total (fun u : Unicode => classify (Char.ofOrdinal u))
  have hx := observable_count xml
  have hn := observable_count normalized
  have hc := observable_count nameChar
  have hs := observable_count nameStart
  have ha := observable_count alpha
  have hd := observable_count digit
  have hp := observable_count space
  have hh := observable_count dash
  have ho := observable_count colon
  simp_rw [(classify_correct _).1] at hx
  simp_rw [(classify_correct _).2.1] at hn
  simp_rw [(classify_correct _).2.2.1] at hc
  simp_rw [(classify_correct _).2.2.2.1] at hs
  simp_rw [(classify_correct _).2.2.2.2.1] at ha
  simp_rw [(classify_correct _).2.2.2.2.2.1] at hd
  simp_rw [(classify_correct _).2.2.2.2.2.2.1] at hp
  simp_rw [(classify_correct _).2.2.2.2.2.2.2.1] at hh
  simp_rw [(classify_correct _).2.2.2.2.2.2.2.2] at ho
  rw [xml_count] at hx
  rw [normalized_count] at hn
  rw [name_count] at hc
  rw [start_count] at hs
  rw [alpha_count] at ha
  rw [digit_count] at hd
  rw [alphabet_singleton] at hp hh ho
  exact weights_of_observables _ hx hn hc hs ha hd hp hh ho
    (by simpa only [Fintype.card_fin,Char.numCodePoints] using ht)

end ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.classify_correct
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.CharacterPartition.weights_correct
