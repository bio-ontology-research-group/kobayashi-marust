import ContextCalculus.OWL.Datatypes.StringRefinementLength
import Mathlib.Order.Interval.Finset.Nat

/-! # Unicode alphabet cardinalities by disjoint intervals

The interval certificates count full Unicode predicates symbolically, without
enumerating a million characters or weakening the predicates to ASCII.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts

def intervals : List (Nat × Nat) → Finset Nat
  | [] => ∅
  | p :: ps => Finset.Ico p.1 p.2 ∪ intervals ps

theorem mem_intervals (ps : List (Nat × Nat)) (n : Nat) :
    n ∈ intervals ps ↔ ∃ p ∈ ps, p.1 ≤ n ∧ n < p.2 := by
  induction ps with
  | nil => simp [intervals]
  | cons p ps ih => simp [intervals, ih, and_assoc]

theorem intervals_card {ps : List (Nat × Nat)}
    (hs : ps.Pairwise fun p q => p.2 ≤ q.1) :
    (intervals ps).card = (ps.map fun p => p.2 - p.1).sum := by
  induction ps with
  | nil => simp [intervals]
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hs
    have hd : Disjoint (Finset.Ico p.1 p.2) (intervals ps) := by
      apply Finset.disjoint_left.2
      intro n hn hm
      obtain ⟨q, hq, hlo, _⟩ := (mem_intervals ps n).1 hm
      have hbound := hhead q hq
      have hhi := (Finset.mem_Ico.1 hn).2
      omega
    simp [intervals, Finset.card_union_of_disjoint hd, ih htail]

def alphabetCount (pred : Char → Bool) : Nat :=
  (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)).card

theorem alphabetCount_intervals (pred : Char → Bool) (ps : List (Nat × Nat))
    (hs : ps.Pairwise fun p q => p.2 ≤ q.1)
    (hb : ∀ p ∈ ps, p.2 ≤ Char.numCodePoints)
    (hp : ∀ u : Unicode, pred (Char.ofOrdinal u) = true ↔ u.val ∈ intervals ps) :
    alphabetCount pred = (ps.map fun p => p.2 - p.1).sum := by
  have he : (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)).image Fin.val =
      intervals ps := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hp u).1 hu
    · intro hn
      obtain ⟨p, hpm, _, hnhi⟩ := (mem_intervals ps n).1 hn
      have hlt : n < Char.numCodePoints := lt_of_lt_of_le hnhi (hb p hpm)
      exact ⟨⟨n, hlt⟩, (hp ⟨n, hlt⟩).2 hn, rfl⟩
  rw [← intervals_card hs, ← he, Finset.card_image_of_injective _ Fin.val_injective]
  rfl

theorem ordinal_codepoint (u : Unicode) :
    (Char.ofOrdinal u).toNat = if u.val < 0xD800 then u.val else u.val + 2048 := by
  unfold Char.ofOrdinal
  have hlt := u.isLt
  split <;> simp [Char.toNat, Char.numSurrogates] <;>
    simp only [Char.numCodePoints] at hlt <;> omega

def xmlIntervals : List (Nat × Nat) :=
  [(9, 11), (13, 14), (32, 0xF7FE), (0xF800, Char.numCodePoints)]

theorem xml_intervals (u : Unicode) :
    isXMLChar (Char.ofOrdinal u) = true ↔ u.val ∈ intervals xmlIntervals := by
  have hlt := u.isLt
  simp only [isXMLChar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, ordinal_codepoint]
  simp only [intervals, xmlIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  split_ifs <;> omega

theorem xml_count : alphabetCount isXMLChar = 1112033 := by
  rw [alphabetCount_intervals isXMLChar xmlIntervals (by decide +kernel)
    (by simp [xmlIntervals, Char.numCodePoints]) xml_intervals]
  decide +kernel

theorem char_eq_code (c d : Char) : c = d ↔ c.toNat = d.toNat := Char.toNat_inj.symm

@[local simp] theorem code_tab : '\t'.toNat = 9 := rfl
@[local simp] theorem code_lf : '\n'.toNat = 10 := rfl
@[local simp] theorem code_cr : '\r'.toNat = 13 := rfl
@[local simp] theorem code_colon : ':'.toNat = 58 := rfl
@[local simp] theorem code_under : '_'.toNat = 95 := rfl
@[local simp] theorem code_lowerA : 'a'.toNat = 97 := rfl
@[local simp] theorem code_lowerZ : 'z'.toNat = 122 := rfl
@[local simp] theorem code_upperA : 'A'.toNat = 65 := rfl
@[local simp] theorem code_upperZ : 'Z'.toNat = 90 := rfl
@[local simp] theorem code_dash : '-'.toNat = 45 := rfl
@[local simp] theorem code_dot : '.'.toNat = 46 := rfl
@[local simp] theorem code_zero : '0'.toNat = 48 := rfl
@[local simp] theorem code_nine : '9'.toNat = 57 := rfl

def normalizedXML (c : Char) : Bool :=
  isXMLChar c && (c != '\t' && c != '\n' && c != '\r')

def normalizedIntervals : List (Nat × Nat) :=
  [(32, 0xF7FE), (0xF800, Char.numCodePoints)]

theorem normalized_intervals (u : Unicode) :
    normalizedXML (Char.ofOrdinal u) = true ↔ u.val ∈ intervals normalizedIntervals := by
  have hlt := u.isLt
  simp only [normalizedXML, Bool.and_eq_true, bne_iff_ne, ne_eq, char_eq_code,
    xml_intervals, ordinal_codepoint]
  simp only [intervals, xmlIntervals, normalizedIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  norm_num
  split_ifs <;> omega

theorem normalized_count : alphabetCount normalizedXML = 1112030 := by
  rw [alphabetCount_intervals normalizedXML normalizedIntervals (by decide +kernel)
    (by simp [normalizedIntervals, Char.numCodePoints]) normalized_intervals]
  decide +kernel

def startIntervals : List (Nat × Nat) :=
  [(58, 59), (65, 91), (95, 96), (97, 123), (0xC0, 0xD7), (0xD8, 0xF7),
    (0xF8, 0x300), (0x370, 0x37E), (0x37F, 0x2000), (0x200C, 0x200E),
    (0x2070, 0x2190), (0x2C00, 0x2FF0), (0x3001, 0xD800),
    (0xF100, 0xF5D0), (0xF5F0, 0xF7FE), (0xF800, 0xEF800)]

theorem start_intervals (u : Unicode) :
    isNameStartX (Char.ofOrdinal u) = true ↔ u.val ∈ intervals startIntervals := by
  have hlt := u.isLt
  simp only [isNameStartX, Parse.isAlphaC, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, char_eq_code, Char.le_def, UInt32.le_iff_toNat_le,
    Char.toNat_val, ordinal_codepoint]
  simp only [intervals, startIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  norm_num
  split_ifs <;> omega

theorem start_count : alphabetCount isNameStartX = 971506 := by
  rw [alphabetCount_intervals isNameStartX startIntervals (by decide +kernel)
    (by simp [startIntervals, Char.numCodePoints]) start_intervals]
  decide +kernel

def nameIntervals : List (Nat × Nat) :=
  [(45, 47), (48, 59), (65, 91), (95, 96), (97, 123), (0xB7, 0xB8),
    (0xC0, 0xD7), (0xD8, 0xF7), (0xF8, 0x37E), (0x37F, 0x2000),
    (0x200C, 0x200E), (0x203F, 0x2041), (0x2070, 0x2190),
    (0x2C00, 0x2FF0), (0x3001, 0xD800),
    (0xF100, 0xF5D0), (0xF5F0, 0xF7FE), (0xF800, 0xEF800)]

theorem name_intervals (u : Unicode) :
    isNameCharX (Char.ofOrdinal u) = true ↔ u.val ∈ intervals nameIntervals := by
  have hlt := u.isLt
  simp only [isNameCharX, Parse.isDigitC, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, start_intervals, char_eq_code, Char.le_def,
    UInt32.le_iff_toNat_le, Char.toNat_val, ordinal_codepoint]
  simp only [intervals, startIntervals, nameIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  norm_num
  split_ifs <;> omega

theorem name_count : alphabetCount isNameCharX = 971633 := by
  rw [alphabetCount_intervals isNameCharX nameIntervals (by decide +kernel)
    (by simp [nameIntervals, Char.numCodePoints]) name_intervals]
  decide +kernel


theorem ofOrdinal_eq (u : Unicode) (c : Char) : Char.ofOrdinal u = c ↔ u = c.ordinal := by
  constructor
  · intro h; simpa using congrArg Char.ordinal h
  · rintro rfl; exact Char.ofOrdinal_ordinal

theorem alphabetCount_excluding (pred : Char → Bool) (c : Char) (hc : pred c = true) :
    alphabetCount (fun d => pred d && d != c) = alphabetCount pred - 1 := by
  have he : (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u) && Char.ofOrdinal u != c) =
      (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)).erase c.ordinal := by
    ext u
    simp [ofOrdinal_eq, and_comm]
  unfold alphabetCount
  rw [he, Finset.card_erase_of_mem (by simp [hc])]

theorem alphabetCount_not (pred : Char → Bool) :
    alphabetCount (fun c => !pred c) = Char.numCodePoints - alphabetCount pred := by
  have he : (Finset.univ.filter fun u : Unicode => !pred (Char.ofOrdinal u)) =
      Finset.univ \ (Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)) := by
    ext u; simp
  unfold alphabetCount
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Unicode]

theorem normalized_nonspace_count :
    alphabetCount (fun c => normalizedXML c && c != ' ') = 1112029 := by
  rw [alphabetCount_excluding normalizedXML ' ' (by decide +kernel), normalized_count]

theorem ncstart_count : alphabetCount (fun c => isNameStartX c && c != ':') = 971505 := by
  rw [alphabetCount_excluding isNameStartX ':' (by decide +kernel), start_count]

theorem ncname_count : alphabetCount (fun c => isNameCharX c && c != ':') = 971632 := by
  rw [alphabetCount_excluding isNameCharX ':' (by decide +kernel), name_count]

/-- All name characters are XML characters, including the supplementary range. -/
theorem name_xml (c : Char) (hc : isNameCharX c = true) : isXMLChar c = true := by
  obtain ⟨u, rfl⟩ := unicode_complete c
  rw [name_intervals] at hc
  rw [xml_intervals]
  simp only [intervals, nameIntervals, xmlIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  have hu := u.isLt
  simp only [Char.numCodePoints] at hu
  omega


def alphaIntervals : List (Nat × Nat) := [(65, 91), (97, 123)]
def digitIntervals : List (Nat × Nat) := [(48, 58)]

theorem alpha_intervals (u : Unicode) :
    Parse.isAlphaC (Char.ofOrdinal u) = true ↔ u.val ∈ intervals alphaIntervals := by
  have hlt := u.isLt
  simp only [Parse.isAlphaC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val, ordinal_codepoint]
  simp only [intervals, alphaIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  norm_num
  split_ifs <;> omega

theorem digit_intervals (u : Unicode) :
    Parse.isDigitC (Char.ofOrdinal u) = true ↔ u.val ∈ intervals digitIntervals := by
  have hlt := u.isLt
  simp only [Parse.isDigitC, Bool.and_eq_true, decide_eq_true_eq,
    Char.le_def, UInt32.le_iff_toNat_le, Char.toNat_val, ordinal_codepoint]
  simp only [intervals, digitIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false, Char.numCodePoints] at *
  norm_num
  split_ifs <;> omega

theorem alpha_count : alphabetCount Parse.isAlphaC = 52 := by
  rw [alphabetCount_intervals Parse.isAlphaC alphaIntervals (by decide +kernel)
    (by simp [alphaIntervals, Char.numCodePoints]) alpha_intervals]
  decide +kernel

theorem digit_count : alphabetCount Parse.isDigitC = 10 := by
  rw [alphabetCount_intervals Parse.isDigitC digitIntervals (by decide +kernel)
    (by simp [digitIntervals, Char.numCodePoints]) digit_intervals]
  decide +kernel

theorem alpha_not_digit (c : Char) (ha : Parse.isAlphaC c = true) : Parse.isDigitC c = false := by
  apply Bool.eq_false_iff.2
  intro hd
  obtain ⟨u, rfl⟩ := unicode_complete c
  rw [alpha_intervals] at ha
  rw [digit_intervals] at hd
  simp only [intervals, alphaIntervals, digitIntervals, Finset.mem_union, Finset.mem_Ico,
    Finset.notMem_empty, or_false] at *
  omega

theorem alphabet_singleton (c : Char) : alphabetCount (fun d => d == c) = 1 := by
  simp only [alphabetCount, beq_iff_eq, ofOrdinal_eq]
  have he : (Finset.univ.filter fun u : Unicode => u = c.ordinal) = {c.ordinal} := by
    ext u; simp
  rw [he]
  simp

theorem weight_unicode {C : Type} [DecidableEq C] (classify : Char → C) (c : C) :
    weight (fun u : Unicode => classify (Char.ofOrdinal u)) c =
      alphabetCount (fun d => classify d == c) := by
  simp [weight, Fintype.card_subtype, alphabetCount]

theorem weight_total {A C : Type} [Fintype A] [Fintype C] [DecidableEq C] (classify : A → C) :
    ∑ c, weight classify c = Fintype.card A := by
  simpa using (sum_weight classify (fun _ => 1)).symm


end ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.xml_count

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.normalized_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.start_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.name_count

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.normalized_nonspace_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.ncstart_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.ncname_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.name_xml

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.alpha_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.UnicodeCounts.digit_count
