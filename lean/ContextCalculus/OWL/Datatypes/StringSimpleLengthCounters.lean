import ContextCalculus.OWL.Datatypes.StringLengthCounters

/-! # Closed counts for the remaining cumulative string languages -/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length

open UnicodeCounts

theorem allChars_count (pred : Char → Bool) (n : Nat) :
    ((stringsOfLength n).filter fun s => s.toList.all pred).card = alphabetCount pred ^ n := by
  rw [← encoded_filter_card]
  have he : (Finset.univ.filter fun word : Fin n → Unicode =>
      (encodeWord word).toList.all pred) =
      Fintype.piFinset (fun _ : Fin n => Finset.univ.filter fun u : Unicode => pred (Char.ofOrdinal u)) := by
    ext word
    simp [encodeWord, List.all_eq_true, List.mem_ofFn]
  rw [he, Fintype.card_piFinset_const]
  rfl

def headTail (head rest : Char → Bool) : List Char → Bool
  | [] => false
  | c :: cs => head c && cs.all rest

theorem headTail_count (head rest : Char → Bool) (n : Nat) :
    ((stringsOfLength (n + 1)).filter fun s => headTail head rest s.toList).card =
      alphabetCount head * alphabetCount rest ^ n := by
  rw [← encoded_filter_card]
  let alphabets := fun i : Fin (n + 1) => Finset.univ.filter fun u : Unicode =>
    if i = 0 then head (Char.ofOrdinal u) else rest (Char.ofOrdinal u)
  have he : (Finset.univ.filter fun word : Fin (n + 1) → Unicode =>
      headTail head rest (encodeWord word).toList) = Fintype.piFinset alphabets := by
    ext word
    simp [encodeWord, headTail, List.ofFn_succ, alphabets, Fin.forall_fin_succ,
      List.all_eq_true, List.mem_ofFn]
  rw [he, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [alphabets, alphabetCount]

theorem xml_length_count (n : Nat) :
    ((stringsOfLength n).filter fun s => xmlString s).card = 1112033 ^ n := by
  change ((stringsOfLength n).filter fun s => s.toList.all isXMLChar).card = _
  rw [allChars_count, xml_count]

theorem normalized_length_count (n : Nat) :
    ((stringsOfLength n).filter fun s => xmlString s && isNormalizedX s.toList).card =
      1112030 ^ n := by
  have he (s : String) : (xmlString s && isNormalizedX s.toList) =
      s.toList.all normalizedXML := by
    apply Bool.eq_iff_iff.2
    simp [xmlString, isNormalizedX, List.all_eq_true, normalizedXML, forall_and]
  simp_rw [he]
  rw [allChars_count, normalized_count]

theorem nmtoken_xml (cs : List Char) (h : isNmtokenX cs = true) : cs.all isXMLChar = true := by
  simp only [isNmtokenX, Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.2 fun c hc => name_xml c (h.2 c hc)

theorem name_xml_list (cs : List Char) (h : isNameX cs = true) : cs.all isXMLChar = true :=
  nmtoken_xml cs (name_nmtoken h)

theorem ncname_xml_list (cs : List Char) (h : isNCNameX cs = true) : cs.all isXMLChar = true :=
  name_xml_list cs (ncname_name h)

theorem xml_conj_redundant {pred : List Char → Bool}
    (h : ∀ cs, pred cs = true → cs.all isXMLChar = true) (s : String) :
    (xmlString s && pred s.toList) = pred s.toList := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true]
  exact ⟨And.right, fun hp => ⟨h s.toList hp, hp⟩⟩

theorem nmtoken_length_count (n : Nat) :
    ((stringsOfLength (n + 1)).filter fun s => xmlString s && isNmtokenX s.toList).card =
      971633 ^ (n + 1) := by
  simp_rw [xml_conj_redundant nmtoken_xml]
  have he : (stringsOfLength (n + 1)).filter (fun s => isNmtokenX s.toList) =
      (stringsOfLength (n + 1)).filter (fun s => s.toList.all isNameCharX) := by
    apply Finset.filter_congr
    intro s hs
    have hl := mem_stringsOfLength.1 hs
    have hne : s.toList ≠ [] := by intro h; have := congrArg List.length h; simp [hl] at this
    simp [isNmtokenX, hne]
  rw [he, allChars_count, name_count]

theorem name_length_count (n : Nat) :
    ((stringsOfLength (n + 1)).filter fun s => xmlString s && isNameX s.toList).card =
      971506 * 971633 ^ n := by
  simp_rw [xml_conj_redundant name_xml_list]
  change ((stringsOfLength (n + 1)).filter fun s => headTail isNameStartX isNameCharX s.toList).card = _
  rw [headTail_count, start_count, name_count]

theorem ncname_headTail (cs : List Char) : isNCNameX cs =
    headTail (fun c => isNameStartX c && c != ':') (fun c => isNameCharX c && c != ':') cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    apply Bool.eq_iff_iff.2
    simp [isNCNameX, isNameX, headTail, List.all_eq_true, forall_and, and_assoc,
      and_left_comm, and_comm] <;> aesop

theorem ncname_length_count (n : Nat) :
    ((stringsOfLength (n + 1)).filter fun s => xmlString s && isNCNameX s.toList).card =
      971505 * 971632 ^ n := by
  simp_rw [xml_conj_redundant ncname_xml_list, ncname_headTail]
  rw [headTail_count, ncstart_count, ncname_count]


end ContextCalculus.OWL.Datatypes.StringRefinement.Length

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.xml_length_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.normalized_length_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.nmtoken_length_count
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.name_length_count

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.ncname_length_count
