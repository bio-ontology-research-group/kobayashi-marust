import ContextCalculus.OWL.Datatypes.Map
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi

/-! # Exact membership profiles of refined untagged strings

The five refined string kinds and `xsd:language` form a nested chain under
the existing lexical semantics. This module proves the finite membership
partition and infinite witness families used by the production cell oracle.
-/

namespace ContextCalculus.OWL.Datatypes

theorem xmlString_rep (n : Nat) : xmlString (String.ofList (List.replicate n 'a')) = true := by
  unfold xmlString
  rw [String.toList_ofList, List.all_replicate]
  split_ifs <;> decide

theorem rep_inj : Function.Injective fun n : Nat => String.ofList (List.replicate n 'a') := by
  intro n n' h
  have := congrArg List.length (String.ofList_injective h)
  simpa using this

/-- `a-a-…-a` with `n + 1` letters: a language tag. -/
def langW (n : Nat) : List Char := List.intercalate ['-'] (List.replicate (n + 1) ['a'])

theorem langW_chars (n : Nat) : ∀ c ∈ langW n, c = 'a' ∨ c = '-' := by
  induction n with
  | zero => simp [langW]
  | succ n ih =>
    intro c hc
    have : langW (n + 1) = ['a', '-'] ++ langW n := by
      simp [langW, List.replicate_succ, List.intercalate_cons_cons]
    rw [this] at hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ih c h

theorem langW_split (n : Nat) : (langW n).splitOn '-' = List.replicate (n + 1) ['a'] :=
  List.splitOn_intercalate '-' (by simp) (by simp)

theorem langW_tag (n : Nat) : Parse.isLanguageTag (langW n) = true := by
  unfold Parse.isLanguageTag
  rw [langW_split, List.replicate_succ]
  simp [Parse.isAlphaC]

theorem langW_inj : Function.Injective langW := by
  intro n n' h
  have := congrArg (·.splitOn '-') h
  simp only [langW_split] at this
  simpa using congrArg List.length this

theorem digits_not_tag (n : Nat) : Parse.isLanguageTag (List.replicate n '1') = false := by
  unfold Parse.isLanguageTag
  rw [List.splitOn_eq_singleton (by simp)]
  cases n <;> simp [List.replicate_succ, Parse.isAlphaC]

theorem xmlString_langW (n : Nat) : xmlString (String.ofList (langW n)) = true := by
  unfold xmlString
  rw [String.toList_ofList, List.all_eq_true]
  intro c hc
  rcases langW_chars n c hc with rfl | rfl <;> decide

theorem xmlString_digits (n : Nat) : xmlString (String.ofList (List.replicate n '1')) = true := by
  unfold xmlString
  rw [String.toList_ofList, List.all_replicate]
  split_ifs <;> decide

theorem digits_inj : Function.Injective fun n : Nat => String.ofList (List.replicate n '1') := by
  intro n n' h
  have := congrArg List.length (String.ofList_injective h)
  simpa using this

end ContextCalculus.OWL.Datatypes

namespace ContextCalculus.OWL.Datatypes.StringRefinement

theorem nameStart_nameChar {c : Char} (h : isNameStartX c = true) : isNameCharX c = true := by
  simp [isNameCharX, h]

theorem nameChar_not_space {c : Char} (h : isNameCharX c = true) : c ≠ ' ' := by
  rintro rfl
  simp +decide at h

theorem nameChar_normalized {c : Char} (h : isNameCharX c = true) :
    (c != '\t' && c != '\n' && c != '\r') = true := by
  have ht : c ≠ '\t' := by rintro rfl; simp +decide at h
  have hn : c ≠ '\n' := by rintro rfl; simp +decide at h
  have hr : c ≠ '\r' := by rintro rfl; simp +decide at h
  simp [ht, hn, hr]

theorem name_nmtoken {cs : List Char} (h : isNameX cs = true) : isNmtokenX cs = true := by
  cases cs with
  | nil => simp [isNameX] at h
  | cons c cs =>
    simp only [isNameX, Bool.and_eq_true] at h
    simp [isNmtokenX, nameStart_nameChar h.1, h.2]

theorem ncname_name {cs : List Char} (h : isNCNameX cs = true) : isNameX cs = true :=
  (Bool.and_eq_true_iff.1 h).1

theorem token_normalized {cs : List Char} (h : isTokenX cs = true) : isNormalizedX cs = true := by
  simp only [isTokenX, Bool.and_eq_true] at h
  exact h.1.1.1

theorem token_of_normalized_no_space {cs : List Char}
    (hnorm : isNormalizedX cs = true) (hspace : ' ' ∉ cs) : isTokenX cs = true := by
  have hhead : cs.head? ≠ some ' ' := fun he => hspace (List.mem_of_head? he)
  have hlast : cs.getLast? ≠ some ' ' := fun he => hspace (List.mem_of_getLast? he)
  have hpairs : (cs.zip cs.tail).any (fun p => p.1 == ' ' && p.2 == ' ') = false := by
    apply Bool.eq_false_iff.2
    intro ha
    obtain ⟨⟨a, b⟩, hab, he⟩ := List.any_eq_true.1 ha
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact hspace (he.1 ▸ (List.of_mem_zip hab).1)
  simp [isTokenX, hnorm, hhead, hlast, hpairs]

theorem chars_token {cs : List Char} (h : ∀ c ∈ cs, isNameCharX c = true) : isTokenX cs = true :=
  token_of_normalized_no_space
    (List.all_eq_true.2 fun c hc => nameChar_normalized (h c hc))
    (fun hc => nameChar_not_space (h _ hc) rfl)

theorem nmtoken_token {cs : List Char} (h : isNmtokenX cs = true) : isTokenX cs = true := by
  simp only [isNmtokenX, Bool.and_eq_true, List.all_eq_true] at h
  exact chars_token h.2

private theorem alpha_start {c : Char} (h : Parse.isAlphaC c = true) : isNameStartX c = true := by
  simp [isNameStartX, h]

private theorem alnum_nameChar {c : Char}
    (h : (Parse.isAlphaC c || Parse.isDigitC c) = true) : isNameCharX c = true := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact nameStart_nameChar (alpha_start h)
  · simp [isNameCharX, h]

private theorem alnum_not_colon {c : Char}
    (h : (Parse.isAlphaC c || Parse.isDigitC c) = true) : c ≠ ':' := by
  rintro rfl
  simp +decide at h

private theorem all_intercalate {P : Char → Prop} {groups : List (List Char)}
    (hsep : P '-') (hgroups : ∀ group ∈ groups, ∀ c ∈ group, P c) :
    ∀ c ∈ List.intercalate ['-'] groups, P c := by
  induction groups with
  | nil => simp
  | cons group groups ih =>
    cases groups with
    | nil => simpa using hgroups group (by simp)
    | cons next groups =>
      rw [List.intercalate_cons_cons]
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (h | rfl) | h
      · exact hgroups group (by simp) c h
      · exact hsep
      · exact ih (fun g hg => hgroups g (List.mem_cons_of_mem _ hg)) c h

theorem language_ncname {cs : List Char} (h : Parse.isLanguageTag cs = true) :
    isNCNameX cs = true := by
  unfold Parse.isLanguageTag at h
  cases hs : cs.splitOn '-' with
  | nil => simp [hs] at h
  | cons first rest =>
    simp only [hs, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    have hchars : ∀ group ∈ first :: rest, ∀ c ∈ group,
        (Parse.isAlphaC c || Parse.isDigitC c) = true := by
      intro group hg c hc
      rcases List.mem_cons.1 hg with rfl | hg
      · simp [h.1.2 c hc]
      · exact (h.2 group hg).2 c hc
    have heq : List.intercalate ['-'] (first :: rest) = cs := by
      rw [← hs]
      exact List.intercalate_splitOn '-'
    have hgood : ∀ c ∈ cs, isNameCharX c = true ∧ c ≠ ':' := by
      rw [← heq]
      exact all_intercalate (by decide) fun group hg c hc =>
        ⟨alnum_nameChar (hchars group hg c hc), alnum_not_colon (hchars group hg c hc)⟩
    have hname : isNameX cs = true := by
      cases first with
      | nil => simp at h
      | cons c first =>
        have hc : isNameStartX c = true := alpha_start (h.1.2 c (by simp))
        cases rest with
        | nil =>
          simp only [List.intercalate_singleton] at heq
          subst cs
          exact Bool.and_eq_true_iff.2 ⟨hc, List.all_eq_true.2 fun x hx =>
            (hgood x (List.mem_cons_of_mem _ hx)).1⟩
        | cons next rest =>
          rw [List.intercalate_cons_cons] at heq
          subst cs
          exact Bool.and_eq_true_iff.2 ⟨hc, List.all_eq_true.2 fun x hx =>
            (hgood x (List.mem_cons_of_mem _ hx)).1⟩
    have hcolon : cs.contains ':' = false := by
      apply Bool.eq_false_iff.2
      intro hc
      exact (hgood ':' (List.contains_iff_mem.1 hc)).2 rfl
    exact Bool.and_eq_true_iff.2 ⟨hname, by rw [hcolon]; rfl⟩

/-- Broadest first: normalizedString, token, NMTOKEN, Name, NCName, language. -/
def signature (cs : List Char) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => isNormalizedX cs
  | 1 => isTokenX cs
  | 2 => isNmtokenX cs
  | 3 => isNameX cs
  | 4 => isNCNameX cs
  | _ => Parse.isLanguageTag cs

/-- The seven realizable membership masks. -/
def mask (level : Fin 7) (i : Fin 6) : Bool := decide (i.val < level.val)

def profile (cs : List Char) : Fin 7 :=
  if Parse.isLanguageTag cs = true then 6
  else if isNCNameX cs = true then 5
  else if isNameX cs = true then 4
  else if isNmtokenX cs = true then 3
  else if isTokenX cs = true then 2
  else if isNormalizedX cs = true then 1
  else 0

/-- No lexical membership pattern outside these seven masks can occur. -/
theorem signature_profile (cs : List Char) : signature cs = mask (profile cs) := by
  have h5 := @language_ncname cs
  have h4 := @ncname_name cs
  have h3 := @name_nmtoken cs
  have h2 := @nmtoken_token cs
  have h1 := @token_normalized cs
  unfold profile
  split_ifs <;> funext i <;> fin_cases i <;> simp_all [signature, mask]

theorem mask_injective : Function.Injective mask := by
  decide +kernel

/-- Each prefix gives one of the first six cells; language has its own family. -/
def initialChar (level : Fin 6) : Char :=
  match level.val with
  | 0 => '\t'
  | 1 => ' '
  | 2 => '!'
  | 3 => '1'
  | 4 => ':'
  | _ => '_'

def witness (level : Fin 7) (n : Nat) : List Char :=
  if h : level.val < 6 then initialChar ⟨level.val, h⟩ :: List.replicate n 'a'
  else langW n

private theorem normalized_prefix (c : Char) (n : Nat) :
    isNormalizedX (c :: List.replicate n 'a') = (c != '\t' && c != '\n' && c != '\r') := by
  simp +decide [isNormalizedX, List.all_replicate]

private theorem name_prefix (c : Char) (n : Nat) :
    isNameX (c :: List.replicate n 'a') = isNameStartX c := by
  simp +decide [isNameX, List.all_replicate]

private theorem nmtoken_prefix (c : Char) (n : Nat) :
    isNmtokenX (c :: List.replicate n 'a') = isNameCharX c := by
  simp +decide [isNmtokenX, List.all_replicate]

private theorem ncname_prefix (c : Char) (n : Nat) :
    isNCNameX (c :: List.replicate n 'a') = (isNameStartX c && c != ':') := by
  by_cases h : c = ':'
  · subst c; simp +decide [isNCNameX, name_prefix]
  · simp +decide [isNCNameX, name_prefix, h, Ne.symm h]

private theorem language_prefix_false (c : Char) (n : Nat)
    (h1 : c ≠ '-') (h2 : Parse.isAlphaC c = false) :
    Parse.isLanguageTag (c :: List.replicate n 'a') = false := by
  have hs : (c :: List.replicate n 'a').splitOn '-' = [c :: List.replicate n 'a'] :=
    List.splitOn_eq_singleton (by simp [Ne.symm h1])
  simp [Parse.isLanguageTag, hs, h2]


private theorem token_bang (n : Nat) : isTokenX ('!' :: List.replicate n 'a') = true :=
  token_of_normalized_no_space (by simp +decide [normalized_prefix]) (by simp)

private theorem token_space_false (n : Nat) : isTokenX (' ' :: List.replicate n 'a') = false := by
  simp [isTokenX]

/-- Explicit witnesses have exactly the intended membership pattern. -/
theorem witness_profile (level : Fin 7) (n : Nat) : profile (witness level n) = level := by
  fin_cases level
  all_goals simp only [witness]
  all_goals simp only [show (0 < 6) from by decide, show (1 < 6) from by decide,
    show (2 < 6) from by decide, show (3 < 6) from by decide, show (4 < 6) from by decide,
    show (5 < 6) from by decide, show ¬(6 < 6) from by decide, dite_true, dite_false,
    initialChar]
  · have hnorm : isNormalizedX ('\t' :: List.replicate n 'a') = false := by
      simp +decide [normalized_prefix]
    have ht := @token_normalized ('\t' :: List.replicate n 'a')
    have hm := @nmtoken_token ('\t' :: List.replicate n 'a')
    have hn := @name_nmtoken ('\t' :: List.replicate n 'a')
    have hc := @ncname_name ('\t' :: List.replicate n 'a')
    have hl := @language_ncname ('\t' :: List.replicate n 'a')
    simp_all [profile]
  · have ht := token_space_false n
    have hm := @nmtoken_token (' ' :: List.replicate n 'a')
    have hn := @name_nmtoken (' ' :: List.replicate n 'a')
    have hc := @ncname_name (' ' :: List.replicate n 'a')
    have hl := @language_ncname (' ' :: List.replicate n 'a')
    simp_all +decide [profile, normalized_prefix]
  · have ht := token_bang n
    have hm : isNmtokenX ('!' :: List.replicate n 'a') = false := by
      simp +decide [nmtoken_prefix]
    have hn := @name_nmtoken ('!' :: List.replicate n 'a')
    have hc := @ncname_name ('!' :: List.replicate n 'a')
    have hl := @language_ncname ('!' :: List.replicate n 'a')
    simp_all [profile]
  · have hn : isNameX ('1' :: List.replicate n 'a') = false := by
      simp +decide [name_prefix]
    have hc := @ncname_name ('1' :: List.replicate n 'a')
    have hl := @language_ncname ('1' :: List.replicate n 'a')
    simp_all +decide [profile, nmtoken_prefix]
  · have hc : isNCNameX (':' :: List.replicate n 'a') = false := by
      simp +decide [ncname_prefix]
    have hl := @language_ncname (':' :: List.replicate n 'a')
    simp_all +decide [profile, name_prefix]
  · have hl := language_prefix_false '_' n (by decide) (by decide)
    simp_all +decide [profile, ncname_prefix]
  · simp [profile, langW_tag]


theorem witness_xml (level : Fin 7) (n : Nat) :
    xmlString (String.ofList (witness level n)) = true := by
  unfold witness
  split_ifs with h
  · have hc : isXMLChar (initialChar ⟨level.val, h⟩) = true := by
      generalize hx : (⟨level.val, h⟩ : Fin 6) = i
      fin_cases i <;> decide +kernel
    simp only [xmlString, String.toList_ofList, List.all_cons]
    rw [hc]
    simpa [xmlString] using xmlString_rep n
  · exact xmlString_langW n

theorem witness_injective (level : Fin 7) : Function.Injective (witness level) := by
  intro n m h
  unfold witness at h
  split_ifs at h with hl
  · have := congrArg List.length h
    simpa using this
  · exact langW_inj h

/-- The indexed kinds are the actual datatype-map kinds, not abstract predicates. -/
def kindAt (i : Fin 6) : Kind :=
  match i.val with
  | 0 => .normalizedString
  | 1 => .token
  | 2 => .nmToken
  | 3 => .name
  | 4 => .ncName
  | _ => .language

theorem signature_kindSem (s : String) (i : Fin 6) :
    kindSem (kindAt i) (.str s none) ↔ xmlString s = true ∧ signature s.toList i = true := by
  fin_cases i <;> simp [kindAt, kindSem, strSem, signature]


end ContextCalculus.OWL.Datatypes.StringRefinement

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.language_ncname
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.signature_profile
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.mask_injective
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.witness_profile
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.witness_xml
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.witness_injective
#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.signature_kindSem
