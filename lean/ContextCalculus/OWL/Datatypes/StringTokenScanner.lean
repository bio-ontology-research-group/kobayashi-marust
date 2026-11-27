import ContextCalculus.OWL.Datatypes.StringRefinementLength

/-! # Concrete token scanner

Four states recognize the existing normalized, trimmed, single-space token
predicate. Characters are classified by the actual Unicode/XML tests.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length.Token

def normalizedChar (c : Char) : Bool := c != '\t' && c != '\n' && c != '\r'

@[simp] theorem normalized_nil : isNormalizedX [] = true := rfl
@[simp] theorem normalized_cons (c : Char) (cs : List Char) :
    isNormalizedX (c :: cs) = (normalizedChar c && isNormalizedX cs) := rfl
@[simp] theorem some_ne_space (c : Char) :
    (some c != some ' ') = (c != ' ') := rfl
@[simp] theorem none_ne_space : ((none : Option Char) != some ' ') = true := rfl

/-- Invalid normalized character, space, or normalized non-space. -/
def classify (c : Char) : Fin 3 :=
  if !normalizedChar c then 0 else if c == ' ' then 1 else 2

/-- Empty, last non-space, last space, invalid. -/
def step (state : Fin 4) (letter : Fin 3) : Fin 4 :=
  if state == 3 || letter == 0 then 3
  else if letter == 1 then (if state == 1 then 2 else 3)
  else 1

def accept (state : Fin 4) : Bool := state == 0 || state == 1

def tailOK (cs : List Char) : Bool :=
  isNormalizedX cs && cs.getLast? != some ' ' &&
    !(cs.zip cs.tail).any fun (a, b) => a == ' ' && b == ' '

/-- Meaning of an already read prefix, expressed on the unread suffix. -/
def continuation (state : Fin 4) (cs : List Char) : Bool :=
  match state.val with
  | 0 => tailOK cs && cs.head? != some ' '
  | 1 => tailOK cs
  | 2 => !cs.isEmpty && tailOK cs && cs.head? != some ' '
  | _ => false

theorem continuation_zero (cs : List Char) : continuation 0 cs = isTokenX cs := by
  simp only [continuation, tailOK, isTokenX]
  ac_rfl

theorem continuation_nil (state : Fin 4) : continuation state [] = accept state := by
  fin_cases state <;> decide +kernel

theorem continuation_cons (state : Fin 4) (c : Char) (cs : List Char) :
    continuation state (c :: cs) = continuation (step state (classify c)) cs := by
  by_cases hn : normalizedChar c = true
  · by_cases hs : c = ' '
    · subst c
      fin_cases state <;> cases cs <;>
        simp +decide [continuation, step, classify, normalizedChar, tailOK,
          List.getLast?_cons, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm] <;> rfl
    · have hc : (c == ' ') = false := by simp [hs]
      fin_cases state <;> cases cs <;>
        simp [continuation, step, classify, hn, hc, tailOK, List.getLast?_cons, hs, Bool.and_assoc,
          Bool.and_left_comm, Bool.and_comm]
  · have hn' : normalizedChar c = false := Bool.eq_false_iff.2 hn
    fin_cases state <;> cases cs <;>
      simp [continuation, step, classify, hn', tailOK]

theorem scan_correct (state : Fin 4) (cs : List Char) :
    accept (cs.foldl (fun s c => step s (classify c)) state) = continuation state cs := by
  induction cs generalizing state with
  | nil => exact (continuation_nil state).symm
  | cons c cs ih => rw [List.foldl_cons, ih, continuation_cons]

theorem token_correct (cs : List Char) :
    accept (cs.foldl (fun s c => step s (classify c)) 0) = isTokenX cs := by
  rw [scan_correct, continuation_zero]

/-- Reject characters outside the XML value space as well. -/
def xmlClassify (c : Char) : Fin 3 := if isXMLChar c then classify c else 0

theorem xml_scan_correct (state : Fin 4) (cs : List Char) :
    accept (cs.foldl (fun s c => step s (xmlClassify c)) state) =
      (cs.all isXMLChar && continuation state cs) := by
  induction cs generalizing state with
  | nil => simp [continuation_nil]
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    by_cases hc : isXMLChar c = true
    · simp [xmlClassify, hc, continuation_cons]
    · have hf : isXMLChar c = false := Bool.eq_false_iff.2 hc
      simp [xmlClassify, hf, step, continuation]

theorem xml_token_correct (cs : List Char) :
    accept (cs.foldl (fun s c => step s (xmlClassify c)) 0) =
      (cs.all isXMLChar && isTokenX cs) := by
  rw [xml_scan_correct, continuation_zero]


end ContextCalculus.OWL.Datatypes.StringRefinement.Length.Token

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Token.token_correct

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Token.xml_token_correct
