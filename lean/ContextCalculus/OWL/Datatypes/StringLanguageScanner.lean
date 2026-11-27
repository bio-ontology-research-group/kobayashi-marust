import ContextCalculus.OWL.Datatypes.StringRefinementLength

/-! # Concrete bounded-component language-tag scanner

The state retains whether the current component is the first component and its
length from zero through eight. It is connected to the existing split-based
`Parse.isLanguageTag` predicate, not to a replacement language-tag definition.
-/

namespace ContextCalculus.OWL.Datatypes.StringRefinement.Length.Language

def alnum (c : Char) : Bool := Parse.isAlphaC c || Parse.isDigitC c

def groupOK (pred : Char → Bool) (already : Nat) (part : List Char) : Bool :=
  decide (0 < already + part.length ∧ already + part.length ≤ 8) && part.all pred

theorem groupOK_zero (pred : Char → Bool) (part : List Char) :
    groupOK pred 0 part = (!part.isEmpty && decide (part.length ≤ 8) && part.all pred) := by
  cases part <;> simp [groupOK]

def residual (pred : Char → Bool) (already : Nat) (cs : List Char) : Bool :=
  match cs.splitOn '-' with
  | [] => false
  | part :: parts => groupOK pred already part && parts.all (groupOK alnum 0)

theorem residual_initial (cs : List Char) : residual Parse.isAlphaC 0 cs = Parse.isLanguageTag cs := by
  have hg : groupOK alnum 0 = fun q : List Char =>
      !q.isEmpty && decide (q.length ≤ 8) && q.all (fun c => Parse.isAlphaC c || Parse.isDigitC c) := by
    funext q
    exact groupOK_zero alnum q
  unfold residual Parse.isLanguageTag
  rw [hg]
  cases cs.splitOn '-' <;> simp [groupOK_zero, alnum]

theorem residual_overflow (pred : Char → Bool) {already : Nat} (h : 8 < already)
    (cs : List Char) : residual pred already cs = false := by
  unfold residual
  cases cs.splitOn '-' with
  | nil => rfl
  | cons part parts =>
    have hn : ¬ (0 < already + part.length ∧ already + part.length ≤ 8) := by omega
    simp only [groupOK, hn, decide_false, Bool.false_and]

theorem groupOK_cons (pred : Char → Bool) (already : Nat) (c : Char) (cs : List Char) :
    groupOK pred already (c :: cs) = (pred c && groupOK pred (already + 1) cs) := by
  simp [groupOK, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Bool.and_assoc,
    Bool.and_left_comm, Bool.and_comm]

theorem residual_cons_other (pred : Char → Bool) (already : Nat) (c : Char) (cs : List Char)
    (hc : c ≠ '-') :
    residual pred already (c :: cs) = (pred c && residual pred (already + 1) cs) := by
  unfold residual
  rw [List.splitOn_cons_eq_if_modifyHead]
  simp only [beq_eq_false_iff_ne.2 hc, Bool.false_eq_true, if_false]
  cases cs.splitOn '-' <;> simp [groupOK_cons, Bool.and_assoc]

theorem residual_cons_dash (pred : Char → Bool) (already : Nat) (cs : List Char) :
    residual pred already ('-' :: cs) =
      (decide (0 < already ∧ already ≤ 8) && residual alnum 0 cs) := by
  unfold residual
  rw [List.splitOn_cons_eq_if_modifyHead]
  simp only [beq_self_eq_true, if_true]
  cases hs : cs.splitOn '-' with
  | nil =>
    have hne := List.splitOn_ne_nil '-' cs
    exact False.elim (hne hs)
  | cons part parts => simp [groupOK, Bool.and_assoc]

/-- Letter, digit, hyphen, or any other Unicode character. -/
def classify (c : Char) : Fin 4 :=
  if Parse.isAlphaC c then 0 else if Parse.isDigitC c then 1 else if c == '-' then 2 else 3

/-- States 0..8: first component; 9..17: later component; 18: invalid. -/
def step (state : Fin 19) (letter : Fin 4) : Fin 19 :=
  if state.val < 9 then
    if letter == 0 && decide (state.val < 8) then Fin.ofNat 19 (state.val + 1)
    else if letter == 2 && decide (0 < state.val) then 9 else 18
  else if state.val < 18 then
    if (letter == 0 || letter == 1) && decide (state.val < 17) then Fin.ofNat 19 (state.val + 1)
    else if letter == 2 && decide (9 < state.val) then 9 else 18
  else 18

def accept (state : Fin 19) : Bool :=
  decide ((0 < state.val ∧ state.val < 9) ∨ (9 < state.val ∧ state.val < 18))

def continuation (state : Fin 19) (cs : List Char) : Bool :=
  if state.val < 9 then residual Parse.isAlphaC state.val cs
  else if state.val < 18 then residual alnum (state.val - 9) cs
  else false

theorem continuation_nil (state : Fin 19) : continuation state [] = accept state := by
  fin_cases state <;> decide +kernel

@[simp] theorem residual_nine (pred : Char → Bool) (cs : List Char) :
    residual pred 9 cs = false := residual_overflow pred (by decide) cs

theorem continuation_cons (state : Fin 19) (c : Char) (cs : List Char) :
    continuation state (c :: cs) = continuation (step state (classify c)) cs := by
  by_cases hd : c = '-'
  · subst c
    fin_cases state <;>
      simp +decide [continuation, step, classify, residual_cons_dash]
  · by_cases ha : Parse.isAlphaC c = true
    · fin_cases state <;>
        simp [continuation, step, classify, ha, hd, residual_cons_other _ _ _ _ hd, alnum]
    · have haf : Parse.isAlphaC c = false := Bool.eq_false_iff.2 ha
      by_cases hn : Parse.isDigitC c = true
      · fin_cases state <;>
          simp [continuation, step, classify, haf, hn, hd, residual_cons_other _ _ _ _ hd, alnum]
      · have hnf : Parse.isDigitC c = false := Bool.eq_false_iff.2 hn
        fin_cases state <;>
          simp [continuation, step, classify, haf, hnf, hd, residual_cons_other _ _ _ _ hd, alnum]

theorem scan_correct (state : Fin 19) (cs : List Char) :
    accept (cs.foldl (fun s c => step s (classify c)) state) = continuation state cs := by
  induction cs generalizing state with
  | nil => exact (continuation_nil state).symm
  | cons c cs ih => rw [List.foldl_cons, ih, continuation_cons]

theorem language_correct (cs : List Char) :
    accept (cs.foldl (fun s c => step s (classify c)) 0) = Parse.isLanguageTag cs := by
  rw [scan_correct]
  exact residual_initial cs


end ContextCalculus.OWL.Datatypes.StringRefinement.Length.Language

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Language.residual_initial

#print axioms ContextCalculus.OWL.Datatypes.StringRefinement.Length.Language.language_correct
