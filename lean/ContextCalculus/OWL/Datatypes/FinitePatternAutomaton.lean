import ContextCalculus.OWL.Datatypes.FiniteDFACount
import ContextCalculus.OWL.Datatypes.Map
import Mathlib.Data.List.Infix

/-! Finite residual automata for finite unions of fixed-width Unicode patterns.
The state space is the powerset of syntactically listed suffixes; no exploration
budget or assumed closure is used. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern

inductive CharClass where
  | literal : Char → CharClass
  | wildcard : CharClass
  | range : Char → Char → CharClass
  | union : CharClass → CharClass → CharClass
  | subtract : CharClass → CharClass → CharClass
  deriving DecidableEq, Repr

def CharClass.test : CharClass → Char → Bool
  | .literal a, c => isXMLChar c && c == a
  | .wildcard, c => isXMLChar c && c != '\n' && c != '\r'
  | .range lo hi, c => isXMLChar c && lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat
  | .union a b, c => a.test c || b.test c
  | .subtract a b, c => a.test c && !b.test c

abbrev Branch := List CharClass

def branchMatches : Branch → List Char → Prop
  | [], w => w = []
  | a :: tail, w => ∃ c rest, w = c :: rest ∧ a.test c = true ∧ branchMatches tail rest

@[simp] theorem branchMatches_nil (p : Branch) : branchMatches p [] ↔ p = [] := by
  cases p <;> simp [branchMatches]

@[simp] theorem branchMatches_cons (p : Branch) (c : Char) (w : List Char) :
    branchMatches p (c :: w) ↔ ∃ a tail, p = a :: tail ∧ a.test c = true ∧ branchMatches tail w := by
  cases p <;> simp [branchMatches]

def residual (c : Char) (bs : Finset Branch) : Finset Branch :=
  bs.biUnion fun p => match p with
    | [] => ∅
    | a :: tail => if a.test c then {tail} else ∅

theorem mem_residual (c : Char) (bs : Finset Branch) (p : Branch) :
    p ∈ residual c bs ↔ ∃ a, a :: p ∈ bs ∧ a.test c = true := by
  simp only [residual, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    cases q with
    | nil => simp at hp
    | cons a tail =>
      dsimp only at hp
      split_ifs at hp with ha
      · simp only [Finset.mem_singleton] at hp
        subst p
        exact ⟨a, hq, ha⟩
      · simp at hp
  · rintro ⟨a, ha, ht⟩
    exact ⟨a :: p, ha, by simp [ht]⟩

def suffixes (bs : Finset Branch) : Finset Branch :=
  bs.biUnion fun p => p.tails.toFinset

theorem mem_suffixes (bs : Finset Branch) (p : Branch) :
    p ∈ suffixes bs ↔ ∃ q ∈ bs, p <:+ q := by
  simp [suffixes, List.mem_tails]

theorem initial_subset (bs : Finset Branch) : bs ⊆ suffixes bs := by
  intro p hp
  exact (mem_suffixes bs p).2 ⟨p, hp, List.suffix_refl p⟩

theorem residual_subset (bs q : Finset Branch) (h : q ⊆ suffixes bs) (c : Char) :
    residual c q ⊆ suffixes bs := by
  intro p hp
  obtain ⟨a, ha, _⟩ := (mem_residual c q p).1 hp
  obtain ⟨t, ht, hs⟩ := (mem_suffixes bs (a :: p)).1 (h ha)
  exact (mem_suffixes bs p).2 ⟨t, ht, (List.suffix_cons a p).trans hs⟩

abbrev State (bs : Finset Branch) := ↥(suffixes bs).powerset

def initial (bs : Finset Branch) : State bs :=
  ⟨bs, Finset.mem_powerset.2 (initial_subset bs)⟩

def transition (bs : Finset Branch) (q : State bs) (c : Char) : State bs :=
  ⟨residual c q.val, Finset.mem_powerset.2
    (residual_subset bs q.val (Finset.mem_powerset.1 q.property) c)⟩

def compile (bs : Finset Branch) : DFA Char (State bs) where
  step := transition bs
  start := initial bs
  accept := {q | [] ∈ q.val}

instance (bs : Finset Branch) : DecidablePred (fun q => q ∈ (compile bs).accept) :=
  fun q => inferInstanceAs (Decidable ([] ∈ q.val))

theorem evalFrom_correct (bs : Finset Branch) (q : State bs) (w : List Char) :
    (compile bs).evalFrom q w ∈ (compile bs).accept ↔
      ∃ p ∈ q.val, branchMatches p w := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil, compile]
  | cons c w ih =>
    rw [DFA.evalFrom_cons, ih]
    change (∃ p ∈ residual c q.val, branchMatches p w) ↔ _
    simp only [mem_residual, branchMatches_cons]
    constructor
    · rintro ⟨p, ⟨a, ha, ht⟩, hp⟩
      exact ⟨a :: p, ha, a, p, rfl, ht, hp⟩
    · rintro ⟨p, hp, a, tail, rfl, ht, hw⟩
      exact ⟨tail, ⟨a, hp, ht⟩, hw⟩

theorem compile_correct (bs : Finset Branch) (w : List Char) :
    w ∈ (compile bs).accepts ↔ ∃ p ∈ bs, branchMatches p w :=
  evalFrom_correct bs (initial bs) w

theorem branchMatches_length (p : Branch) (w : List Char) (h : branchMatches p w) :
    w.length = p.length := by
  induction p generalizing w with
  | nil => simpa [branchMatches] using congrArg List.length h
  | cons a p ih =>
    obtain ⟨c, rest, rfl, _, hr⟩ := h
    simp [ih rest hr]

theorem compile_length_le (bs : Finset Branch) (w : List Char)
    (h : w ∈ (compile bs).accepts) : w.length ≤ bs.sup List.length := by
  obtain ⟨p, hp, hw⟩ := (compile_correct bs w).1 h
  rw [branchMatches_length p w hw]
  exact Finset.le_sup hp

end ContextCalculus.OWL.Datatypes.XSDPattern

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.compile_correct

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.compile_length_le
