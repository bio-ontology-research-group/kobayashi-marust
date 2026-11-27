import ContextCalculus.SROIQ.RegularCheck

/-! # An accepted hierarchy with a balanced, nonregular language slice

The hierarchy is `P ⊑ A`, `Q ⊑ B`, `C B C ⊑ P`, `A D ⊑ Q`.
It satisfies the existing `Regular` predicate. Its A-language contains
`C^i A (D C)^j` exactly when `i = j`, not merely a nonregular subset.
This module concerns role-word languages, not decidability of ontology
consistency or subsumption, and does not change the regularity predicate.
-/

namespace ContextCalculus.SROIQ.RegularLanguageObstacle

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
open ContextCalculus.SROIQ.Proc

def a : RoleT (Fin 6) := .pos 0
def b : RoleT (Fin 6) := .pos 1
def c : RoleT (Fin 6) := .pos 2
def d : RoleT (Fin 6) := .pos 3
def p : RoleT (Fin 6) := .pos 4
def q : RoleT (Fin 6) := .pos 5

def ontology : Ontology (Fin 1) (Fin 6) :=
  [.chain [p] a, .chain [q] b, .chain [c, b, c] p, .chain [a, d] q]

theorem accepted_regularity : regularB ontology = true := by decide +kernel

theorem regular : Regular ontology := regularB_iff.1 accepted_regularity

/-- Every hierarchy edge and grammar production preserves this integer weight.
Inverse role terms have opposite weights, so flipped rules are covered too. -/
def weight : RoleT (Fin 6) → Int
  | .pos r => if r = 2 then 1 else if r = 1 ∨ r = 3 ∨ r = 5 then -2 else 0
  | .inv r => -(if r = 2 then 1 else if r = 1 ∨ r = 3 ∨ r = 5 then -2 else 0)

def wordWeight (w : List (RoleT (Fin 6))) : Int := (w.map weight).sum

theorem wordWeight_append (u v : List (RoleT (Fin 6))) :
    wordWeight (u ++ v) = wordWeight u + wordWeight v := by
  simp [wordWeight]

private theorem hierarchy_weight {R S : RoleT (Fin 6)} (h : RoleLe ontology R S) :
    weight R = weight S := by
  have hf : ∀ R S : RoleT (Fin 6), leB ontology R S = true → weight R = weight S := by
    decide +kernel
  exact hf R S (leB_iff.2 h)

private theorem rules_weight : ∀ entry ∈ rules ontology,
    wordWeight entry.2 = weight entry.1 := by decide +kernel

private theorem flatten_weight (ws : List (List (RoleT (Fin 6))))
    (body : List (RoleT (Fin 6))) (hl : ws.length = body.length)
    (hw : ∀ entry ∈ ws.zip body, wordWeight entry.1 = weight entry.2) :
    wordWeight ws.flatten = wordWeight body := by
  induction ws generalizing body with
  | nil =>
    cases body with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons w ws ih =>
    cases body with
    | nil => simp at hl
    | cons R body =>
      have hh := hw (w, R) (by simp)
      have ht := ih body (by simpa using hl)
        (fun entry he => hw entry (List.mem_cons_of_mem _ he))
      simpa [List.flatten_cons, wordWeight_append, wordWeight] using congrArg₂ (· + ·) hh ht

/-- A necessary invariant for every derivation, including inverse rules. -/
theorem gen_weight {w : List (RoleT (Fin 6))} {R : RoleT (Fin 6)}
    (h : Gen ontology w R) : wordWeight w = weight R := by
  induction h with
  | letter hle => simpa [wordWeight] using hierarchy_weight hle
  | rule ws hr hle hlen _ ih =>
    exact (flatten_weight ws _ hlen ih).trans ((rules_weight _ hr).trans (hierarchy_weight hle))

def suffix (j : Nat) : List (RoleT (Fin 6)) := (List.replicate j [d, c]).flatten

def slice (i j : Nat) : List (RoleT (Fin 6)) := List.replicate i c ++ [a] ++ suffix j

theorem suffix_succ (j : Nat) : suffix (j + 1) = suffix j ++ [d, c] := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [suffix, List.replicate_succ, List.append_assoc] using congrArg ([d, c] ++ ·) ih

theorem suffix_weight (j : Nat) : wordWeight (suffix j) = -(j : Int) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [suffix_succ, wordWeight_append, ih]
    simp [wordWeight, weight, d, c]
    omega

theorem slice_weight (i j : Nat) : wordWeight (slice i j) = (i : Int) - (j : Int) := by
  unfold slice
  rw [wordWeight_append, wordWeight_append, suffix_weight]
  simp [wordWeight, weight, a, c]
  omega

private theorem pa : RoleLe ontology p a := leB_iff.1 (by decide +kernel)
private theorem qb : RoleLe ontology q b := leB_iff.1 (by decide +kernel)

/-- One balanced wrapping follows the two chain productions and two inclusions. -/
theorem wrap {w : List (RoleT (Fin 6))} (h : Gen ontology w a) :
    Gen ontology ([c] ++ w ++ [d, c]) a := by
  have hq : Gen ontology (w ++ [d]) q :=
    gen_chain (by decide +kernel)
      (genSeq_cons h (genSeq_cons (gen_self d) genSeq_nil))
  have hp : Gen ontology ([c] ++ ((w ++ [d]) ++ [c])) p := by
    simpa using gen_chain (O := ontology) (body := [c, b, c]) (T := p) (by decide +kernel)
      (genSeq_cons (gen_self c) (genSeq_cons (gen_mono hq qb)
        (genSeq_cons (gen_self c) genSeq_nil)))
  simpa [List.append_assoc] using gen_mono hp pa

theorem gen_balanced (i : Nat) : Gen ontology (slice i i) a := by
  induction i with
  | zero => exact gen_self a
  | succ i ih =>
    simpa [slice, List.replicate_succ, suffix_succ, List.append_assoc] using wrap ih

/-- Exactness of the balanced slice supplies the exclusion missing from a
mere nonregular-subset argument. -/
theorem gen_slice_iff (i j : Nat) : Gen ontology (slice i j) a ↔ i = j := by
  constructor
  · intro h
    have hw := gen_weight h
    rw [slice_weight] at hw
    simp [weight, a] at hw
    omega
  · rintro rfl
    exact gen_balanced i

end ContextCalculus.SROIQ.RegularLanguageObstacle

#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.accepted_regularity
#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.gen_weight
#print axioms ContextCalculus.SROIQ.RegularLanguageObstacle.gen_slice_iff
