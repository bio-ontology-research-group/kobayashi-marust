import ContextCalculus.SROIQ.AutomatonFin

/-!
# Regularity alone does not bound the raw stack automaton

The four-role ontology below passes the current regularity specification but
its raw stack machine has infinitely many reachable stacks. Increasing the
fixed exploration budget cannot make its reachable-state list closed.

The rules are `AA ⊑ B`, `CC ⊑ D`, `B ⊑ C`, and `D ⊑ A`. A silent run
from the initial `A` item returns to that item with six additional pending
items. This is a counterexample to raw-stack finiteness, not to regularity of
the accepted language or to soundness of the guarded chain encoding.
-/

namespace ContextCalculus.SROIQ.AutomatonClosureObstacle

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology RoleLe)
open ContextCalculus.SROIQ.Proc

def a : RoleT (Fin 4) := .pos 0
def b : RoleT (Fin 4) := .pos 1
def c : RoleT (Fin 4) := .pos 2
def d : RoleT (Fin 4) := .pos 3

def ontology : Ontology (Fin 1) (Fin 4) :=
  [.chain [a, a] b, .chain [c, c] d, .chain [b] c, .chain [d] a]

theorem accepted_regularity : regularB ontology = true := by decide +kernel

theorem regular : Regular ontology := regularB_iff.mp accepted_regularity

private theorem da : RoleLe ontology d a := leB_iff.mp (by decide +kernel)
private theorem bc : RoleLe ontology b c := leB_iff.mp (by decide +kernel)
private theorem not_ad : ¬ RoleLe ontology a d := by
  intro h
  have hh := leB_iff.mpr h
  have hf : leB ontology a d = false := by decide +kernel
  rw [hf] at hh
  contradiction
private theorem not_cb : ¬ RoleLe ontology c b := by
  intro h
  have hh := leB_iff.mpr h
  have hf : leB ontology c b = false := by decide +kernel
  rw [hf] at hh
  contradiction

def pending : Stack (Fin 4) :=
  [(a, false), (b, true), (c, true), (c, false), (d, true), (a, true)]

/-- One silent loop grows the pending stack by six items. -/
theorem grow (rest : Stack (Fin 4)) :
    Run ontology ((a, false) :: rest) [] ((a, false) :: (pending ++ rest)) := by
  apply Run.eps (Move.call (R := d) (B := [c, c]) (by decide +kernel) da not_ad)
  apply Run.eps (Move.ord (T := d) (B := [c, c]) (by decide +kernel)
    (by decide +kernel) ⟨.refl, .refl⟩)
  apply Run.eps (Move.call (R := b) (B := [a, a]) (by decide +kernel) bc not_cb)
  apply Run.eps (Move.ord (T := b) (B := [a, a]) (by decide +kernel)
    (by decide +kernel) ⟨.refl, .refl⟩)
  exact Run.nil

def tail : Nat → Stack (Fin 4)
  | 0 => []
  | k + 1 => pending ++ tail k

theorem reach (k : Nat) : Run ontology [(a, false)] [] ((a, false) :: tail k) := by
  induction k with
  | zero => exact Run.nil
  | succ k ih =>
      simpa only [List.nil_append, tail] using ih.append (grow (tail k))

theorem tail_length (k : Nat) : (tail k).length = 6 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tail, pending, ih]; omega

private theorem length_le_sum {L : List (Stack (Fin 4))} {st : Stack (Fin 4)}
    (h : st ∈ L) : st.length ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp at h
  | cons s L ih =>
      simp only [List.mem_cons] at h
      simp only [List.map_cons, List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h; omega

/-- No finite list containing the initial state is closed under all moves. -/
theorem no_closed_list (L : List (Stack (Fin 4))) (hinit : [(a, false)] ∈ L) :
    closedB ontology L ≠ true := by
  intro hc
  let k := (L.map List.length).sum + 1
  have hm := Proc.run_mem hc hinit (reach k)
  have hl := length_le_sum hm
  simp only [List.length_cons, tail_length] at hl
  dsimp [k] at hl
  omega

/-- The existing guarded explorer must decline this accepted role hierarchy. -/
theorem reachL_not_closed : closedB ontology (reachL ontology a) = false := by
  have h := no_closed_list (reachL ontology a) (init_mem_reachL a)
  cases hb : closedB ontology (reachL ontology a) <;> simp_all

/-- Ordinary right recursion already uses a tail loop rather than an
unbounded stack. It is not the source of the obstruction above. -/
def rightRecursive : Ontology (Fin 1) (Fin 4) := [.chain [b, a] a]

theorem right_recursive_regular : regularB rightRecursive = true := by decide +kernel

theorem right_recursive_closed : closedB rightRecursive (reachL rightRecursive a) = true := by
  decide +kernel

/-- Left recursion and transitivity also have finite reachable stacks in
the existing machine. -/
def leftRecursive : Ontology (Fin 1) (Fin 4) := [.chain [a, b] a, .chain [a, a] a]

theorem left_recursive_regular : regularB leftRecursive = true := by decide +kernel

theorem left_recursive_closed : closedB leftRecursive (reachL leftRecursive a) = true := by
  decide +kernel

end ContextCalculus.SROIQ.AutomatonClosureObstacle

#print axioms ContextCalculus.SROIQ.AutomatonClosureObstacle.accepted_regularity
#print axioms ContextCalculus.SROIQ.AutomatonClosureObstacle.no_closed_list
#print axioms ContextCalculus.SROIQ.AutomatonClosureObstacle.reachL_not_closed
