import ContextCalculus.SROIQ.RegularCheck

/-! Disjoint, effective numeric role names for a colored grammar encoding.
This is infrastructure for a reduction investigation, not an undecidability claim. -/
namespace ContextCalculus.SROIQ.CFG
open SRI (RoleT)
open Proc (RT)

inductive Atom (t k : Nat)
  | terminal (a : Fin t)
  | pad
  | seed
  | low (A : Fin k) (color : Bool)
  | high (A : Fin k) (color : Bool)
deriving DecidableEq, Repr

variable {t k : Nat}

def roleCount (t k : Nat) := t + 2 + 4 * k

def index : Atom t k → Nat
  | .terminal a => a.val
  | .pad => t
  | .seed => t + 1
  | .low A c => t + 2 + 4 * A.val + if c then 1 else 0
  | .high A c => t + 2 + 4 * A.val + 2 + if c then 1 else 0

theorem index_lt (a : Atom t k) : index a < roleCount t k := by
  cases a with
  | terminal a => simp only [index,roleCount]; omega
  | pad => simp only [index,roleCount]; omega
  | seed => simp only [index,roleCount]; omega
  | low A c => cases c <;> simp only [index,roleCount,Bool.false_eq_true,↓reduceIte] <;> omega
  | high A c => cases c <;> simp only [index,roleCount,Bool.false_eq_true,↓reduceIte] <;> omega

def code (a : Atom t k) : Fin (roleCount t k) := ⟨index a,index_lt a⟩

theorem code_injective : Function.Injective (code (t := t) (k := k)) := by
  intro a b h
  have hi := congrArg Fin.val h
  change index a = index b at hi
  cases a <;> cases b <;> simp only [index] at hi
  all_goals try split_ifs at hi
  all_goals simp_all
  all_goals first | omega | rfl | (congr 1 <;> apply Fin.ext <;> omega)

def role (a : Atom t k) : RT (roleCount t k) := .pos (code a)

theorem role_injective : Function.Injective (role (t := t) (k := k)) := by
  intro a b h
  exact code_injective (RoleT.pos.inj h)

@[simp] theorem role_eq_iff (a b : Atom t k) : role a = role b ↔ a = b :=
  role_injective.eq_iff

@[simp] theorem role_ne_flip (a b : Atom t k) : role a ≠ (role b).flip := by
  simp [role,RoleT.flip]

@[simp] theorem flip_ne_role (a b : Atom t k) : (role a).flip ≠ role b := by
  simp [role,RoleT.flip]

def terminals (t k : Nat) : List (Atom t k) := (List.finRange t).map Atom.terminal

def copies (k : Nat) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun A => [(A,false),(A,true)]

theorem mem_copies (A : Fin k) (c : Bool) : (A,c) ∈ copies k := by
  cases c <;> simp [copies]

end ContextCalculus.SROIQ.CFG
#print axioms ContextCalculus.SROIQ.CFG.code_injective
#print axioms ContextCalculus.SROIQ.CFG.role_injective
