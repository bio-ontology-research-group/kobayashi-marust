import ContextCalculus.SRIQN.NominalFactSemantics

/-! Countermodels exercise the essential side conditions: an empty subject
cannot transfer a universal fact, a nonnominal target need not be the witness,
and a zero lower bound does not force any edge. -/
namespace ContextCalculus.SRIQN.NominalFacts.Tests
open ContextCalculus.SRI (Interp RoleT)

def emptySource : Interp Bool (Fin 3) (Fin 1) where
  c a _ := a = 1
  r _ _ _ := False

example : satFact emptySource (.edge 0 1 (.pos 0)) := by
  intro x y hx _
  simp [emptySource] at hx

example : satFact emptySource (.neg 0 0) := by
  intro x hx
  simp [emptySource] at hx

example : ¬ satFact emptySource (.pos 1 2) := by
  intro h
  have hh := h false (by simp [emptySource])
  simp [emptySource] at hh

example : SRIQ.satClause emptySource (.allRight 0 (.pos 0) 2) := by
  intro x hx
  simp [emptySource] at hx

def twoTargets : Interp Bool (Fin 2) (Fin 1) where
  c a x := a = 1 ∨ x = false
  r _ _ y := y = false

example : SRIQ.satClause twoTargets (.exRight 0 (.pos 0) 1) := by
  intro x _
  exact ⟨false,rfl,Or.inl rfl⟩

example : ¬ satFact twoTargets (.edge 0 1 (.pos 0)) := by
  intro h
  have hh := h false true (Or.inr rfl) (Or.inl rfl)
  cases hh

def unitNoEdge : Interp Unit (Fin 2) (Fin 1) where
  c _ _ := True
  r _ _ _ := False

example : NomAt unitNoEdge 1 := by
  refine ⟨(),fun y => ?_⟩
  cases y
  simp [unitNoEdge]

example : SRIQ.satClause unitNoEdge (.atLeast 0 0 (.pos 0) 1) := by
  intro x _
  exact ⟨[],by simp,rfl,by simp⟩

example : ¬ satFact unitNoEdge (.edge 0 1 (.pos 0)) := by
  intro h
  exact h () () trivial trivial

end ContextCalculus.SRIQN.NominalFacts.Tests
