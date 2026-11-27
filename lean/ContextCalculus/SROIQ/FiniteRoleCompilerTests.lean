import ContextCalculus.SROIQ.StrongRoleCompiler

/-! Kernel-evaluated controls exercise computed epsilon closure, subset
transitions, and the automatic source compiler. No native_decide is used. -/
namespace ContextCalculus.SROIQ.FiniteRoleCompilerTests
open ContextCalculus.SRI (RoleT)
open FiniteAutomaton

def forward : Proc.RT 1 := .pos 0
def backward : Proc.RT 1 := .inv 0

/-- A genuine epsilon cycle, with a forward-letter loop and no inverse edge. -/
def cyclic : EpsilonFamily 1 Bool where
  states := [false,true]
  complete s := by cases s <;> simp
  start _ := {false}
  step _ s label := match label with
    | none => {!s}
    | some R => if s && R == forward then {true} else ∅
  final _ := {true}

def accepted (M : Family 1 State) (w : List (Proc.RT 1)) : Bool :=
  M.final forward ((M.dfa forward).eval w)

theorem epsilon_cycle_closed : cyclic.close forward {false} = {false,true} := by decide +kernel
theorem epsilon_cycle_accepts_empty : accepted cyclic.compile [] = true := by decide +kernel
theorem epsilon_cycle_accepts_letters : accepted cyclic.compile [forward,forward] = true := by decide +kernel
theorem epsilon_cycle_rejects_inverse : accepted cyclic.compile [forward,backward] = false := by decide +kernel

def emptySource : SRIQ.Ontology (Fin 1) (Fin 1) := []

theorem source_compiler_accepts_letter :
    accepted (StrongRoleCompiler.compiled emptySource) [forward] = true := by decide +kernel

theorem source_compiler_rejects_empty :
    accepted (StrongRoleCompiler.compiled emptySource) [] = false := by decide +kernel

theorem source_compiler_rejects_inverse :
    accepted (StrongRoleCompiler.compiled emptySource) [backward] = false := by decide +kernel
end ContextCalculus.SROIQ.FiniteRoleCompilerTests
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.epsilon_cycle_closed
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.epsilon_cycle_accepts_empty
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.epsilon_cycle_accepts_letters
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.epsilon_cycle_rejects_inverse
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.source_compiler_accepts_letter
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.source_compiler_rejects_empty
#print axioms ContextCalculus.SROIQ.FiniteRoleCompilerTests.source_compiler_rejects_inverse
