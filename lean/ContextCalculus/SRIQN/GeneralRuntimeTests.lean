import ContextCalculus.SRIQN.GeneralProcedureExamples

open ContextCalculus.SRIQN
open ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQN.GeneralExamples

def hugeBoundInput : Ontology (Fin 32) (Fin 1) := [.base (.atMost 0 2 (.pos 0) 0)]

def check (name : String) (expected : Bool) (run : Unit → Bool) : IO Unit := do
  IO.println s!"START {name}"
  (← IO.getStdout).flush
  let actual := run ()
  if actual != expected then
    throw (IO.userError s!"FAIL {name}: expected {expected}, got {actual}")
  IO.println s!"PASS {name}: {actual}"
  (← IO.getStdout).flush

def main : IO Unit := do
  check "geometric comparison avoids enormous bound" true
    (fun _ => coreBoundAtLeast hugeBoundInput 1000)
  check "streaming size search erases enormous bound" true (fun _ =>
    streamSearch (fun j => coreBoundAtLeast hugeBoundInput (j + 1)) (fun _ => true)
      ⟨nominalCoreBound hugeBoundInput, fun j => by rw [coreBoundAtLeast_iff]; omega⟩ 0)
  check "streaming assignments avoid 2^40 function list" true
    (fun _ => funsAny [false, true] 40 (fun _ => true))
  check "legacy empty C2a" true (fun _ => searchN (basePart empty) (noms empty))
  check "general empty C2a" true (fun _ => searchGeneralN empty)
  check "legacy contradictory C2a" false (fun _ => searchN (basePart clash) (noms clash))
  check "general contradictory C2a" false (fun _ => searchGeneralN clash)
  check "non-C2a infinite-only successor chain" true (fun _ => searchGeneralN infiniteChain)
