import ContextCalculus.SRIQN.GeneralLoopFreeExamples

open ContextCalculus.SRIQN
open ContextCalculus.SRIQN.Proc
open ContextCalculus.SRIQN.GeneralLoopFreeExamples

def loopedHint : HintN 0 1 :=
  ⟨1, fun _ => ∅, fun _ _ => {.pos 0, .inv 0}, fun _ => [], []⟩

def cleanHint : HintN 0 1 :=
  ⟨1, fun _ => ∅, fun _ _ => ∅, fun _ => [], []⟩

def checkLoop (name : String) (expected : Bool) (run : Unit → Bool) : IO Unit := do
  IO.println s!"START {name}"
  (← IO.getStdout).flush
  let actual := run ()
  if actual != expected then
    throw (IO.userError s!"FAIL {name}: expected {expected}, got {actual}")
  IO.println s!"PASS {name}: {actual}"
  (← IO.getStdout).flush

def main : IO Unit := do
  checkLoop "ordinary checker accepts harmless looped hint" true
    (fun _ => checkRealisationN [] [] loopedHint)
  checkLoop "loop-free checker refuses excluded diagonal" false
    (fun _ => checkLoopFreeHint [] [.pos 0] loopedHint)
  checkLoop "same looped hint accepted without exclusion" true
    (fun _ => checkLoopFreeHint [] [] loopedHint)
  checkLoop "loop-free checker accepts empty diagonal" true
    (fun _ => checkLoopFreeHint [] [.pos 0] cleanHint)
  checkLoop "forced nominal self-loop ordinarily consistent" true
    (fun _ => searchGeneralN forcedLoop)
  checkLoop "forced nominal self-loop conflicts with exclusion" false
    (fun _ => searchLoopFreeGeneralN forcedLoop [.pos 0])
