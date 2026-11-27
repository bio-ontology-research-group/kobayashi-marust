import ContextCalculus.SRIQN.LazyCoreLoopFreeTests
open ContextCalculus.SRIQN.Proc

def main : IO Unit := do
  let start ← IO.monoMsNow
  unless tyCheckLazy nominalLower43 [0] oneCore43 do
    throw (IO.userError "SAT failed")
  if tyCheckLazy impossibleLower43 [0] oneCore43 then
    throw (IO.userError "UNSAT failed")
  if tyCheckLazy nominalLower43 [0] (fun _ : Fin 1 => {1}) then
    throw (IO.userError "missing nominal failed")
  unless tyCheckLoopFreeLazy nominalLower43 [0] [] oneCore43 do
    throw (IO.userError "allowed loop failed")
  if tyCheckLoopFreeLazy nominalLower43 [0] [.pos 0] oneCore43 then
    throw (IO.userError "forbidden loop failed")
  let stop ← IO.monoMsNow
  IO.println s!"five 43-concept lazy-core controls passed in {stop-start} ms"
