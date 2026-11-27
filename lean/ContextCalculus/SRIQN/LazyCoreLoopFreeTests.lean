import ContextCalculus.SRIQN.LazyCoreCheckTests
import ContextCalculus.SRIQN.LazyCoreLoopFree

namespace ContextCalculus.SRIQN.Proc

#eval show IO Unit from do
  unless tyCheckLoopFreeLazy nominalLower43 [0] [] oneCore43 do
    throw (IO.userError "unrestricted nominal loop core rejected")
  if tyCheckLoopFreeLazy nominalLower43 [0] [.pos 0] oneCore43 then
    throw (IO.userError "forbidden nominal loop core accepted")
  IO.println "lazy loop-free runtime: 43-concept allowed-loop SAT and forbidden-loop UNSAT controls passed"

end ContextCalculus.SRIQN.Proc
