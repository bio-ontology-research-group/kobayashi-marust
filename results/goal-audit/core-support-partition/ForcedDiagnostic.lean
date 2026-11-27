import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries
import ContextCalculus.OWLFrontend.GeneralSelfReference
import ContextCalculus.SRIQN.C2aLoopFreeNominalCore
import ContextCalculus.SRIQN.SupportedConcepts
open ContextCalculus ContextCalculus.OWL ContextCalculus.OWLFrontend
open ContextCalculus.OWLFrontend.SHOIQ

def capture : OntologyR := ⟨⟨[.declareNamedIndividual "o"]⟩,
  [⟨[.cls .thing (.var "x")],[.cls .thing (.var "x")]⟩]⟩

def report {n m p q : Nat} (O : SRIQN.DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (lam : List (SRI.RoleT (Fin m))) : IO Unit := do
  IO.println s!"Self normalized concepts={n} roles={m} nominals={(SRIQN.dnoms O).map Fin.val} dataAtoms={q}"
  let raw := SRIQN.Proc.reduceNQ O (fun _ => none)
  IO.println s!"supportedConcepts={(SRIQN.Support.names raw).card}; unusedConcepts={(SRIQN.Support.unused raw).length}"
  let supported := SRIQN.Support.restrictSupport raw
  let R := supported ++ (SRIQN.noms raw).map (fun a => SRIQN.Clause.base (SRIQ.Clause.gci [] [a]))
  IO.println s!"reduced ALCHOIQ={decide (SRIQN.IsALCHOIQ R)} C2a={decide (SRIQN.IsC2a R)}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let answer := SRIQN.Proc.searchC2aLoopFreeNominalCore R lam
  IO.println s!"diagnostic all-nominals-forced Self consistency={answer}"
  let stop ← IO.monoMsNow
  IO.println s!"elapsed={stop-start} ms"

def main : IO Unit := do
  let q := GeneralNominalQuery.type (.hasSelf (.named (ruleU capture))) (.anon "x")
  let some O := GeneralRules.typedSource capture q | throw (IO.userError "source refused")
  let prepared := generalNominalPrep (addAxs O (q.counterexample O))
  let X := hsOff prepared
  let P := selfPairs prepared
  let some T := translateSHOIQD (roleOff (selfOff X)) (pairNames P) | throw (IO.userError "translation refused")
  let some E := roleCls T (selfOff X) | throw (IO.userError "role clauses refused")
  let some SC := selfCls T X | throw (IO.userError "self clauses refused")
  let some PC := pairCls T P | throw (IO.userError "pair clauses refused")
  let L := nomNames (roleOff (selfOff X)) (pairNames P)
  IO.println s!"translation concepts={T.obj.conceptCount} roles={T.obj.roleCount}; pairCount={P.length}"
  report (encS T L E (SC ++ PC)) (lamC T L E (SC ++ PC))
