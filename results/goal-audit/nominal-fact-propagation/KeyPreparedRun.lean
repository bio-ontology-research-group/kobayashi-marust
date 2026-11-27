import ContextCalculus.OWLFrontend.GeneralRuleTypedQueries
import ContextCalculus.SRIQN.C2aNominalCoreSearch
import ContextCalculus.SRIQN.SupportedConcepts
import ContextCalculus.SRIQN.NominalFactPreprocess
open ContextCalculus ContextCalculus.OWL ContextCalculus.OWLFrontend
open ContextCalculus.OWLFrontend.SHOIQ

def objectKey : OntologyR := ⟨⟨[.hasKey .thing [] [],
  .declareNamedIndividual "a",.declareNamedIndividual "b"]⟩,[]⟩

def report {n m p q : Nat} (O : SRIQN.DOntology (Fin n) (Fin m) (Fin p) (Fin q)) : IO Unit := do
  let raw := SRIQN.Proc.reduceNQ O (fun _ => none)
  IO.println s!"concepts={n} roles={m} dataAtoms={q} noms={(SRIQN.noms raw).map Fin.val} support={(SRIQN.Support.names raw).card}"
  let before ← IO.monoMsNow
  let prepared := SRIQN.NominalFacts.prepare raw
  IO.println s!"prepared clauses={prepared.length}"
  let after ← IO.monoMsNow
  IO.println s!"prepare_ms={after-before}"
  let R := SRIQN.Support.restrictSupport prepared
  IO.println s!"ALCHOIQ={decide (SRIQN.IsALCHOIQ R)} C2a={decide (SRIQN.IsC2a R)}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let answer := SRIQN.Proc.searchC2aNominalCore R
  IO.println s!"consistent={answer}"
  let stop ← IO.monoMsNow
  IO.println s!"elapsed={stop-start} ms"

def main (args : List String) : IO Unit := do
  let q := GeneralNominalQuery.same (.named "a") (.named (if args == ["fresh"] then "fresh" else "b"))
  let some O := GeneralRules.typedSource objectKey q | throw (IO.userError "source refused")
  let X := generalNominalPrep (addAxs O (q.counterexample O))
  let some T := translateSHOIQD (roleOff X) [] | throw (IO.userError "translation refused")
  let some E := roleCls T X | throw (IO.userError "role clauses refused")
  report (encC T (nomNames (roleOff X) []) E)
