import ContextCalculus
import Lean.Util.CollectAxioms

/-! Audit all loaded project-module declarations, including private constants.
Run `lake build ContextCalculus` first to refresh the aggregate import. This
checks transitive axiom dependencies, not executable refinement or coverage
of source files absent from that aggregate. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut used : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    unless moduleName.toString.startsWith "ContextCalculus" do continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "unapproved axiom {ax} used by {name} from {moduleName}"
      unless used.contains ax do used := used.push ax
    checked := checked + 1
  logInfo m!"PROJECT_AXIOM_AUDIT checked={checked} allowed={used}"
