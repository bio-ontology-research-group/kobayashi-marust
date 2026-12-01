import ContextCalculus.KoncludeHT.Cert.NLazy

/-!
# Non-vacuity of the role-relevance filters (`NLazy.lean`)

`optC_skip` and `transOK_rel` have hypotheses on roles; here a graph whose
nodes all have the incoming role `r₀`, a quantifier over another role `r₁`,
and no transitive role meeting `r₁` satisfy all of them, so both theorems
apply (and conclude) on a concrete instance.
-/

namespace ContextCalculus.KoncludeHT.Cert

open ContextCalculus.KoncludeHT

namespace FG

/-- Every node enters by `r₀`; nothing else. -/
def nvF : FG where
  ns := {}
  kids := fun _ => []
  erole := fun _ => [⟨0, false⟩]
  adj := fun _ => []
  bl := fun _ => false
  blocker := id
  nInd := 0
  indF := fun _ => []
  dflt := [0]
  atm := fun _ => {}
  tabO := fun _ _ => false

def nvSup : Role → List Role := fun r => [r]

def nvC : XC := .all ⟨1, false⟩ .top

def nvCs : Std.HashSet XC := ({} : Std.HashSet XC).insert .top

theorem optC_skip_nonvacuous :
    qRole nvC = some ⟨1, false⟩ ∧
    (⟨1, false⟩ : Role) ∉ (nvF.lazy nvSup []).relL nvSup [0] [0, 1] ∧
    (⟨1, false⟩ : Role) ∉ (nvF.lazy nvSup []).parL nvSup [] [0, 2] ∧
    (∀ d ∈ subs nvC, nvCs.contains d = true) ∧
    (nvF.lazy nvSup []).optC nvSup nvCs [] [0] [0, 1] [0] [0, 2] nvC = true := by
  have h1 : qRole nvC = some ⟨1, false⟩ := rfl
  have h2 : (⟨1, false⟩ : Role) ∉ (nvF.lazy nvSup []).relL nvSup [0] [0, 1] := by
    simp [relL, lazy, nvF, nvSup, transR, Role.inverse]
  have h3 : (⟨1, false⟩ : Role) ∉ (nvF.lazy nvSup []).parL nvSup [] [0, 2] := by
    simp [parL, lazy, nvF, nvSup, Role.inverse]
  have h4 : ∀ d ∈ subs nvC, nvCs.contains d = true := by
    intro d hd
    simp only [nvC, subs, List.mem_singleton] at hd
    subst hd
    simp [nvCs]
  exact ⟨h1, h2, h3, h4, optC_skip nvF nvSup [] nvCs h1 h2 h3 h4⟩

theorem transOK_rel_nonvacuous (X : XTBox) (hX : X.trans = [0]) :
    transRel nvSup X.trans nvC = false ∧ nvF.transOK nvSup [] X [0] nvC = true := by
  have h : transRel nvSup X.trans nvC = false := by
    simp [transRel, qRole, nvC, hX, transR, nvSup]
  exact ⟨h, transOK_rel nvF nvSup [] h⟩

end FG

end ContextCalculus.KoncludeHT.Cert

#print axioms ContextCalculus.KoncludeHT.Cert.FG.optC_skip_nonvacuous
#print axioms ContextCalculus.KoncludeHT.Cert.FG.transOK_rel_nonvacuous
