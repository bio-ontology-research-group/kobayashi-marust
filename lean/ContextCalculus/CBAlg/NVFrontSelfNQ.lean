import ContextCalculus.CBAlg.FrontSelfNQ

/-!
# Non-vacuity of `FrontSelfNQ.selfQ_entails`

`nvQ`: the source `A ⊑ ∃r.Self` (`A` = 0, the loop concept of `r` = 1) and
`Functional(r)`, with KM's clauses `A(x) → r(x, x)` and
`r(x, z₀) ∧ r(x, z₁) → z₁ ≈ z₀`.  The merge role is `ε` = 1.  The run's
clause set is `elimNQ σ ε O` itself.  Every hypothesis of `selfQ_entails`
is decided; the source does not entail `A ⊑ B` (`B` = 2), so neither does
the run (`nv_run_not_entails`).
-/

namespace ContextCalculus.CBAlg.FrontSelfNQ.NV

open ContextCalculus.CBAlg EqGlobal FrontSelf FrontSelfE FrontSelfQ FrontSelfN FrontCheck

def σ : Fin 2 → Fin 3 := fun _ => 1
def ε : Fin 2 := 1
def Rs : List (Fin 2) := [0]
def O : List (SClauseE (Fin 1) (Fin 3) (Fin 2)) :=
  [⟨[.o (.cx 0)], [.self 0], [], []⟩, ⟨[.o (.out 0 (.z 0)), .o (.out 0 (.z 1))], [], [(.z 1, .z 0)], []⟩]

def nvQ : FInT (Fin 1) (Fin 3) (Fin 2) where
  fi := { S := #[.sub (.atom 0) (.atom 1)]
          O := #[⟨[.cx 0], [.cx 1]⟩]
          psi := fun _ => none
          owner := fun _ => none
          shint := #[[0]]
          chint := #[[.cl 0]]
          fuel := 4 }
  OE := O.map (deloopE σ)
  Fs := [.nm 0]
  Ts := []

def E : List (OClauseE (Fin 1) (Fin 3) (Fin 2)) := elimNQ σ ε O
def H : List (List (ℕ × (ℕ → ℕ))) := (List.range E.length).map (fun i => [(i, id)])

theorem nv_frontOKT : frontOKT nvQ = true := by decide +kernel
theorem nv_guarded : ∀ oc ∈ O, oc.Guarded := fun oc hoc =>
  guarded_of_B (List.all_eq_true.1 (by decide : O.all guardedSEB = true) oc hoc)
theorem nv_hneF : ∀ oc ∈ O, HneF oc := fun oc hoc =>
  hneF_of_B (List.all_eq_true.1 (by decide : O.all hneFB = true) oc hoc)
theorem nv_good : goodAll σ Rs ε (elimQ O) = true := by decide +kernel
theorem nv_cover : coverAllE E.toArray E H = true := by decide +kernel
theorem nv_loopOK : LoopOK σ Rs (O.map (fun oc => (⟨oc.body, oc.head⟩ : SClause _ _ _))) :=
  loopOK_of_b (by decide)

theorem nv_selfQ_entails (B : Fin 3) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    EntailsE E 0 B ↔ DEntailsTS σ Rs nvQ.fi.S.toList nvQ.Fs 0 B :=
  selfQ_entails nvQ nv_frontOKT rfl rfl rfl rfl nv_loopOK.inj
    (fun oc hoc a ha R hR => nv_loopOK.roles _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha R hR)
    (fun oc hoc a ha c hc => nv_loopOK.fresh _ (List.mem_map.2 ⟨oc, hoc, rfl⟩) a ha c hc)
    (by decide) nv_guarded nv_hneF nv_good nv_cover nv_cover rfl rfl (by decide) hB

/-- The source does not entail `A ⊑ B`: one point with a loop, `B` false. -/
theorem nv_not_entails : ¬ DEntailsTS σ Rs nvQ.fi.S.toList nvQ.Fs 0 2 := by
  intro h
  have := h Unit ⟨fun c _ => c = 0, fun _ _ _ => True⟩ (by
    refine ⟨?_, ?_, ?_⟩
    · intro ax hax
      simp [nvQ] at hax
      subst hax
      intro d _
      simp [selfDI, lookR, σ, Rs, gext]
    · intro R _ a b c _ _
      exact Subsingleton.elim _ _
    · intro T hT; simp at hT) () rfl
  simp at this

theorem nv_run_not_entails : ¬ EntailsE E 0 2 :=
  fun h => nv_not_entails ((nv_selfQ_entails 2 (by decide)).1 h)

end ContextCalculus.CBAlg.FrontSelfNQ.NV
