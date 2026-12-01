import ContextCalculus.CBAlg.FrontSelfNT

/-!
# Non-vacuity of `FrontSelfNT.selfTN_entails`

Roles `T` (0, transitive, in the closure set) and `r` (1, a loop role); concepts
`C` (0), the `__trans__` marker `P = ∃T.C` (1), `A` (2) and the loop concepts
`σ r` (3), `σ T` (4).  KM's clauses: `C(z₀) ∧ T(x,z₀) → P(x)`, `P(z₀) ∧ T(x,z₀) → P(x)`
(the marker's propagation, justified by transitivity) and `A(x) → r(x,x)`; the
decoded source `A ⊑ σ r` (`A ⊑ ∃r.Self`) with `T` transitive.  The run's
clause set is `elimN σ O` (9 clauses).  Every hypothesis of `selfTN_entails`
holds (each decided: `frontOKT`, no pruned bridge, the loop role outside the
closure set `[T]`, the cover both ways), and the source does not entail
`A ⊑ C` (`nv_not_entails`), so neither does the run (`nv_run_not_entails`).
-/

namespace ContextCalculus.CBAlg.FrontSelfNT.NV

open ContextCalculus.CBAlg FrontSelf FrontSelfN FrontCheck

def σ : Fin 2 → Fin 5 := fun R => if R = 1 then 3 else 4
/-- every role (the roles of `elimN`) -/
def Rs : List (Fin 2) := [0, 1]
/-- the roles with a loop atom -/
def Ru : List (Fin 2) := [1]
def O : List (SClause (Fin 1) (Fin 5) (Fin 2)) :=
  [⟨[.o (.cn 0 (.z 0)), .o (.out 0 (.z 0))], [.o (.cx 1)]⟩,
   ⟨[.o (.cn 1 (.z 0)), .o (.out 0 (.z 0))], [.o (.cx 1)]⟩,
   ⟨[.o (.cx 2)], [.self 1]⟩]
def E : List (OClause (Fin 1) (Fin 5) (Fin 2)) := elimN σ O

def nvT : FInT (Fin 1) (Fin 5) (Fin 2) where
  fi := { S := #[.sub (.atom 2) (.atom 3)]
          O := #[⟨[.cn 0 (.z 0), .out 0 (.z 0)], [.cx 1]⟩, ⟨[.cx 2], [.cx 3]⟩]
          psi := fun c => if c = 1 then some (.ex (.nm 0) (.atom 0)) else none
          owner := fun _ => none
          shint := #[[], [0]]
          chint := #[[.cl 1]]
          fuel := 4 }
  OE := (O.map (deloop σ)).map FrontCheck.liftE
  Fs := []
  Ts := [0]

def H : List (List (ℕ × (ℕ → ℕ))) := (List.range 9).map (fun i => [(i, id)])

theorem nv_frontOKT : frontOKT nvT = true := by decide +kernel
theorem nv_pru : nvT.fi.pru = [] := rfl
theorem nv_Tc : ∀ R ∈ Ru, R ∉ nvT.Tc := by decide
theorem nv_Ru : ∀ R ∈ Ru, R ∈ Rs := by decide
theorem nv_self : ∀ oc ∈ O, ∀ a ∈ oc.body ++ oc.head, ∀ R, a = .self R → R ∈ Ru := by
  intro oc hoc a ha R hR
  subst hR
  simp [O] at hoc
  rcases hoc with rfl | rfl | rfl <;> simp at ha; simp [Ru, ha]
theorem nv_Tc_ne : nvT.Tc = [0] := rfl
theorem nv_O : nvT.OE = (O.map (deloop σ)).map FrontCheck.liftE := rfl
theorem nv_loopOK : LoopOK σ Rs O := loopOK_of_b (by decide)
theorem nv_psi : ∀ R ∈ Ru, nvT.fi.psi (σ R) = none := by decide
theorem nv_h₁ : coverAll (elimN σ O).toArray E H = true := by decide +kernel
theorem nv_h₂ : coverAll E.toArray (elimN σ O) H = true := by decide +kernel

/-- The hypotheses hold together. -/
theorem nv_selfTN_entails (B : Fin 5) (hBp : nvT.fi.psi B = none) (hB : ∀ R ∈ Rs, σ R ≠ B) :
    Entails E 2 B ↔
      TEntails (fun _ I => DModelT (selfDI σ Ru I) nvT.fi.S.toList nvT.Fs nvT.Ts) 2 B :=
  selfTN_entails nvT nv_frontOKT nv_pru nv_Tc nv_O nv_loopOK nv_Ru nv_self nv_psi nv_h₁ nv_h₂ rfl hBp
    (by decide) hB

/-- The source does not entail `A ⊑ C`: one point with an `r`-loop, `T` empty. -/
theorem nv_not_entails :
    ¬ TEntails (fun _ I => DModelT (selfDI σ Ru I) nvT.fi.S.toList nvT.Fs nvT.Ts) 2 0 := by
  intro h
  have := h Unit ⟨fun c _ => c = 2, fun R _ _ => R = 1⟩ (by
    refine ⟨?_, by simp [nvT], ?_⟩
    · intro ax hax
      simp [nvT] at hax
      subst hax
      intro d _
      simp [selfDI, lookR, σ, Ru, gext]
    · intro T hT a b c hab hbc
      simp [nvT] at hT
      subst hT
      simp [selfDI] at hab) () rfl
  simp at this

/-- So the run does not entail it either. -/
theorem nv_run_not_entails : ¬ Entails E 2 0 :=
  fun h => nv_not_entails ((nv_selfTN_entails 0 rfl (by decide)).1 h)

end ContextCalculus.CBAlg.FrontSelfNT.NV
