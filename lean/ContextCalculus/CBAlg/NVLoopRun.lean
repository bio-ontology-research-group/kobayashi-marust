import ContextCalculus.CBAlg.LoopRun

/-!
# Non-vacuity of `LoopRun`

Loop role `r` (`0`), counted role `s` (`1`, functional), concepts `A`, `B`,
`C`: `A ⊑ ∃r.Self` (`A(x) → r(x, x)`), `∃r.B ⊑ C`
(`r(x, z) ∧ B(z) → C(x)`), `Functional(s)`
(`s(x, z₀) ∧ s(x, z₁) → z₀ ≈ z₁`), with the loop roles `{r}`. Every clause
meets `LoopOK`; from `→ A(x)` and `→ B(x)` the run derives the loop
`→ r(x, x)` and then, by Hyper with `z ↦ x`, `→ C(x)` (`nv_der`); the Hyper
inference is the model's Hyper on `elimSE` (`nv_hyper`).
-/

namespace ContextCalculus.CBAlg.NVLoopRun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSelf FrontSelfE HyperSelf HyperSelfRun LoopRw LoopRun

abbrev SA := SAt Unit (Fin 3) (Fin 2)

def ocSelf : SClauseE Unit (Fin 3) (Fin 2) := ⟨[.o (.cx 0)], [.self 0], [], []⟩
def ocEx : SClauseE Unit (Fin 3) (Fin 2) := ⟨[.o (.out 0 (.z 0)), .o (.cn 1 (.z 0))], [.o (.cx 2)], [], []⟩
def ocFun : SClauseE Unit (Fin 3) (Fin 2) := ⟨[.o (.out 1 (.z 0)), .o (.out 1 (.z 1))], [], [(.z 0, .z 1)], []⟩

def nO : List (SClauseE Unit (Fin 3) (Fin 2)) := [ocSelf, ocEx, ocFun]
def nLr : Fin 2 → Prop := fun R => R = 0

def nInit : Unit → KC Unit (Fin 3) (Fin 2) → Prop := fun _ c =>
  c = ⟨∅, {(true, .c 0 none)}⟩ ∨ c = ⟨∅, {(true, .c 1 none)}⟩

def nSucc : Unit → Unit → Option Unit := fun _ _ => none

theorem nv_loopOK : ∀ oc ∈ nO, LoopOK nLr oc := by
  intro oc hoc
  simp only [nO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl
  · refine ⟨by simp [eqVars, ocSelf], ?_, ?_⟩
    · intro a ha j R h; simp [ocSelf] at ha; rcases ha with rfl | rfl <;> simp [SAt.roleAt] at h
    · intro R h; simp [ocSelf] at h; simp [nLr, h]
  · refine ⟨by simp [eqVars, ocEx], ?_, ?_⟩
    · intro a ha j R h hR
      simp [ocEx] at ha
      rcases ha with rfl | rfl | rfl <;> simp [SAt.roleAt] at h
      obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hR
    · intro R h; simp [ocEx] at h
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      simp [eqVars, ocFun, tvar] at hj
      rcases hj with rfl | rfl
      · exact ⟨.o (.out 1 (.z 0)), by simp [ocFun], 1, by simp [SAt.roleAt], by simp [nLr]⟩
      · exact ⟨.o (.out 1 (.z 1)), by simp [ocFun], 1, by simp [SAt.roleAt], by simp [nLr]⟩
    · intro a ha j R h hR
      simp [ocFun] at ha
      rcases ha with rfl | rfl <;> simp [SAt.roleAt] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨.o (.out 1 (.z 0)), by simp [ocFun], 1, by simp [SAt.roleAt], by simp [nLr]⟩
      · exact ⟨.o (.out 1 (.z 1)), by simp [ocFun], 1, by simp [SAt.roleAt], by simp [nLr]⟩
    · intro R h; simp [ocFun] at h

theorem nv_init : ∀ v c, nInit v c → LoopInv nLr c := by
  intro v c h
  rcases h with rfl | rfl <;>
    exact ⟨by simp, fun k hk => by simp at hk; subst hk; exact ⟨by simp, by simp⟩⟩

/-- The loop. -/
theorem nv_loop : Der nO nInit nSucc () ⟨∅, {(true, .r 0 none none)}⟩ := by
  have h := Der.hyper (O := nO) (init := nInit) (succ := nSucc) (v := ()) (oc := ocSelf)
    (fun _ => none) (fun _ => ⟨∅, {(true, .c 0 none)}⟩) (by simp [nO])
    (fun g _ => Der.init (Or.inl rfl)) (fun g hg => by
      simp [ocSelf] at hg; subst hg; simp [HyperSelf.instE, toEA])
  convert h using 1 <;> simp [hyperK, ocSelf, HyperSelf.instE, toEA]

/-- The premises: the loop for the role atom, `→ B(x)` for the concept. -/
def premX : SA → KC Unit (Fin 3) (Fin 2)
  | .o (.out _ _) => ⟨∅, {(true, .r 0 none none)}⟩
  | _ => ⟨∅, {(true, .c 1 none)}⟩

/-- **Hyper with `z ↦ x` against the loop.** -/
theorem nv_der : Der nO nInit nSucc () ⟨∅, {(true, .c 2 none)}⟩ := by
  have h := Der.hyper (O := nO) (init := nInit) (succ := nSucc) (v := ()) (oc := ocEx)
    (fun _ => none) premX (by simp [nO])
    (fun g hg => by
      simp [ocEx] at hg
      rcases hg with rfl | rfl
      · simpa [premX] using nv_loop
      · simpa [premX] using Der.init (O := nO) (succ := nSucc) (v := ()) (Or.inr rfl))
    (fun g hg => by
      simp [ocEx] at hg
      rcases hg with rfl | rfl <;> simp [premX, HyperSelf.instE, HyperSelf.tX, toEA])
  convert h using 1 <;> simp [hyperK, ocEx, premX, HyperSelf.instE, HyperSelf.tX, toEA]

/-- The inference is the model's Hyper on the loop-free instance clause. -/
theorem nv_hyper : instSE (xsE (fun _ => none) ocEx) ocEx ∈ elimSE nO := by
  exact (der_hyper_elimSE (Ctx := Unit) nv_loopOK nv_init (succ := nSucc) (v := ()) (by simp [nO])
    (fun _ => none) premX
    (fun g hg => by
      simp [ocEx] at hg
      rcases hg with rfl | rfl
      · simpa [premX] using nv_loop
      · simpa [premX] using Der.init (O := nO) (succ := nSucc) (v := ()) (Or.inr rfl))
    (fun g hg => by
      simp [ocEx] at hg
      rcases hg with rfl | rfl <;> simp [premX, HyperSelf.instE, HyperSelf.tX, toEA])).2.1

end ContextCalculus.CBAlg.NVLoopRun
