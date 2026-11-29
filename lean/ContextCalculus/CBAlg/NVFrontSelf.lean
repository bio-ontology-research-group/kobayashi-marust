import ContextCalculus.CBAlg.FrontSelf

/-!
# Non-vacuity of the Self theorems

* `nv_self_entails`: `Reflexive(r)`, `A ⊑ ∀r.B` entails `A ⊑ B`, and KM's
  readout on the self-free clause set says so (probe `self_probes/sf8`).
* `nv_self_unsat`: `A ⊑ ∃r.Self`, `Irreflexive(r)` makes `A` unsatisfiable,
  and the query context of `A` holds the empty clause (probe `sf3`).
* `nv_self_inv`: `A ⊑ ∃r.Self`, `∃r⁻.Self ⊑ B` with the bridges of `r`
  entails `A ⊑ B` (probe `sf6`).
-/

namespace ContextCalculus.CBAlg.NVFrontSelf


open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontSelf

abbrev O1 : List (Axiom (Fin 2) Unit) := [.sub (.atom 0) (.all (.name ()) (.atom 1))]
abbrev X1 : List (SelfAx (Fin 2) Unit) := [.refl (.name ())]

theorem nv_entailsX : DEntailsX O1 X1 0 1 := by
  intro D I hI d hA
  have h1 := hI.1 _ (List.mem_singleton_self _) d hA
  exact h1 d (hI.2 _ (List.mem_singleton_self _) d)

theorem nv_cov : Covers O1 [] := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax
  exact ⟨trivial, trivial, trivial⟩

theorem nv_neg : NegCover (fun _ => false) O1 := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact trivial

/-- **Reflexivity read off a real run.** -/
theorem nv_self_entails (fr rr bwd fwd) :
    PClause.bot ∈ kmRun (kmClausesX (fun _ => false) O1 [] X1) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllX (fun _ => false) O1 [] X1) (.inl (.inl 0))))) ∨
      unitC (.cx (pull (symsAllX (fun _ => false) O1 [] X1) (.inl (.inl 1)))) ∈
        kmRun (kmClausesX (fun _ => false) O1 [] X1) fr rr bwd fwd incomparable
          (.inl (some (pull (symsAllX (fun _ => false) O1 [] X1) (.inl (.inl 0))))) :=
  (km_self_entails_iff fr rr bwd fwd nv_cov nv_neg (by simp [SelfAx.role, RoleOK]) 0 1).2
    nv_entailsX

abbrev O0 : List (Axiom (Fin 2) Unit) := []
abbrev R0 : List Unit := []
abbrev R1 : List Unit := [()]

abbrev X2 : List (SelfAx (Fin 2) Unit) := [.sub 0 (.name ()), .irr (.name ())]

theorem nv_unsatX : DUnsatX O0 X2 0 := by
  intro D I hI d hA
  exact hI.2 (.irr (.name ())) (by simp) d (hI.2 (.sub 0 (.name ())) (by simp) d hA)

/-- **Irreflexivity read off a real run.** -/
theorem nv_self_unsat (fr rr bwd fwd) :
    PClause.bot ∈ kmRun (kmClausesX (fun _ => false) O0 R0 X2) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllX (fun _ => false) O0 R0 X2) (.inl (.inl 0))))) :=
  by
  have hc : Covers O0 R0 := by intro ax h; simp at h
  have hn : NegCover (fun _ => false) O0 := by intro ax h; simp at h
  have hx : ∀ x ∈ X2, RoleOK R0 x.role := by simp [SelfAx.role, RoleOK]
  rw [km_self_unsat_iff fr rr bwd fwd hc hn hx]
  exact nv_unsatX

abbrev X3 : List (SelfAx (Fin 2) Unit) := [.sub 0 (.name ()), .sup (.inv ()) 1]

theorem nv_entailsX3 : DEntailsX O0 X3 0 1 := by
  intro D I hI d hA
  exact hI.2 (.sup (.inv ()) 1) (by simp) d (hI.2 (.sub 0 (.name ())) (by simp) d hA)

/-- **Self over an inverse role, through the bridges.** -/
theorem nv_self_inv (fr rr bwd fwd) :
    PClause.bot ∈ kmRun (kmClausesX (fun _ => false) O0 R1 X3) fr rr bwd fwd incomparable
        (.inl (some (pull (symsAllX (fun _ => false) O0 R1 X3) (.inl (.inl 0))))) ∨
      unitC (.cx (pull (symsAllX (fun _ => false) O0 R1 X3) (.inl (.inl 1)))) ∈
        kmRun (kmClausesX (fun _ => false) O0 R1 X3) fr rr bwd fwd incomparable
          (.inl (some (pull (symsAllX (fun _ => false) O0 R1 X3) (.inl (.inl 0))))) :=
  (km_self_entails_iff fr rr bwd fwd (by intro ax h; simp at h) (by intro ax h; simp at h)
    (by simp [SelfAx.role, RoleOK]) 0 1).2 nv_entailsX3

end ContextCalculus.CBAlg.NVFrontSelf
