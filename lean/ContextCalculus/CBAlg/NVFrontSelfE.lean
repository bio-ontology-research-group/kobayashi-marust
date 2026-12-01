import ContextCalculus.CBAlg.FrontSelfE

/-!
# Non-vacuity of the Self theorems with equality

A clause set with a loop role `r` (`A(x) → r(x, x)`, `A(x) ∧ r(x, z) → C(z)`)
and a functional role `s` with a successor (`A(x) → s(x, f(x))`,
`A(x) ∧ s(x, z₀) ∧ s(x, z₁) → z₀ ≈ z₁`) meets every hypothesis of
`km_selfE_entails_iff` with `Lr = {r}`, and the run reads off `A ⊑ C`.
-/

namespace ContextCalculus.CBAlg.NVFrontSelfE

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal FrontSelf FrontSelfE EqRust EqProc FrontSRIQ

abbrev Cl := SClauseE Unit (Fin 3) (Fin 2)

/-- `A = 0`, `B = 1`, `C = 2`; `r = 0` (loops), `s = 1` (functional). -/
abbrev O3 : List Cl :=
  [⟨[.o (.cx 0)], [.self 0], [], []⟩,
   ⟨[.o (.cx 0), .o (.out 0 (.z 0))], [.o (.cn 2 (.z 0))], [], []⟩,
   ⟨[.o (.cx 0)], [.o (.out 1 (.f ()))], [], []⟩,
   ⟨[.o (.cx 0), .o (.out 1 (.z 0)), .o (.out 1 (.z 1))], [], [(.z 0, .z 1)], []⟩]

abbrev Lr3 : Fin 2 → Prop := fun R => R = 0

abbrev c4 : Cl := ⟨[.o (.cx 0), .o (.out 1 (.z 0)), .o (.out 1 (.z 1))], [], [(.z 0, .z 1)], []⟩

theorem ng4 (j : ℕ) (hj : j = 0 ∨ j = 1) : NGuard Lr3 c4 j := by
  rcases hj with rfl | rfl
  · exact ⟨.o (.out 1 (.z 0)), by simp, 1, by simp [SAt.roleAt], by decide⟩
  · exact ⟨.o (.out 1 (.z 1)), by simp, 1, by simp [SAt.roleAt], by decide⟩

theorem roleAt_some {a : SAt Unit (Fin 3) (Fin 2)} {j : ℕ} {R : Fin 2} (h : a.roleAt j = some R) :
    a = .o (.out R (.z j)) ∨ a = .o (.inn R (.z j)) := by
  rcases a with (B | ⟨B, (k | i)⟩ | ⟨S, (k | i)⟩ | ⟨S, (k | i)⟩) | S <;>
    simp only [SAt.roleAt] at h <;> (try split_ifs at h) <;> simp_all

theorem nv_loopOK : ∀ oc ∈ O3, LoopOK Lr3 oc := by
  intro oc hoc
  simp only [O3, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · refine ⟨fun j hj => by simp [eqVars] at hj, fun a ha j R hR hL => ?_, fun R hR => ?_⟩
    · rcases roleAt_some hR with rfl | rfl <;> simp at ha
    · simp at hR; simp [Lr3, hR]
  · refine ⟨fun j hj => by simp [eqVars] at hj, fun a ha j R hR hL => ?_, fun R hR => by simp at hR⟩
    rcases roleAt_some hR with rfl | rfl <;> simp at ha
    simp_all [Lr3]
  · refine ⟨fun j hj => by simp [eqVars] at hj, fun a ha j R hR hL => ?_, fun R hR => by simp at hR⟩
    rcases roleAt_some hR with rfl | rfl <;> simp at ha
  · refine ⟨fun j hj => ng4 j ?_, fun a ha j R hR hL => ng4 j ?_, fun R hR => by simp at hR⟩
    · simp [eqVars, tvar] at hj; omega
    · rcases roleAt_some hR with rfl | rfl <;> simp at ha
      omega

theorem nv_guarded : ∀ oc ∈ O3, oc.Guarded := by
  intro oc hoc
  simp only [O3, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun q hq j hj => by simp at hq⟩
    · simp at ha; subst ha; rfl
    · simp at ha; rcases ha with rfl | rfl <;> simp [SAt.var?, OA.term?] at hj
  · refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun q hq j hj => by simp at hq⟩
    · simp at ha; rcases ha with rfl | rfl <;> rfl
    · simp at ha
      rcases ha with rfl | rfl | rfl <;> simp [SAt.var?, OA.term?] at hj <;> subst hj <;>
        exact ⟨.o (.out 0 (.z 0)), by simp, rfl⟩
  · refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun q hq j hj => by simp at hq⟩
    · simp at ha; subst ha; rfl
    · simp at ha; rcases ha with rfl | rfl <;> simp [SAt.var?, OA.term?] at hj
  · have g : ∀ j, (j = 0 ∨ j = 1) → ∃ g ∈ c4.body, g.guards j := by
      rintro j (rfl | rfl)
      · exact ⟨.o (.out 1 (.z 0)), by simp, rfl⟩
      · exact ⟨.o (.out 1 (.z 1)), by simp, rfl⟩
    refine ⟨fun a ha => ?_, fun a ha j hj => g j ?_, fun q hq j hj => g j ?_⟩
    · simp at ha; rcases ha with rfl | rfl | rfl <;> rfl
    · simp at ha
      rcases ha with rfl | rfl | rfl <;> simp [SAt.var?, OA.term?] at hj <;> omega
    · simp at hq; subst hq; simp at hj; omega

theorem nv_ineq : IneqOKS O3 := by
  intro oc hoc q hq
  simp only [O3, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl <;> simp at hq

theorem nv_entails3 : SEntailsE O3 0 2 := by
  intro D I hI d hA
  have hr : I.role 0 d d := by
    rcases hI ⟨[.o (.cx 0)], [.self 0], [], []⟩ (by simp) d (fun _ => d)
        (by simpa [holdsS, holdsO] using hA) with
      ⟨a, ha, hh⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
    · simp at ha; subst ha; exact hh
    · simp at hq
    · simp at hq
  rcases hI ⟨[.o (.cx 0), .o (.out 0 (.z 0))], [.o (.cn 2 (.z 0))], [], []⟩ (by simp) d
      (fun _ => d) (by
        intro a ha; simp at ha
        rcases ha with rfl | rfl
        · simpa [holdsS, holdsO] using hA
        · simpa [holdsS, holdsO, evalO] using hr) with ⟨a, ha, hh⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
  · simp at ha; subst ha; simpa [holdsS, holdsO, evalO] using hh
  · simp at hq
  · simp at hq

/-- **Self with a functional role, read off one run.** -/
theorem nv_selfE_entails (fr : GF (elimSE O3) → ℕ) (rid : GR (elimSE O3) → ℕ)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) :
    PClause.bot ∈ saturateE (rustSetupE (finLE (elimSE O3) Finset.univ) fr rid)
        (.inl (some (pull Finset.univ (.inl 0)))) ∨
      unitG (.p (.c (pull Finset.univ (.inl 2))) none) ∈
        saturateE (rustSetupE (finLE (elimSE O3) Finset.univ) fr rid)
          (.inl (some (pull Finset.univ (.inl 0)))) := by
  rw [km_selfE_entails_iff nv_loopOK nv_guarded nv_ineq (Finset.subset_univ _) hfr hrid
    (Finset.mem_univ _) (Finset.mem_univ _)]
  exact nv_entails3

/-- The hypotheses on `fr` and `rid` are met. -/
theorem nv_selfE_inj : ∃ (fr : GF (elimSE O3) → ℕ) (rid : GR (elimSE O3) → ℕ),
    Function.Injective fr ∧ Function.Injective rid :=
  ⟨fun x => (Fintype.equivFin _ x : ℕ), fun x => (Fintype.equivFin _ x : ℕ),
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h),
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)⟩

end ContextCalculus.CBAlg.NVFrontSelfE
