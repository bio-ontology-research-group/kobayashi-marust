import ContextCalculus.CBAlg.AtLeastGround

/-!
# Non-vacuity of the at-least theorems on the ground route

* `nv_atl_bot`: `A ⊑ ≥ 2 r.B`, `B ⊑ ⊥`, ABox `A(a)`.  Every hypothesis of
  `km_atl_abox_run_consistent` holds; the ontology is inconsistent, so the
  ground context of the engine's run on KM's clauses without the inequation
  clause holds the empty clause.
* `nv_atl_entails`: `A ⊑ ≥ 2 r.B`, `∃ r.B ⊑ C`, ABox `A(a)`.  Every
  hypothesis of `km_atl_abox_run_entails` holds and `A ⊑ C` is entailed, so
  the run reports it.
* `nv_atl_neOnly`: the clause list of the examples has an inequation clause
  (so `dropNe` removes something) and meets `NeOnly`.
-/

namespace ContextCalculus.CBAlg.AtLeastGround.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontCard EqGlobal FrontSRIQ FrontQG
  FrontABox AboxSep Ground GroundSRI AtLeastGround

attribute [local irreducible] Ground.gsaturate Ground.grun

/-- `A = 0`, `B = 1`, `C = 2`; one role, one individual. -/
abbrev nX : List (CAxG (Fin 3) Unit) := [.atLeast 2 (.atom 0) (.name ()) (.atom 1)]
abbrev nAb : ABox (Fin 3) Unit Unit := ⟨[(.atom 0, ())], []⟩
abbrev oBot : List (Axiom (Fin 3) Unit) := [.sub (.atom 1) .bot]
abbrev oEx : List (Axiom (Fin 3) Unit) := [.sub (.ex (.name ()) (.atom 1)) (.atom 2)]
abbrev nIntro : Concept (Fin 3) Unit → Bool := fun _ => false

theorem n_atl : AtLeastOnly nX := by
  intro ax hax; simp only [List.mem_singleton] at hax; exact ⟨_, _, _, _, hax⟩

theorem n_cg : ∀ ax ∈ nX, CovG [] ax := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial, trivial⟩

theorem n_ng : ∀ ax ∈ nX, NegG nIntro ax := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩

theorem n_ab : ABoxOK ([] : List Unit) nAb := by
  refine ⟨fun p hp => ?_, fun p hp => by simp at hp⟩
  simp only [List.mem_singleton] at hp; subst hp; trivial

theorem cov_bot : Covers oBot [] := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩

theorem neg_bot : NegCover nIntro oBot := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; trivial

theorem cov_ex : Covers oEx [] := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem neg_ex : NegCover nIntro oEx := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact (trivial : True)

/-- Two different successors in `B` at the asserted individual. -/
theorem als_at {D : Type} {I : DInterp (Fin 3) Unit D} {ind : Unit → D} {O : List (Axiom (Fin 3) Unit)}
    (h : SModelGA I ind O nX ⟨[], []⟩ nAb []) : ∃ e, I.role () (ind ()) e ∧ I.conc 1 e := by
  have hA : I.conc 0 (ind ()) := h.2.1 _ (List.mem_singleton_self _)
  obtain ⟨s, -, hs⟩ := h.1.1.2 _ (List.mem_singleton_self _) (ind ()) hA
  exact ⟨s 0, (hs 0).1, (hs 0).2⟩

theorem s_inconsistent : ¬ SGConsistentA oBot nX ⟨[], []⟩ nAb [] := by
  rintro ⟨D, I, ind, h⟩
  obtain ⟨e, -, hB⟩ := als_at h
  exact h.1.1.1 _ (List.mem_singleton_self _) e hB

theorem s_entails : SGEntailsA oEx nX ⟨[], []⟩ nAb [] 0 2 := by
  intro D I ind h d hA
  obtain ⟨s, -, hs⟩ := h.1.1.2 _ (List.mem_singleton_self _) d hA
  exact h.1.1.1 _ (List.mem_singleton_self _) d ⟨s 0, (hs 0).1, (hs 0).2⟩

/-- **The run on the inconsistent example holds the empty clause in its
ground context.** -/
theorem nv_atl_bot :
    PClause.bot ∈ (kmGRun (dropNe (trQA nIntro oBot [] nX nAb)) (trAQ nAb) (namesE (Fin 3) Unit)
      (fun _ => 0) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ _ => False)).1 := by
  by_contra h
  exact s_inconsistent ((km_atl_abox_run_consistent rfl rfl n_atl cov_bot neg_bot n_cg n_ng n_ab
    (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- **The run on the second example reports `A ⊑ C`.** -/
theorem nv_atl_entails :
    let R := kmGRun (dropNe (trQA nIntro oEx [] nX nAb)) (trAQ nAb) (namesE (Fin 3) Unit)
      (fun _ => 0) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ _ => False)
    PClause.bot ∈ R.1 ∨ PClause.bot ∈ R.2 (.inl (some (pull _ (.inl 0)))) ∨
      unitC (.cx (pull _ (.inl 2))) ∈ R.2 (.inl (some (pull _ (.inl 0)))) :=
  (km_atl_abox_run_entails rfl rfl n_atl cov_ex neg_ex n_cg n_ng n_ab
    (fun _ h => h) (fun _ _ _ h _ => h) 0 2).1 s_entails

/-- **The examples' clauses have an inequation clause, and meet `NeOnly`.** -/
theorem nv_atl_neOnly :
    (∃ oc ∈ trQA nIntro oBot [] nX nAb, oc.hne ≠ []) ∧ NeOnly (trQA nIntro oBot [] nX nAb) := by
  refine ⟨⟨⟨[.cx (qn (.atom 0))], [], [], [(.f (.inr (0, 0)), .f (.inr (0, 1)))]⟩, ?_, by simp⟩,
    trQA_neOnly n_atl nAb⟩
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  simp [cardG, cardClG, atLeastCl, pairs]

end ContextCalculus.CBAlg.AtLeastGround.NV
