import ContextCalculus.CBAlg.GroundKM

/-!
# Non-vacuity of the ground-context theorems

* `nv_ground_bot`: clauses `A(x) → r(x, f(x))`, `A(x) → B(f(x))`,
  `B(x) → ⊥` (KM's clauses for `A ⊑ ∃r.B`, `B ⊑ ⊥`), ABox `A(a)`.  The
  ontology is inconsistent, so by `km_ground_consistent_iff` the saturated
  ground context of the engine's run holds the empty clause.  The empty
  clause can only arrive by Pred from the successor of `f(a)`, which Succ
  creates: the theorem's hypotheses are met by a run that uses the ground
  rules.
* `nv_ground_consistent`: the same clauses with an empty ABox: consistent,
  so the ground context does not hold the empty clause.
* `nv_abox_run`: the source-level theorem `km_abox_run_consistent` for the
  ALCHI ontology `A ⊑ ⊥` with ABox `A(a)`: every hypothesis holds, and the
  ground context of the run on KM's encoding holds the empty clause.
-/

namespace ContextCalculus.CBAlg.NVGround

open ContextCalculus.CBAlg ContextCalculus.CBAlg.Ground ContextCalculus.PropRes

attribute [local irreducible] ContextCalculus.CBAlg.Ground.gsaturate
  ContextCalculus.CBAlg.Ground.grun

/-- `A = 0`, `B = 1`; one role, one Skolem function, one individual. -/
abbrev nO : List (OClause Unit (Fin 2) Unit) :=
  [⟨[.cx 0], [.out () (.f ())]⟩, ⟨[.cx 0], [.cn 1 (.f ())]⟩, ⟨[.cx 1], []⟩]

abbrev nA : List (GA Unit (Fin 2) Unit Unit) := [.c 0 (.i ())]

theorem nO_guarded : ∀ oc ∈ nO, oc.Guarded := by
  intro oc hoc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl | rfl <;>
    exact ⟨by simp [OA.hasF, OA.term?], by simp [OA.term?]⟩

theorem nA_ind : ∀ a ∈ nA, IndAtom a := by
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha; trivial

theorem nv_inconsistent : ¬ ConsistentA nO nA := by
  rintro ⟨D, I, ind, hM, hA⟩
  have ha : I.conc 0 (ind ()) := hA _ (List.mem_singleton_self _)
  obtain ⟨x, hx, hB⟩ := hM ⟨[.cx 0], [.cn 1 (.f ())]⟩ (by simp) (ind ()) (fun _ => ind ())
    (by simpa [holdsO] using ha)
  simp only [List.mem_singleton] at hx
  subst hx
  obtain ⟨y, hy, -⟩ := hM ⟨[.cx 1], []⟩ (by simp) (I.fn () (ind ())) (fun _ => ind ())
    (by simpa [holdsO, evalO] using hB)
  simp at hy

/-- The engine's run on the example (central strategy, engine order with
arbitrary symbol ranks, an unordered ground context). -/
noncomputable abbrev nRun (A : List (GA Unit (Fin 2) Unit Unit)) :=
  gsaturate (kmG (fun _ => 0) (fun _ => 0) (fun _ => false) (fun _ => false) incomparable
    nO A (fun _ _ => False))

/-- **The ground context of the run holds the empty clause.** -/
theorem nv_ground_bot : PClause.bot ∈ (nRun nA).1 := by
  have := km_ground_consistent_iff (fr := fun _ => 0) (rr := fun _ => 0) (bwd := fun _ => false)
    (fwd := fun _ => false) (ctie := incomparable) nO_guarded (fun _ h => h)
    (fun _ _ _ h _ => h) nA_ind (ordG := fun _ _ => False) (fun _ h => h) (fun _ _ _ h _ => h)
  by_contra h
  exact nv_inconsistent (this.2 h)

theorem nv_consistent_empty : ConsistentA nO ([] : List (GA Unit (Fin 2) Unit Unit)) := by
  refine ⟨Unit, ⟨fun _ _ => False, fun _ _ _ => False, fun _ d => d⟩, fun _ => (), ?_, ?_⟩
  · intro oc hoc d e hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoc
    rcases hoc with rfl | rfl | rfl <;>
      exact absurd (hb _ (List.mem_singleton_self _)) (by simp [holdsO])
  · intro a ha; simp at ha

/-- **With an empty ABox the ground context stays free of the empty
clause.** -/
theorem nv_ground_consistent : PClause.bot ∉ (nRun []).1 :=
  (km_ground_consistent_iff (fr := fun _ => 0) (rr := fun _ => 0) (bwd := fun _ => false)
    (fwd := fun _ => false) (ctie := incomparable) nO_guarded (fun _ h => h)
    (fun _ _ _ h _ => h) (A := []) (fun _ h => by simp at h) (ordG := fun _ _ => False)
    (fun _ h => h) (fun _ _ _ h _ => h)).1 nv_consistent_empty

/-! ## The source-level theorem -/

open ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.FrontABox

abbrev sO : List (Axiom Unit Unit) := [.sub (.atom ()) .bot]
abbrev sAb : ABox Unit Unit Unit := ⟨[(.atom (), ())], []⟩

theorem s_covers : Covers sO [] := by
  intro ax hax
  simp only [List.mem_singleton] at hax
  subst hax
  exact ⟨trivial, trivial⟩

theorem s_negCover : NegCover (fun _ => false) sO := by
  intro ax hax
  simp only [List.mem_singleton] at hax
  subst hax
  trivial

theorem s_aboxOK : ABoxOK ([] : List Unit) sAb := by
  refine ⟨fun p hp => ?_, fun p hp => by simp at hp⟩
  simp only [List.mem_singleton] at hp
  subst hp
  trivial

theorem s_inconsistent : ¬ DConsistentA sO sAb := by
  rintro ⟨D, I, ind, hM, hca, -⟩
  have h1 := hca _ (List.mem_singleton_self _)
  exact hM _ (List.mem_singleton_self _) (ind ()) h1

/-- **The source-level theorem applies**: on KM's encoding of `A ⊑ ⊥` with
`A(a)`, the ground context of the run holds the empty clause. -/
theorem nv_abox_run (fr : FinOf (symsFA (fun _ => false) sO [] sAb) → ℕ)
    (rr : FinOf (symsRA (fun _ => false) sO [] sAb) → ℕ)
    (bwd fwd : FinOf (symsRA (fun _ => false) sO [] sAb) → Bool) :
    PClause.bot ∈ (kmAboxRun fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  exact s_inconsistent ((km_abox_run_consistent s_covers s_negCover s_aboxOK
    (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

end ContextCalculus.CBAlg.NVGround
