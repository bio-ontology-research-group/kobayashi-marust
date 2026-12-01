import ContextCalculus.CBAlg.NomShrink

/-!
# Non-vacuity of `NomShrink`

KM's clauses for `∃r.{o} ⊑ C`, `C ⊑ ⊥` with the ABox `r(a, o)` (probe
`s35_probes/n2` without the at-least part): the definer `Q` of `∃r.{o}` in
both directions, `Q(x) → r(x, f(x))`, `Q(x) → N(f(x))`,
`N(y) ∧ r(x, y) → Q(x)`, `Q(x) → C(x)`, `C(x) → ⊥`, with DL7 `N(o)` and the
fact `r(a, o)`.  `N` occurs in a head (`Q(x) → N(f(x))`), so the old check
of `ineqdrop.rs` declined.

* `nv_safe`: every clause and fact is safe for the shrink data `pin N = o`,
  `exd Q = (r, o)`, `skf f = Q`; the clauses meet `NeOnly` and are guarded.
* `nv_pin_bot`: the ontology with DL8 is inconsistent, so the ground
  context of the engine's run on the clauses (no DL8) holds the empty
  clause (`km_pin_run_consistent`).
* `nv_old_fails`: the old condition fails (`N` in a clause head).
-/

namespace ContextCalculus.CBAlg.NomShrink.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal Ground GroundSRI AtLeastGround NomShrink

attribute [local irreducible] Ground.gsaturate Ground.grun

/-- Names: `N = 0`, `Q = 1`, `C = 2`; one role, one Skolem function;
individuals `a = 0`, `o = 1`. -/
abbrev Cl := OClauseE (Fin 1) (Fin 3) (Fin 1)

def c1 : Cl := ⟨[.cx 1], [.out 0 (.f 0)], [], []⟩
def c2 : Cl := ⟨[.cx 1], [.cn 0 (.f 0)], [], []⟩
def c3 : Cl := ⟨[.cn 0 (.z 0), .out 0 (.z 0)], [.cx 1], [], []⟩
def c4 : Cl := ⟨[.cx 1], [.cx 2], [], []⟩
def c5 : Cl := ⟨[.cx 2], [], [], []⟩

def nS : List Cl := [c1, c2, c3, c4, c5]
def nA : List (GA (Fin 1) (Fin 3) (Fin 1) (Fin 2)) := [.c 0 (.i 1), .r 0 (.i 0) (.i 1)]
def nNoms : List (Fin 3 × Fin 2) := [(0, 1)]

def nPin : Fin 3 → Option (Fin 2) := fun B => if B = 0 then some 1 else none
def nExd : Fin 3 → Option (Fin 1 × Fin 2) := fun B => if B = 1 then some (0, 1) else none
def nSkf : Fin 1 → Option (Fin 3) := fun _ => some 1

theorem n_safeC : ∀ oc ∈ nS, SafeC nPin nExd nSkf nA oc := by
  intro oc hoc
  simp only [nS, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun a ha => ?_, fun q hq => by simp [c1] at hq, fun a ha => ?_⟩
    · simp only [c1, List.mem_singleton] at ha; subst ha; intro t ht; cases ht
    · simp only [c1, List.mem_singleton] at ha; subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, 1, 0, rfl, rfl, rfl, by simp [c1]⟩)))
  · refine ⟨fun a ha => ?_, fun q hq => by simp [c2] at hq, fun a ha => ?_⟩
    · simp only [c2, List.mem_singleton] at ha; subst ha; intro t ht; cases ht
    · simp only [c2, List.mem_singleton] at ha; subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, 0, 1, 0, 0, rfl, rfl, rfl, by simp [c2], rfl, rfl,
        by simp [nA]⟩)))
  · refine ⟨fun a ha => ?_, fun q hq => by simp [c3] at hq, fun a ha => ?_⟩
    · simp only [c3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
      · intro t ht; simp only [OA.tm, Option.some.injEq] at ht; subst ht; simp [SkT]
    · simp only [c3, List.mem_singleton] at ha; subst ha
      exact Or.inr (Or.inr (Or.inl ⟨1, 0, 1, rfl, rfl, rfl, 0, 0, rfl, by simp [c3], by simp [c3]⟩))
  · refine ⟨fun a ha => ?_, fun q hq => by simp [c4] at hq, fun a ha => ?_⟩
    · simp only [c4, List.mem_singleton] at ha; subst ha; intro t ht; cases ht
    · simp only [c4, List.mem_singleton] at ha; subst ha
      refine Or.inl ⟨fun t ht => (by cases ht), fun B hB => ?_⟩
      simp only [OA.con, Option.some.injEq] at hB; subst hB
      simp [Shrunk, nPin, nExd]
  · refine ⟨fun a ha => ?_, fun q hq => by simp [c5] at hq, fun a ha => by simp [c5] at ha⟩
    simp only [c5, List.mem_singleton] at ha; subst ha; intro t ht; cases ht

theorem n_safeF : ∀ a ∈ nA, SafeF nPin nExd nSkf a := by
  intro a ha
  simp only [nA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨by simp [SkG], Or.inr ⟨1, rfl, rfl, rfl⟩⟩
  · exact ⟨(by simp [SkG]), (by simp [SkG])⟩

theorem n_neOnly : NeOnly nS := by
  intro oc hoc
  simp only [nS, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun q hq => by cases hq⟩

theorem n_guarded : ∀ oc ∈ nS, GuardedE oc := by
  intro oc hoc
  simp only [nS, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, fun p hp => ?_⟩ <;>
    simp_all [c1, c2, c3, c4, c5, OA.hasF, OA.term?, OA.guards]

theorem n_ind : ∀ a ∈ nA, IndAtom a := by
  intro a ha
  simp only [nA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> trivial

theorem n_noms : ∀ p ∈ nNoms, nPin p.1 = some p.2 := by
  intro p hp; simp only [nNoms, List.mem_singleton] at hp; subst hp; rfl

/-- **Every hypothesis holds.** -/
theorem nv_safe : (∀ oc ∈ nS, SafeC nPin nExd nSkf nA oc) ∧ (∀ a ∈ nA, SafeF nPin nExd nSkf a) ∧
    NeOnly nS ∧ (∀ oc ∈ nS, GuardedE oc) ∧ (∀ a ∈ nA, IndAtom a) :=
  ⟨n_safeC, n_safeF, n_neOnly, n_guarded, n_ind⟩

theorem n_inconsistent : ¬ ConsistentP nNoms nS nA := by
  rintro ⟨D, J, ind, hJ, -⟩
  have hN : J.conc 0 (ind 1) := hJ.2 (.c 0 (.i 1)) (by simp [nA])
  have hr : J.role 0 (ind 0) (ind 1) := hJ.2 (.r 0 (.i 0) (.i 1)) (by simp [nA])
  have hQ : J.conc 1 (ind 0) := by
    rcases hJ.1 c3 (by simp [nS]) (ind 0) (fun _ => ind 1) (by
      intro a ha
      simp only [c3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hN
      · exact hr) with ⟨a, ha, h⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
    · simp only [c3, List.mem_singleton] at ha; subst ha; exact h
    · cases hq
    · cases hq
  have hC : J.conc 2 (ind 0) := by
    rcases hJ.1 c4 (by simp [nS]) (ind 0) (fun _ => ind 0) (by
      intro a ha; simp only [c4, List.mem_singleton] at ha; subst ha; exact hQ) with
      ⟨a, ha, h⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
    · simp only [c4, List.mem_singleton] at ha; subst ha; exact h
    · cases hq
    · cases hq
  rcases hJ.1 c5 (by simp [nS]) (ind 0) (fun _ => ind 0) (by
    intro a ha; simp only [c5, List.mem_singleton] at ha; subst ha; exact hC) with
    ⟨a, ha, -⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
  · cases ha
  · cases hq
  · cases hq

/-- **The engine's ground run on the clauses without DL8 holds the empty
clause.** -/
theorem nv_pin_bot :
    PClause.bot ∈ (kmGRun (dropNe nS) nA (∅ : Finset (Fin 3)) (fun _ => 0) (fun _ => 0)
      (fun _ => false) (fun _ => false) (fun _ _ => False)).1 := by
  by_contra h
  exact n_inconsistent ((km_pin_run_consistent n_neOnly n_guarded n_ind n_noms n_safeC n_safeF
    (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- **The old check of `ineqdrop.rs` fails here**: `N` occurs in the head
of a clause that is not a DL7 fact. -/
theorem nv_old_fails : ∃ oc ∈ nS, (.cn 0 (.f 0) : OA (Fin 1) (Fin 3) (Fin 1)) ∈ oc.head :=
  ⟨c2, by simp [nS], by simp [c2]⟩

end ContextCalculus.CBAlg.NomShrink.NV
