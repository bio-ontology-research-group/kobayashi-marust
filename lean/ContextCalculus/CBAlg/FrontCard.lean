import ContextCalculus.CBAlg.EqGlobal

/-!
# KM's clauses for number restrictions and functional roles

A model of the cardinality cases of `Clausifier::define`
(engine/src/frontend/normalise.rs, default options: no native cardinality
rules, no colouring) for a definer `q` of a number restriction over a role
`R` and a filler name `C`:

* `q ⊑ ≥ n R.C` (`AtLeast`): `q(x) → R(x,f_i(x))`, `q(x) → C(f_i(x))` for
  `i < n`, and `q(x) ∧ f_i(x) ≈ f_j(x) → ⊥` for `i < j` (a head inequation);
* `≥ n R.C ⊑ q` (the recognition clause, `n ≠ 1`):
  `⋀_{i<n} R(x,z_i) ∧ C(z_i) → q(x) ∨ ⋁_{i<j} z_i ≈ z_j`;
* `q ⊑ ≤ n R.C` (`AtMost`):
  `q(x) ∧ ⋀_{i≤n} R(x,z_i) ∧ C(z_i) → ⋁_{i<j} z_i ≈ z_j`;
* `FunctionalObjectProperty(R)`: `R(x,z_0) ∧ R(x,z_1) → z_0 ≈ z_1`.

Proved: the clauses hold in an interpretation exactly when the definer's
restriction holds (`atLeast_sound` and `atLeast_skolem` for the Skolemised
`≥`, `atLeastRec_iff`, `atMost_iff`, `functional_iff`), and every clause meets
the side conditions of `EqGlobal.completenessE` (`GuardedE`; `IneqOK` for
the `≥` clauses: each head inequation's Skolem terms are created by the
clauses `q(x) → R(x,f_i(x))` under the same body).
-/

namespace ContextCalculus.CBAlg.FrontCard

open ContextCalculus.CBAlg ContextCalculus.CBAlg.EqGlobal

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-! ## Semantics of number restrictions -/

section Sem

variable {D : Type} (I : Interp F Con Rol D)

/-- `d ∈ ≥ n R.C`: `n` pairwise distinct `R`-successors in `C`. -/
def AtLeastS (n : ℕ) (R : Rol) (C : Con) (d : D) : Prop :=
  ∃ s : Fin n → D, Function.Injective s ∧ ∀ i, I.role R d (s i) ∧ I.conc C (s i)

/-- `d ∈ ≤ n R.C`: no `n + 1` pairwise distinct `R`-successors in `C`. -/
def AtMostS (n : ℕ) (R : Rol) (C : Con) (d : D) : Prop :=
  ∀ s : Fin (n + 1) → D, (∀ i, I.role R d (s i) ∧ I.conc C (s i)) → ¬ Function.Injective s

end Sem

/-! ## The clauses -/

/-- Pairs `i < j` below `n`. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => if i < j then [(i, j)] else []))

theorem mem_pairs {n : ℕ} {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', j', h⟩
    split_ifs at h with hlt
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact hlt
    · simp at h
  · intro h; exact ⟨i, j, by simp [h]⟩

/-- The forward clauses of `q ⊑ ≥ n R.C`, with Skolem symbols `sk i`. -/
def atLeastCl (q C : Con) (R : Rol) (n : ℕ) (sk : Fin n → F) : List (OClauseE F Con Rol) :=
  (List.finRange n).flatMap (fun i =>
    [⟨[.cx q], [.out R (.f (sk i))], [], []⟩, ⟨[.cx q], [.cn C (.f (sk i))], [], []⟩]) ++
  (pairs n).map (fun p => ⟨[.cx q], [], [], [(.f (sk p.1), .f (sk p.2))]⟩)

/-- The body `⋀_{i<n} R(x,z_i) ∧ C(z_i)`. -/
def succBody (C : Con) (R : Rol) (n : ℕ) : List (OA F Con Rol) :=
  (List.finRange n).flatMap (fun i : Fin n => [.out R (.z i.val), .cn C (.z i.val)])

/-- The equations `⋁_{i<j<n} z_i ≈ z_j`. -/
def zEqs (n : ℕ) : List (OT F × OT F) := (pairs n).map (fun p => (.z p.1.val, .z p.2.val))

/-- The recognition clause of `≥ n R.C ⊑ q`. -/
def atLeastRec (q C : Con) (R : Rol) (n : ℕ) : OClauseE F Con Rol :=
  ⟨succBody C R n, [.cx q], zEqs n, []⟩

/-- The clause of `q ⊑ ≤ n R.C`. -/
def atMostCl (q C : Con) (R : Rol) (n : ℕ) : OClauseE F Con Rol :=
  ⟨.cx q :: succBody C R (n + 1), [], zEqs (n + 1), []⟩

/-- The clause of `FunctionalObjectProperty(R)`. -/
def functionalCl (R : Rol) : OClauseE F Con Rol :=
  ⟨[.out R (.z 0), .out R (.z 1)], [], [(.z 0, .z 1)], []⟩

theorem mem_succBody {C : Con} {R : Rol} {n : ℕ} {a : OA F Con Rol} :
    a ∈ succBody C R n ↔ ∃ i : Fin n, a = .out R (.z i) ∨ a = .cn C (.z i) := by
  constructor
  · intro h
    obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact List.mem_flatMap.2 ⟨i, List.mem_finRange _, by rcases h with rfl | rfl <;> simp⟩

/-! ## Meaning of the clauses -/

section Meaning

variable {D : Type} (I : Interp F Con Rol D)

/-- The forward `≥` clauses force `n` distinct successors (the Skolem
values). -/
theorem atLeast_sound {q C : Con} {R : Rol} {n : ℕ} {sk : Fin n → F}
    (hm : ModelE I (atLeastCl q C R n sk)) : ∀ d, I.conc q d → AtLeastS I n R C d := by
  intro d hq
  have hbody : ∀ e : ℕ → D, ∀ a ∈ [OA.cx q], holdsO I d e a := by
    intro e a ha; simp only [List.mem_singleton] at ha; subst ha; exact hq
  refine ⟨fun i => I.fn (sk i) d, fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
  · by_contra hne
    have key : ∀ a b : Fin n, a < b → I.fn (sk a) d ≠ I.fn (sk b) d := by
      intro a b hab
      rcases hm _ (List.mem_append_right _ (List.mem_map.2 ⟨(a, b), mem_pairs.2 hab, rfl⟩))
        d (fun _ => d) (hbody _) with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨p, hp, hpt⟩
      · cases h
      · cases h
      · simp only [List.mem_singleton] at hp; subst hp; exact hpt
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · rcases hm _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
      List.mem_cons_self ..⟩)) d (fun _ => d) (hbody _) with ⟨a, ha, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · simp only [List.mem_singleton] at ha; subst ha; exact h
    · cases h
    · cases h
  · rcases hm _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
      List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)) d (fun _ => d) (hbody _) with
      ⟨a, ha, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · simp only [List.mem_singleton] at ha; subst ha; exact h
    · cases h
    · cases h

open Classical in
/-- Skolemisation: an interpretation in which `q ⊑ ≥ n R.C` holds becomes a
model of the forward clauses by choosing the Skolem values; concepts, roles
and the other Skolem functions are unchanged. -/
theorem atLeast_skolem {q C : Con} {R : Rol} {n : ℕ} {sk : Fin n → F}
    (hsk : Function.Injective sk) (hsem : ∀ d, I.conc q d → AtLeastS I n R C d) :
    ∃ I' : Interp F Con Rol D, I'.conc = I.conc ∧ I'.role = I.role ∧
      (∀ g, (∀ i, sk i ≠ g) → I'.fn g = I.fn g) ∧ ModelE I' (atLeastCl q C R n sk) := by
  let wit : D → Fin n → D := fun d =>
    if h : AtLeastS I n R C d then Classical.choose h else fun _ => d
  have hwit : ∀ d, I.conc q d → Function.Injective (wit d) ∧
      ∀ i, I.role R d (wit d i) ∧ I.conc C (wit d i) := by
    intro d hq
    have h := hsem d hq
    simp only [wit, dif_pos h]
    exact Classical.choose_spec h
  let I' : Interp F Con Rol D := ⟨I.conc, I.role, fun g d =>
    if h : ∃ i, sk i = g then wit d (Classical.choose h) else I.fn g d⟩
  have hfn : ∀ i d, I'.fn (sk i) d = wit d i := by
    intro i d
    have h : ∃ i', sk i' = sk i := ⟨i, rfl⟩
    show (if h : ∃ i', sk i' = sk i then wit d (Classical.choose h) else I.fn (sk i) d) = _
    rw [dif_pos h, hsk (Classical.choose_spec h)]
  refine ⟨I', rfl, rfl, fun g hg => funext fun d => ?_, ?_⟩
  · show (if h : ∃ i, sk i = g then wit d (Classical.choose h) else I.fn g d) = _
    rw [dif_neg (fun ⟨i, hi⟩ => hg i hi)]
  intro oc hoc d e hbody
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    have hq : I.conc q d := hbody (.cx q) (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact List.mem_singleton_self _)
    obtain ⟨-, hw⟩ := hwit d hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine Or.inl ⟨_, List.mem_singleton_self _, ?_⟩
      show I.role R d (I'.fn (sk i) d)
      rw [hfn]; exact (hw i).1
    · refine Or.inl ⟨_, List.mem_singleton_self _, ?_⟩
      show I.conc C (I'.fn (sk i) d)
      rw [hfn]; exact (hw i).2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have hq : I.conc q d := hbody (.cx q) (List.mem_singleton_self _)
    obtain ⟨hinj, -⟩ := hwit d hq
    refine Or.inr (Or.inr ⟨_, List.mem_singleton_self _, ?_⟩)
    show I'.fn (sk p.1) d ≠ I'.fn (sk p.2) d
    rw [hfn, hfn]
    intro heq
    exact absurd (hinj heq) (ne_of_lt (mem_pairs.1 hp))

/-- An assignment of the neighbour variables from a tuple. -/
def tup {n : ℕ} (d : D) (s : Fin n → D) : ℕ → D := fun k => if h : k < n then s ⟨k, h⟩ else d

theorem tup_fin {n : ℕ} (d : D) (s : Fin n → D) (i : Fin n) : tup d s i = s i := by
  simp [tup]

theorem succBody_holds {C : Con} {R : Rol} {n : ℕ} (d : D) (e : ℕ → D) :
    (∀ a ∈ succBody C R n, holdsO I d e a) ↔ ∀ i : Fin n, I.role R d (e i) ∧ I.conc C (e i) := by
  constructor
  · intro h i
    exact ⟨h _ (mem_succBody.2 ⟨i, Or.inl rfl⟩), h _ (mem_succBody.2 ⟨i, Or.inr rfl⟩)⟩
  · intro h a ha
    obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha
    · exact (h i).1
    · exact (h i).2

theorem zEqs_holds {n : ℕ} (d : D) (e : ℕ → D) :
    (∃ p ∈ (zEqs n : List (OT F × OT F)), evalO I d e p.1 = evalO I d e p.2) ↔
      ∃ i j : Fin n, i < j ∧ e i = e j := by
  simp only [zEqs, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p.1, p.2, mem_pairs.1 hp, h⟩
  · rintro ⟨i, j, hij, h⟩; exact ⟨_, ⟨(i, j), mem_pairs.2 hij, rfl⟩, h⟩

theorem not_inj_iff {n : ℕ} (s : Fin n → D) :
    ¬ Function.Injective s ↔ ∃ i j : Fin n, i < j ∧ s i = s j := by
  constructor
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, hij, hne⟩ := h
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', hij⟩
    · exact ⟨j, i, h', hij.symm⟩
  · rintro ⟨i, j, hij, h⟩ hinj
    exact absurd (hinj h) (ne_of_lt hij)

/-- **The recognition clause means `≥ n R.C ⊑ q`.** -/
theorem atLeastRec_iff {q C : Con} {R : Rol} {n : ℕ} :
    ModelE I [atLeastRec q C R n] ↔ ∀ d, AtLeastS I n R C d → I.conc q d := by
  constructor
  · rintro hm d ⟨s, hinj, hs⟩
    rcases hm _ (List.mem_singleton_self _) d (tup d s)
        ((succBody_holds I d _).2 (fun i => by rw [tup_fin]; exact hs i)) with
      ⟨a, ha, h⟩ | ⟨p, hp, h⟩ | ⟨_, h, _⟩
    · simp only [atLeastRec, List.mem_singleton] at ha; subst ha; exact h
    · obtain ⟨i, j, hij, he⟩ := (zEqs_holds I d (tup d s)).1 ⟨p, hp, h⟩
      rw [tup_fin, tup_fin] at he
      exact absurd (hinj he) (ne_of_lt hij)
    · cases h
  · intro h oc hoc d e hbody
    simp only [List.mem_singleton] at hoc; subst hoc
    have hb := (succBody_holds I d e).1 hbody
    by_cases hinj : Function.Injective (fun i : Fin n => e i)
    · exact Or.inl ⟨.cx q, List.mem_singleton_self _, h d ⟨_, hinj, hb⟩⟩
    · obtain ⟨i, j, hij, he⟩ := (not_inj_iff _).1 hinj
      exact Or.inr (Or.inl ((zEqs_holds I d e).2 ⟨i, j, hij, he⟩))

/-- **The `≤` clause means `q ⊑ ≤ n R.C`.** -/
theorem atMost_iff {q C : Con} {R : Rol} {n : ℕ} :
    ModelE I [atMostCl q C R n] ↔ ∀ d, I.conc q d → AtMostS I n R C d := by
  constructor
  · intro hm d hq s hs hinj
    rcases hm _ (List.mem_singleton_self _) d (tup d s) (by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hq
        · exact (succBody_holds I d _).2 (fun i => by rw [tup_fin]; exact hs i) a ha) with
      ⟨_, h, _⟩ | ⟨p, hp, h⟩ | ⟨_, h, _⟩
    · cases h
    · obtain ⟨i, j, hij, he⟩ := (zEqs_holds I d (tup d s)).1 ⟨p, hp, h⟩
      rw [tup_fin, tup_fin] at he
      exact absurd (hinj he) (ne_of_lt hij)
    · cases h
  · intro h oc hoc d e hbody
    simp only [List.mem_singleton] at hoc; subst hoc
    have hq : I.conc q d := hbody (.cx q) (List.mem_cons_self ..)
    have hb := (succBody_holds I d e).1 (fun a ha => hbody a (List.mem_cons_of_mem _ ha))
    obtain ⟨i, j, hij, he⟩ := (not_inj_iff _).1 (h d hq (fun i => e i) hb)
    exact Or.inr (Or.inl ((zEqs_holds I d e).2 ⟨i, j, hij, he⟩))

/-- **The functionality clause means that `R` is functional.** -/
theorem functional_iff {R : Rol} :
    ModelE I [functionalCl (F := F) (Con := Con) R] ↔
      ∀ d e₁ e₂, I.role R d e₁ → I.role R d e₂ → e₁ = e₂ := by
  constructor
  · intro hm d e₁ e₂ h₁ h₂
    rcases hm _ (List.mem_singleton_self _) d (fun k => if k = 0 then e₁ else e₂) (by
        intro a ha
        simp only [functionalCl, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl
        · exact h₁
        · exact h₂) with ⟨_, h, _⟩ | ⟨p, hp, h⟩ | ⟨_, h, _⟩
    · cases h
    · simp only [functionalCl, List.mem_singleton] at hp; subst hp; exact h
    · cases h
  · intro h oc hoc d e hbody
    simp only [List.mem_singleton] at hoc; subst hoc
    refine Or.inr (Or.inl ⟨_, List.mem_singleton_self _, ?_⟩)
    exact h d _ _ (hbody _ (List.mem_cons_self ..))
      (hbody _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

end Meaning

/-! ## Side conditions of the completeness theorem -/

theorem atLeastCl_guarded {q C : Con} {R : Rol} {n : ℕ} {sk : Fin n → F} :
    ∀ oc ∈ atLeastCl q C R n sk, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [OA.hasF, OA.term?]
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    refine ⟨?_, ?_, ?_⟩ <;> simp [OA.hasF, OA.term?]

/-- The `≥` clauses meet `IneqOK`: each head inequation's Skolem terms are
created by `q(x) → R(x,f_i(x))`. -/
theorem atLeastCl_ineq {q C : Con} {R : Rol} {n : ℕ} {sk : Fin n → F} {O : List (OClauseE F Con Rol)}
    (hsub : ∀ oc ∈ atLeastCl q C R n sk, oc ∈ O) :
    ∀ oc ∈ atLeastCl q C R n sk, ∀ p ∈ oc.hne, Creates O oc p.1 ∧ Creates O oc p.2 := by
  have hcr : ∀ i : Fin n, ∀ oc : OClauseE F Con Rol, oc.body = [.cx q] →
      Creates O oc (.f (sk i)) := by
    intro i oc hb
    refine ⟨⟨[.cx q], [.out R (.f (sk i))], [], []⟩, hsub _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_cons_self ..⟩)), ?_, rfl, rfl,
      _, rfl, rfl⟩
    intro a ha; rw [hb]; exact ha
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp at hp
  · obtain ⟨p', -, rfl⟩ := List.mem_map.1 h
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hcr p'.1 _ rfl, hcr p'.2 _ rfl⟩

theorem atLeastRec_guarded {q C : Con} {R : Rol} {n : ℕ} :
    GuardedE (atLeastRec (F := F) q C R n) := by
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun p hp j hj => ?_⟩
  · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha <;> rfl
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha <;>
        simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;> subst hj <;>
        exact ⟨_, mem_succBody.2 ⟨i, Or.inl rfl⟩, rfl⟩
    · simp only [atLeastRec, List.mem_singleton] at ha; subst ha; cases hj
  · simp only [atLeastRec, List.append_nil, zEqs, List.mem_map] at hp
    obtain ⟨p', -, rfl⟩ := hp
    rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
    · exact ⟨_, mem_succBody.2 ⟨p'.1, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, mem_succBody.2 ⟨p'.2, Or.inl rfl⟩, rfl⟩

theorem atMostCl_guarded {q C : Con} {R : Rol} {n : ℕ} :
    GuardedE (atMostCl (F := F) q C R n) := by
  refine ⟨fun a ha => ?_, fun a ha j hj => ?_, fun p hp j hj => ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · rfl
    · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha <;> rfl
  · simp only [atMostCl, List.append_nil] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · cases hj
    · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha <;>
        simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;> subst hj <;>
        exact ⟨_, List.mem_cons_of_mem _ (mem_succBody.2 ⟨i, Or.inl rfl⟩), rfl⟩
  · simp only [atMostCl, List.append_nil, zEqs, List.mem_map] at hp
    obtain ⟨p', -, rfl⟩ := hp
    rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
    · exact ⟨_, List.mem_cons_of_mem _ (mem_succBody.2 ⟨p'.1, Or.inl rfl⟩), rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (mem_succBody.2 ⟨p'.2, Or.inl rfl⟩), rfl⟩

theorem functionalCl_guarded {R : Rol} : GuardedE (functionalCl (F := F) (Con := Con) R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [functionalCl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  · intro a ha j hj
    simp only [functionalCl, List.append_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;>
      subst hj
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  · intro p hp j hj
    simp only [functionalCl, List.append_nil, List.mem_singleton] at hp
    subst hp
    rcases hj with hj | hj <;> simp only [OT.z.injEq] at hj <;> subst hj
    · exact ⟨_, List.mem_cons_self .., rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩

end ContextCalculus.CBAlg.FrontCard
