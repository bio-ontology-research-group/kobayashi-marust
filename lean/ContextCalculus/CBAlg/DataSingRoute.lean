import ContextCalculus.CBAlg.EqRust
import ContextCalculus.CBAlg.DataSing

/-!
# The CB route declines unguarded clauses (value singletons)

KM's frontend keeps the value singleton clause `v(y₀) ∧ v(y₁) → y₀ ≈ y₁`
(`DataSing.singCl`) for a value it cannot elide. Before the twenty-ninth
session the CB clause reader passed it to the engine, where Hyper matched it
within one context only; probe `s29_probes/v2` lost `A ⊑ ⊥` that way.
The reader now drops, and counts, every clause with a neighbour variable
that no body role atom joins to `x` (reasoner.rs `guarded_neighbours`), so
the route declines such an input (`DROPPED > 0`).

* `nbrGuardB`: the reader's check, as a Boolean function on clauses.
* **`guardedE_iff`**: a clause with Skolem-free body is `GuardedE` (the
  hypothesis of every completeness theorem with equality) iff it passes the
  check.
* **`singCl_declined`**, **`withSing_declined`**: the singleton clause fails
  the check, so a clause set with a kept singleton is declined.
* **`km_reader_entails_iff`**, `km_reader_unsat_iff`,
  `km_reader_consistent_iff`: for every clause set that the reader accepts
  whole (`ReaderOK`), with Skolem-free bodies and `IneqOK`, one run of the
  engine instance (its order, the central strategy) gives exactly the
  answers. So the guard hypothesis of the equality theorems is discharged by
  the route's own admission check, and no input with a kept singleton
  reaches them.
-/

namespace ContextCalculus.CBAlg.DataSingRoute

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal EqProc EqRust

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- `OA.guards` as a Boolean. -/
def guardsB (j : ℕ) : OA F Con Rol → Bool
  | .out _ (.z k) => k == j
  | .inn _ (.z k) => k == j
  | _ => false

theorem guardsB_iff (j : ℕ) (a : OA F Con Rol) : guardsB j a = true ↔ a.guards j := by
  rcases a with _ | _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> simp [guardsB, OA.guards]

/-- A term is fine for the body `b`: a Skolem term, or a neighbour variable
joined to `x` by a role atom of `b`. -/
def okT (b : List (OA F Con Rol)) : OT F → Bool
  | .z j => b.any (guardsB j)
  | .f _ => true

/-- An atom is fine for the body `b`. -/
def okA (b : List (OA F Con Rol)) (a : OA F Con Rol) : Bool :=
  match a.term? with
  | none => true
  | some t => okT b t

/-- **The reader's guard check** (reasoner.rs `guarded_neighbours`): every
neighbour variable of the clause, in an atom or an equation, is joined to
`x` by a body role atom. -/
def nbrGuardB (oc : OClauseE F Con Rol) : Bool :=
  (oc.body ++ oc.head).all (okA oc.body) && (oc.heq ++ oc.hne).all (fun p => okT oc.body p.1 && okT oc.body p.2)

theorem okT_iff {b : List (OA F Con Rol)} {t : OT F} :
    okT b t = true ↔ ∀ j, t = .z j → ∃ g ∈ b, g.guards j := by
  rcases t with j | i
  · simp only [okT, List.any_eq_true, guardsB_iff, OT.z.injEq]
    exact ⟨fun h j' hj => hj ▸ h, fun h => h j rfl⟩
  · simp [okT]

theorem okA_iff {b : List (OA F Con Rol)} {a : OA F Con Rol} :
    okA b a = true ↔ ∀ j, a.term? = some (.z j) → ∃ g ∈ b, g.guards j := by
  unfold okA
  rcases h : a.term? with _ | t
  · simp
  · simp only [Option.some.injEq]
    exact okT_iff

/-- **The check is the guard part of `GuardedE`.** -/
theorem guardedE_iff (oc : OClauseE F Con Rol) :
    GuardedE oc ↔ (∀ a ∈ oc.body, a.hasF = false) ∧ nbrGuardB oc = true := by
  simp only [GuardedE, nbrGuardB, Bool.and_eq_true, List.all_eq_true, okA_iff, okT_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun p hp => ⟨fun j hj => h3 p hp j (.inl hj), fun j hj => h3 p hp j (.inr hj)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun p hp j hj => hj.elim ((h3 p hp).1 j) ((h3 p hp).2 j)⟩

/-- The singleton clause fails the check. -/
theorem singCl_declined (v : Con) : nbrGuardB (DataSing.singCl v : OClauseE F Con Rol) = false := by
  simp [nbrGuardB, DataSing.singCl, okA, OA.term?, okT, guardsB]

/-- The reader accepts the whole clause set. -/
def ReaderOK (O : List (OClauseE F Con Rol)) : Prop := ∀ oc ∈ O, nbrGuardB oc = true

/-- **A clause set with a kept singleton is declined.** -/
theorem withSing_declined (O : List (OClause F Con Rol)) {V : List Con} (hV : V ≠ []) :
    ¬ ReaderOK (DataSing.withSing O V) := by
  intro h
  obtain ⟨v, V', rfl⟩ := List.exists_cons_of_ne_nil hV
  have := h (DataSing.singCl v) (List.mem_append_right _ (by simp))
  rw [singCl_declined] at this
  exact Bool.false_ne_true this

/-- Bodies without Skolem terms (every clause of KM's normal form). -/
def BodyNoF (O : List (OClauseE F Con Rol)) : Prop := ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false

theorem guarded_of_reader {O : List (OClauseE F Con Rol)} (hr : ReaderOK O) (hb : BodyNoF O) :
    ∀ oc ∈ O, GuardedE oc :=
  fun oc hoc => (guardedE_iff oc).2 ⟨hb oc hoc, hr oc hoc⟩

/-- The engine instance meets the procedure's conditions on every clause set
the reader accepts. -/
theorem rustSetupE_wf_of_reader {O : List (OClauseE F Con Rol)} (hr : ReaderOK O) (hb : BodyNoF O)
    {fr : F → ℕ} (hfr : Function.Injective fr) (rid : Rol → ℕ) : (rustSetupE O fr rid).WF :=
  rustSetupE_wf (guarded_of_reader hr hb) hfr rid

section EndToEnd

attribute [local irreducible] saturateE runE

variable [Fintype F] [Fintype Con] [Fintype Rol]
variable {O : List (OClauseE F Con Rol)} {fr : F → ℕ} {rid : Rol → ℕ}

/-- **The route on what its reader accepts, subsumption.** For a clause set
that the CB reader accepts whole, with Skolem-free bodies and `IneqOK`, one
run of the engine instance gives `A ⊑ B` exactly, for every `B`. -/
theorem km_reader_entails_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) (A B : Con) :
    EntailsE O A B ↔
      PClause.bot ∈ saturateE (rustSetupE O fr rid) (.inl (some A)) ∨
        unitG (.p (.c B) none) ∈ saturateE (rustSetupE O fr rid) (.inl (some A)) :=
  kmE_entails_iff_eng (rustSetupE_wf_of_reader hr hb hfr rid) hrid rustSetupE_mx rustSetupE_mxl
    hineq (by rfl) (by rfl) B

theorem km_reader_unsat_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) (A : Con) :
    UnsatE O A ↔ PClause.bot ∈ saturateE (rustSetupE O fr rid) (.inl (some A)) :=
  kmE_unsat_iff_eng (rustSetupE_wf_of_reader hr hb hfr rid) hrid rustSetupE_mx rustSetupE_mxl
    hineq (by rfl) (by rfl)

theorem km_reader_consistent_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) :
    ConsistentE O ↔ PClause.bot ∉ saturateE (rustSetupE O fr rid) (.inl none) :=
  kmE_consistent_iff_eng (rustSetupE_wf_of_reader hr hb hfr rid) hrid rustSetupE_mx rustSetupE_mxl
    hineq (by rfl) (by rfl)

end EndToEnd

/-! ## Non-vacuity -/

/-- `A(x) ∧ R(x,z₀) ∧ R(x,z₁) → z₀ ≈ z₁` (functionality) passes the check;
the singleton of `v` next to it does not. -/
theorem nv_reader :
    ReaderOK ([⟨[.cx 0, .out () (.z 0), .out () (.z 1)], [], [(.z 0, .z 1)], []⟩] :
      List (OClauseE Unit (Fin 2) Unit)) ∧
    ¬ ReaderOK ([⟨[.cx 0, .out () (.z 0), .out () (.z 1)], [], [(.z 0, .z 1)], []⟩,
      DataSing.singCl 1] : List (OClauseE Unit (Fin 2) Unit)) := by
  refine ⟨?_, fun h => ?_⟩
  · intro oc hoc
    simp only [List.mem_singleton] at hoc; subst hoc
    decide
  · have := h (DataSing.singCl 1) (by simp)
    rw [singCl_declined] at this
    exact Bool.false_ne_true this

end ContextCalculus.CBAlg.DataSingRoute
