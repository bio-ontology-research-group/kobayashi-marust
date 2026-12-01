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

/-! ## Local singletons (section 4.51)

For a fully decided value, without keys or rules, the frontend writes next
to the singleton clause the local singletons
`u(x,z₀) ∧ w(x,z₁) ∧ v(z₀) ∧ v(z₁) → z₀ ≈ z₁` for the data roles of the
clause set (`datatypes::SingletonMode::Local`), and the reader leaves out
the singleton clause of a value that has them (reasoner.rs
`localized_value_singletons`). `DataSingLocal.local_subsumption_iff` proves
the local singletons give the answers of the singleton clause over the
two-sorted reading; here: they pass the reader, so the end-to-end theorems
above cover the clause set the engine runs on. (The frontend writes both
orders `u, w` and `w, u` of every pair, as `locals` does.) -/

/-- The local singleton of `v` over the roles `u`, `w`. -/
def locCl (u w : Rol) (v : Con) : OClauseE F Con Rol :=
  ⟨[.out u (.z 0), .out w (.z 1), .cn v (.z 0), .cn v (.z 1)], [], [(.z 0, .z 1)], []⟩

/-- The local singletons of the values `V` over the roles `Rs`. -/
def locals (Rs : List Rol) (V : List Con) : List (OClauseE F Con Rol) :=
  V.flatMap fun v => Rs.flatMap fun u => Rs.map fun w => locCl u w v

theorem mem_locals {Rs : List Rol} {V : List Con} {oc : OClauseE F Con Rol} :
    oc ∈ locals Rs V ↔ ∃ v ∈ V, ∃ u ∈ Rs, ∃ w ∈ Rs, oc = locCl u w v := by
  simp only [locals, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨v, hv, u, hu, w, hw, rfl⟩; exact ⟨v, hv, u, hu, w, hw, rfl⟩
  · rintro ⟨v, hv, u, hu, w, hw, rfl⟩; exact ⟨v, hv, u, hu, w, hw, rfl⟩

/-- **A local singleton passes the reader** (unlike `singCl`). -/
theorem locCl_accepted (u w : Rol) (v : Con) : nbrGuardB (locCl u w v : OClauseE F Con Rol) = true := by
  simp [nbrGuardB, locCl, okA, OA.term?, okT, guardsB]

/-- **What a local singleton says**: two successors of one element over
`u` and `w` that carry `v` are equal. -/
theorem modelE_locCl {D : Type} {I : Interp F Con Rol D} {u w : Rol} {v : Con} :
    ModelE I [locCl u w v] ↔ ∀ d e₀ e₁, I.role u d e₀ → I.role w d e₁ → I.conc v e₀ → I.conc v e₁ →
      e₀ = e₁ := by
  constructor
  · intro h d e₀ e₁ h₀ h₁ k₀ k₁
    rcases h _ (List.mem_singleton_self _) d (fun j => if j = 0 then e₀ else e₁)
      (by simp [locCl, holdsO, evalO, h₀, h₁, k₀, k₁]) with ⟨_, h, _⟩ | ⟨q, hq, hh⟩ | ⟨_, h, _⟩
    · cases h
    · simp only [locCl, List.mem_singleton] at hq; subst hq; simpa [evalO] using hh
    · cases h
  · intro h oc hoc d e hb
    simp only [List.mem_singleton] at hoc; subst hoc
    refine Or.inr (Or.inl ⟨_, List.mem_singleton_self _, ?_⟩)
    exact h d _ _ (hb (.out u (.z 0)) (by simp [locCl])) (hb (.out w (.z 1)) (by simp [locCl]))
      (hb (.cn v (.z 0)) (by simp [locCl])) (hb (.cn v (.z 1)) (by simp [locCl]))

/-- The local singletons with the reader's other clauses pass the reader. -/
theorem reader_locals {O : List (OClauseE F Con Rol)} (hr : ReaderOK O) (Rs : List Rol) (V : List Con) :
    ReaderOK (O ++ locals Rs V) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact hr oc h
  · obtain ⟨v, -, u, -, w, -, rfl⟩ := mem_locals.1 h
    exact locCl_accepted u w v

theorem bodyNoF_locals {O : List (OClauseE F Con Rol)} (hb : BodyNoF O) (Rs : List Rol) (V : List Con) :
    BodyNoF (O ++ locals Rs V) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact hb oc h
  · obtain ⟨v, -, u, -, w, -, rfl⟩ := mem_locals.1 h
    simp [locCl, OA.hasF, OA.term?]

theorem creates_append {O L : List (OClauseE F Con Rol)} {oc : OClauseE F Con Rol} {t : OT F}
    (h : Creates O oc t) : Creates (O ++ L) oc t := by
  rcases t with _ | i
  · trivial
  · obtain ⟨oc', h1, h2⟩ := h
    exact ⟨oc', List.mem_append_left _ h1, h2⟩

theorem ineqOK_locals {O : List (OClauseE F Con Rol)} (hi : IneqOK O) (Rs : List Rol) (V : List Con) :
    IneqOK (O ++ locals Rs V) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨h1, h2⟩ := hi oc h p hp
    exact ⟨creates_append h1, creates_append h2⟩
  · obtain ⟨v, -, u, -, w, -, rfl⟩ := mem_locals.1 h
    simp [locCl] at hp

section EndToEndLocal

attribute [local irreducible] saturateE runE

variable [Fintype F] [Fintype Con] [Fintype Rol]
variable {O : List (OClauseE F Con Rol)} {fr : F → ℕ} {rid : Rol → ℕ}

/-- **The route on the local singletons, subsumption**: for a clause set the
reader accepts whole, the clause set with the local singletons of `V` over
`Rs` (what the engine runs on once the reader has left out the singleton
clauses of `V`) is answered exactly by one run of the engine instance. -/
theorem km_local_entails_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) (Rs : List Rol) (V : List Con)
    (A B : Con) :
    EntailsE (O ++ locals Rs V) A B ↔
      PClause.bot ∈ saturateE (rustSetupE (O ++ locals Rs V) fr rid) (.inl (some A)) ∨
        unitG (.p (.c B) none) ∈ saturateE (rustSetupE (O ++ locals Rs V) fr rid) (.inl (some A)) :=
  km_reader_entails_iff (reader_locals hr Rs V) (bodyNoF_locals hb Rs V) (ineqOK_locals hineq Rs V)
    hfr hrid A B

theorem km_local_unsat_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) (Rs : List Rol) (V : List Con)
    (A : Con) :
    UnsatE (O ++ locals Rs V) A ↔
      PClause.bot ∈ saturateE (rustSetupE (O ++ locals Rs V) fr rid) (.inl (some A)) :=
  km_reader_unsat_iff (reader_locals hr Rs V) (bodyNoF_locals hb Rs V) (ineqOK_locals hineq Rs V)
    hfr hrid A

theorem km_local_consistent_iff (hr : ReaderOK O) (hb : BodyNoF O) (hineq : IneqOK O)
    (hfr : Function.Injective fr) (hrid : Function.Injective rid) (Rs : List Rol) (V : List Con) :
    ConsistentE (O ++ locals Rs V) ↔
      PClause.bot ∉ saturateE (rustSetupE (O ++ locals Rs V) fr rid) (.inl none) :=
  km_reader_consistent_iff (reader_locals hr Rs V) (bodyNoF_locals hb Rs V)
    (ineqOK_locals hineq Rs V) hfr hrid

end EndToEndLocal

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

/-- The local singleton passes the reader and says what it should: in the
model with two `u`-successors `0`, `1` of `0` that both carry `v`, it fails. -/
theorem nv_locCl : ReaderOK (locals [()] [0] : List (OClauseE Unit (Fin 2) Unit)) ∧
    ¬ ModelE (⟨fun _ _ => True, fun _ _ _ => True, fun _ _ => false⟩ : Interp Unit (Fin 2) Unit Bool)
      [locCl () () 0] := by
  refine ⟨by simpa using reader_locals (O := []) (fun _ h => nomatch h) [()] [0], fun h => ?_⟩
  exact absurd (modelE_locCl.1 h false false true trivial trivial trivial trivial) (by decide)

end ContextCalculus.CBAlg.DataSingRoute
