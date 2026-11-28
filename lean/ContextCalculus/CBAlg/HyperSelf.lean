import ContextCalculus.CBAlg.FrontSelfE

/-!
# KM's Hyper on clauses with loop atoms is Hyper on the loop-free instances

engine.rs `unify` matches a body atom `R(x, z)` or `R(z, x)` against a
context atom `R(x, x)` by binding `z ↦ x` (`sigma.add`), and a concept atom
`C(z)` against `C(x)` likewise.  So the engine's substitutions send a
neighbour variable to `x`, to the predecessor `y`, or to a Skolem term
`f(x)`, and its context clauses hold the loop atom `R(x, x)` besides the
atoms of `LA`.

This module models that: `LAX` (context atoms with the loop), `instE τ`
(the engine's instantiation with `τ j = none` for `z_j ↦ x`), and the
renaming `trX` of `LAX` into the atoms of the loop-free signature (the loop
`R(x, x)` becomes the concept atom `(.inr R)(x)`, as in `elimS`).

* **`instE_inst`**: the engine's instance of a clause under `τ`, renamed,
  is the Lean model's instance (`inst σ`) of the loop-free instance clause
  `instS T oc` with `T` the variables `τ` sends to `x`, and `σ` the rest of
  `τ`; **`hyper_fwd`**: that instance clause is in `elimS O`.
* **`hyper_bwd`**: conversely, every model instance of a clause of
  `elimS O` is the renamed engine instance of a clause of `O` under the
  substitution that sends `T` to `x`.
* **`trX_injective`**: the renaming is injective, so matching a body atom
  against a context atom is the same question before and after renaming.
* **`hyperE_fwd`**, **`hyperE_bwd`**: the same for clauses with equality
  and `elimSE`, for substitutions that send no variable of an equation to
  `x` (the loop-role condition `LoopOK`, which forbids loops on counted
  roles, is what makes that so in a run: see the module text below).

Together: a Hyper inference of KM's engine on a clause set with loop atoms
and the Hyper inference of the Lean model on `elimS O` (or `elimSE O`) have
the same premises and the same conclusion, atom for atom, up to the
injective renaming `trX`.  The other rules (Core, Succ, Pred, Eq, Ineq,
Factor) never look inside an `x`-atom, so they treat `R(x, x)` and
`(.inr R)(x)` alike; that last step is argued, not proved here.

Why no variable of an equation is sent to `x` under `LoopOK Lr`: such a
variable is guarded by a body atom `R(x, z)` with `R ∉ Lr`, and binding it
to `x` needs the context atom `R(x, x)`.  Loop atoms enter heads only as
`S(x, x)` with `S ∈ Lr` (third field of `LoopOK`) or as an instance of a head
role atom `S(x, z) ↦ S(x, x)`; for `S ∉ Lr` the second field of `LoopOK`
gives that atom a body guard over a role outside `Lr`, whose instance is a
loop of a role outside `Lr` again.  By induction over the run no loop of a
role outside `Lr` is ever derived.
-/

namespace ContextCalculus.CBAlg.HyperSelf

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSelf FrontSelfE

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- KM's context atoms with the loop `R(x, x)`. -/
inductive LAX (F Con Rol : Type) where
  | a : LA F Con Rol → LAX F Con Rol
  | loop : Rol → LAX F Con Rol

/-- The renaming into the loop-free signature. -/
def trX : LAX F Con Rol → LA F (Con ⊕ Rol) Rol
  | .loop R => .cx (.inr R)
  | .a (.cx B) => .cx (.inl B)
  | .a (.cn B n) => .cn (.inl B) n
  | .a (.out R n) => .out R n
  | .a (.inn R n) => .inn R n

theorem trX_injective : Function.Injective (trX : LAX F Con Rol → LA F (Con ⊕ Rol) Rol) := by
  intro a b h
  rcases a with (B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩) | R <;>
    rcases b with (B' | ⟨B', n'⟩ | ⟨R', n'⟩ | ⟨R', n'⟩) | R' <;>
    simp_all [trX]

/-- The engine's value of an ontology term: `none` is `x`. -/
def tX (τ : ℕ → Option (NT F)) : OT F → Option (NT F)
  | .z j => τ j
  | .f i => some (.f i)

/-- **The engine's instantiation** (engine.rs `unify`, with `z ↦ x`). -/
def instE (τ : ℕ → Option (NT F)) : SAt F Con Rol → LAX F Con Rol
  | .self R => .loop R
  | .o (.cx B) => .a (.cx B)
  | .o (.cn B t) => match tX τ t with
    | none => .a (.cx B)
    | some n => .a (.cn B n)
  | .o (.out R t) => match tX τ t with
    | none => .loop R
    | some n => .a (.out R n)
  | .o (.inn R t) => match tX τ t with
    | none => .loop R
    | some n => .a (.inn R n)

/-- The part of `τ` away from `x`. -/
def rest (τ : ℕ → Option (NT F)) : ℕ → NT F := fun j => (τ j).getD .y

/-- **One atom**: when `T` holds exactly the atom's variables sent to `x`,
the engine's instance renamed is the model's instance of the loop-free
atom. -/
theorem instE_atom (τ : ℕ → Option (NT F)) (T : List ℕ) (a : SAt F Con Rol)
    (hT : ∀ j, a.var? = some j → (j ∈ T ↔ τ j = none)) :
    trX (instE τ a) = inst (rest τ) (tA T a) := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R
  all_goals first
    | rfl
    | (have h := hT j (by simp [SAt.var?, OA.term?])
       by_cases hj : τ j = none
       · simp [instE, tX, tA, hj, h.2 hj, trX, inst]
       · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hj
         have : j ∉ T := fun h' => hj (h.1 h')
         simp [instE, tX, tA, hn, this, trX, inst, instT, rest])

/-- The variables a substitution sends to `x`. -/
def xs (τ : ℕ → Option (NT F)) (oc : SClause F Con Rol) : List ℕ :=
  (svars oc).filter (fun j => (τ j).isNone)

theorem mem_xs {τ : ℕ → Option (NT F)} {oc : SClause F Con Rol} {a : SAt F Con Rol}
    (ha : a ∈ oc.body ++ oc.head) : ∀ j, a.var? = some j → (j ∈ xs τ oc ↔ τ j = none) := by
  intro j hj
  simp [xs, List.mem_filter, var_mem ha j hj, Option.isNone_iff_eq_none]

/-- **The engine's instance of a clause is the model's instance of a
loop-free instance clause.** -/
theorem instE_inst (τ : ℕ → Option (NT F)) (oc : SClause F Con Rol) :
    (oc.body.map (instE τ)).map trX = (instS (xs τ oc) oc).body.map (inst (rest τ)) ∧
      (oc.head.map (instE τ)).map trX = (instS (xs τ oc) oc).head.map (inst (rest τ)) := by
  simp only [instS, List.map_map]
  constructor
  · exact List.map_congr_left (fun a ha =>
      instE_atom τ _ a (mem_xs (List.mem_append_left _ ha)))
  · exact List.map_congr_left (fun a ha =>
      instE_atom τ _ a (mem_xs (List.mem_append_right _ ha)))

/-- **Forward**: the loop-free instance clause is in `elimS O`. -/
theorem hyper_fwd {O : List (SClause F Con Rol)} {oc : SClause F Con Rol} (hoc : oc ∈ O)
    (τ : ℕ → Option (NT F)) :
    instS (xs τ oc) oc ∈ elimS O ∧
      (oc.body.map (instE τ)).map trX = (instS (xs τ oc) oc).body.map (inst (rest τ)) ∧
      (oc.head.map (instE τ)).map trX = (instS (xs τ oc) oc).head.map (inst (rest τ)) :=
  ⟨List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2 ⟨_, List.mem_sublists.2 List.filter_sublist, rfl⟩⟩,
    instE_inst τ oc⟩

/-- The engine substitution of a model instance. -/
def up (T : List ℕ) (σ : ℕ → NT F) : ℕ → Option (NT F) := fun j => if j ∈ T then none else some (σ j)

/-- **Backward**: every model instance of a clause of `elimS O` is the
renamed engine instance of a clause of `O`. -/
theorem hyper_bwd {O : List (SClause F Con Rol)} {c : OClause F (Con ⊕ Rol) Rol} (hc : c ∈ elimS O)
    (σ : ℕ → NT F) : ∃ oc ∈ O, ∃ τ : ℕ → Option (NT F),
      (oc.body.map (instE τ)).map trX = c.body.map (inst σ) ∧
      (oc.head.map (instE τ)).map trX = c.head.map (inst σ) := by
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hc
  obtain ⟨T, -, rfl⟩ := List.mem_map.1 hT
  refine ⟨oc, hoc, up T σ, ?_, ?_⟩ <;> simp only [instS, List.map_map] <;>
    refine List.map_congr_left (fun a _ => ?_) <;>
    · have hT' : ∀ j, a.var? = some j → (j ∈ T ↔ up T σ j = none) := by
        intro j _; by_cases h : j ∈ T <;> simp [up, h]
      simp only [Function.comp_apply]; rw [instE_atom _ T a hT']
      have hr : ∀ j, j ∉ T → rest (up T σ) j = σ j := fun j hj => by simp [rest, up, hj]
      rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
        simp only [tA] <;> (try split_ifs with h) <;> simp [inst, instT, *]

/-! ## With equality -/

def xsE (τ : ℕ → Option (NT F)) (oc : SClauseE F Con Rol) : List ℕ :=
  ((svarsE oc).filter (fun j => decide (j ∉ eqVars oc))).filter (fun j => (τ j).isNone)

/-- The engine's instance of a clause with equality: atoms as before, the
equations' terms under `τ` (never `x` here). -/
theorem hyperE_fwd {O : List (SClauseE F Con Rol)} {oc : SClauseE F Con Rol} (hoc : oc ∈ O)
    (τ : ℕ → Option (NT F)) (hx : ∀ j ∈ eqVars oc, τ j ≠ none) :
    instSE (xsE τ oc) oc ∈ elimSE O ∧
      (oc.body.map (instE τ)).map trX = (instSE (xsE τ oc) oc).body.map (inst (rest τ)) ∧
      (oc.head.map (instE τ)).map trX = (instSE (xsE τ oc) oc).head.map (inst (rest τ)) ∧
      (instSE (xsE τ oc) oc).heq = oc.heq ∧ (instSE (xsE τ oc) oc).hne = oc.hne := by
  have hm : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.var? = some j → (j ∈ xsE τ oc ↔ τ j = none) := by
    intro a ha j hj
    constructor
    · intro h; simpa [Option.isNone_iff_eq_none] using (List.mem_filter.1 h).2
    · intro h
      refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨var_memE ha j hj, ?_⟩, by simp [h]⟩
      simpa using fun h' => hx j h' h
  refine ⟨List.mem_flatMap.2 ⟨oc, hoc, List.mem_map.2 ⟨_, List.mem_sublists.2 List.filter_sublist, rfl⟩⟩,
    ?_, ?_, rfl, rfl⟩ <;> simp only [instSE, List.map_map]
  · exact List.map_congr_left (fun a ha => instE_atom τ _ a (hm a (List.mem_append_left _ ha)))
  · exact List.map_congr_left (fun a ha => instE_atom τ _ a (hm a (List.mem_append_right _ ha)))

theorem hyperE_bwd {O : List (SClauseE F Con Rol)} {c : OClauseE F (Con ⊕ Rol) Rol} (hc : c ∈ elimSE O)
    (σ : ℕ → NT F) : ∃ oc ∈ O, ∃ τ : ℕ → Option (NT F), (∀ j ∈ eqVars oc, τ j ≠ none) ∧
      (oc.body.map (instE τ)).map trX = c.body.map (inst σ) ∧
      (oc.head.map (instE τ)).map trX = c.head.map (inst σ) ∧ c.heq = oc.heq ∧ c.hne = oc.hne := by
  obtain ⟨oc, hoc, hT⟩ := List.mem_flatMap.1 hc
  obtain ⟨T, hTs, rfl⟩ := List.mem_map.1 hT
  have hTe : ∀ j ∈ T, j ∉ eqVars oc := fun j hj => by
    have := (List.mem_sublists.1 hTs).subset hj
    simpa using (List.mem_filter.1 this).2
  refine ⟨oc, hoc, up T σ, fun j hj h => ?_, ?_, ?_, rfl, rfl⟩
  · by_cases hT : j ∈ T
    · exact hTe j hT hj
    · simp [up, hT] at h
  all_goals simp only [instSE, List.map_map]
  all_goals refine List.map_congr_left (fun a _ => ?_)
  all_goals
    have hT' : ∀ j, a.var? = some j → (j ∈ T ↔ up T σ j = none) := by
      intro j _; by_cases h : j ∈ T <;> simp [up, h]
    simp only [Function.comp_apply]; rw [instE_atom _ T a hT']
    have hr : ∀ j, j ∉ T → rest (up T σ) j = σ j := fun j hj => by simp [rest, up, hj]
    rcases a with (B | ⟨B, (j | i)⟩ | ⟨R, (j | i)⟩ | ⟨R, (j | i)⟩) | R <;>
      simp only [tA] <;> (try split_ifs with h) <;> simp [inst, instT, *]

/-! ## Non-vacuity -/

/-- `A(x) ∧ r(x, z₀) → C(z₀)` matched with `z₀ ↦ x` against `A(x)` and the
loop `r(x, x)`: the engine's instance, renamed, is the model's instance of
the loop-free clause `A(x) ∧ (.inr r)(x) → C(x)` of `elimS`. -/
theorem nv_hyperSelf :
    let oc : SClause Unit (Fin 2) Unit := ⟨[.o (.cx 0), .o (.out () (.z 0))], [.o (.cn 1 (.z 0))]⟩
    instS (xs (fun _ => none) oc) oc ∈ elimS [oc] ∧
      (oc.body.map (instE (fun _ => none))).map trX = [.cx (.inl 0), .cx (.inr ())] ∧
      (oc.head.map (instE (fun _ => none))).map trX = [.cx (.inl 1)] :=
  ⟨(hyper_fwd (List.mem_singleton_self _) _).1, rfl, rfl⟩

end ContextCalculus.CBAlg.HyperSelf
