import ContextCalculus.CBAlg.HyperSelf

/-!
# The Hyper step of the no-foreign-loop invariant

`HyperSelf` reduces the engine's Hyper on clauses with loop atoms to the
Lean model's Hyper on the loop-free instances, for substitutions that send
no variable of an equation to `x` (`hyperE_fwd`). The module text there
argues why a run under the loop-role condition `LoopOK Lr` only ever uses
such substitutions: no loop `R(x, x)` of a role `R ∉ Lr` (a *foreign* loop)
is ever derived. This module proves the inference step of that argument for
every clause and every engine substitution:

* `instE_loop`: the engine's instance of an atom is a loop `R(x, x)` only
  for a Self atom of `R` or a role atom of `R` over a variable sent to `x`.
* **`loop_head_guard`**: under `LoopOK Lr`, a foreign loop among the head
  instances needs a foreign loop among the body instances.
* **`eq_guard`**: an equation variable sent to `x` needs a foreign loop
  among the body instances.
* **`hyper_noForeign`**, **`hyperE_fwd_noForeign`**: if no body atom is
  matched against a foreign loop, the conclusion has no foreign loop and
  `hyperE_fwd` applies, so the inference is the model's Hyper on
  `elimSE O`.

So by induction over the run, a context whose core and premises carry no
foreign loop never derives one by Hyper.

**The other rules** (section `Run`).  KM's context atoms (`EA`: a concept
over a term, a role between two terms, an equation) are renamed into the
loop-free atoms of `EqGlobal` by `ren` (the loop `R(t, t)` becomes the
concept atom `(.inr R)(t)`), injectively (`ren_injective`):

* **`ren_up`**: Pred's substitution (engine.rs `backwards`) on an interface
  atom is `upA` after renaming; a child's loop `R(x, x)` becomes the
  parent's `R(f(x), f(x))`, renamed `(.inr R)(f(x))`.
* **`ren_down`**, **`ren_offer`**: Succ's substitution (`forwards`) on an
  atom over `f_i(x)` is `downA`, and on a concept or loop over `x` it is the
  offered atom over `y`.
* **`ren_rw`**: Eq's rewrite (calc.rs `Lit::rewrite`) of a context atom that
  is not a loop is `supR`'s rewrite; **`ren_rw_loop`**: on a loop KM rewrites
  one position, so `R(l, l)` needs two rewrites (the intermediate `R(r, l)`
  is not a context atom) to reach the renamed conclusion `(.inr R)(r)`.
* **`loop_of_up`**, **`loop_of_down`**, **`loop_of_rw`**: none of these
  rules makes a loop of `R` from an atom that is not a loop of `R`.

Factor and Ineq act on equations only, which never mention `x`
(`ShapeE.eqF`), so they never touch a loop.  Not modelled: a run of the
engine over `EA` clauses as a whole; the lemmas are the atom-level steps of
the correspondence, and the two-step rewrite of a loop means the engine's
run reaches the renamed run's conclusions one rewrite later.
-/

namespace ContextCalculus.CBAlg.HyperSelfRun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSelf FrontSelfE HyperSelf

set_option linter.unusedSectionVars false

variable {F Con Rol : Type}

/-- A loop of a role outside the loop roles. -/
def Foreign (Lr : Rol → Prop) : LAX F Con Rol → Prop
  | .loop R => ¬ Lr R
  | .a _ => False

/-- **The engine's loops.** -/
theorem instE_loop {τ : ℕ → Option (NT F)} {a : SAt F Con Rol} {R : Rol}
    (h : HyperSelf.instE τ a = .loop R) : a = .self R ∨ ∃ j, a.roleAt j = some R ∧ τ j = none := by
  rcases a with (B | ⟨B, (j | i)⟩ | ⟨R', (j | i)⟩ | ⟨R', (j | i)⟩) | R'
  · simp [HyperSelf.instE] at h
  · simp only [HyperSelf.instE, tX] at h; split at h <;> simp at h
  · simp [HyperSelf.instE, tX] at h
  · simp only [HyperSelf.instE, tX] at h
    split at h
    · simp only [LAX.loop.injEq] at h; subst h
      exact .inr ⟨j, by simp [SAt.roleAt], by assumption⟩
    · simp at h
  · simp [HyperSelf.instE, tX] at h
  · simp only [HyperSelf.instE, tX] at h
    split at h
    · simp only [LAX.loop.injEq] at h; subst h
      exact .inr ⟨j, by simp [SAt.roleAt], by assumption⟩
    · simp at h
  · simp [HyperSelf.instE, tX] at h
  · simp only [HyperSelf.instE, LAX.loop.injEq] at h; exact .inl (h ▸ rfl)

/-- A body guard over a variable sent to `x` is matched against a loop. -/
theorem instE_guard {τ : ℕ → Option (NT F)} {g : SAt F Con Rol} {j : ℕ} {R : Rol}
    (hg : g.roleAt j = some R) (hj : τ j = none) : HyperSelf.instE τ g = .loop R := by
  rcases g with (B | ⟨B, t⟩ | ⟨R', (k | i)⟩ | ⟨R', (k | i)⟩) | R' <;> simp [SAt.roleAt] at hg
  · obtain ⟨rfl, rfl⟩ := hg; simp [HyperSelf.instE, tX, hj]
  · obtain ⟨rfl, rfl⟩ := hg; simp [HyperSelf.instE, tX, hj]

/-- **A foreign head loop needs a foreign body loop.** -/
theorem loop_head_guard {Lr : Rol → Prop} {oc : SClauseE F Con Rol} (hL : LoopOK Lr oc)
    {τ : ℕ → Option (NT F)} {a : SAt F Con Rol} (ha : a ∈ oc.head) (hf : Foreign Lr (HyperSelf.instE τ a)) :
    ∃ g ∈ oc.body, Foreign Lr (HyperSelf.instE τ g) := by
  rcases h : HyperSelf.instE τ a with b | R
  · rw [h] at hf; exact hf.elim
  rw [h] at hf
  rcases instE_loop h with rfl | ⟨j, hj, hτ⟩
  · exact (hf (hL.2.2 R ha)).elim
  · obtain ⟨g, hg, R', hgR, hR'⟩ := hL.2.1 a (List.mem_append_right _ ha) j R hj hf
    exact ⟨g, hg, by rw [instE_guard hgR hτ]; exact hR'⟩

/-- **An equation variable sent to `x` needs a foreign body loop.** -/
theorem eq_guard {Lr : Rol → Prop} {oc : SClauseE F Con Rol} (hL : LoopOK Lr oc)
    {τ : ℕ → Option (NT F)} {j : ℕ} (hj : j ∈ eqVars oc) (hτ : τ j = none) :
    ∃ g ∈ oc.body, Foreign Lr (HyperSelf.instE τ g) := by
  obtain ⟨g, hg, R, hgR, hR⟩ := hL.1 j hj
  exact ⟨g, hg, by rw [instE_guard hgR hτ]; exact hR⟩

/-- **The Hyper step of the invariant.** -/
theorem hyper_noForeign {Lr : Rol → Prop} {oc : SClauseE F Con Rol} (hL : LoopOK Lr oc)
    {τ : ℕ → Option (NT F)} (hb : ∀ g ∈ oc.body, ¬ Foreign Lr (HyperSelf.instE τ g)) :
    (∀ a ∈ oc.head, ¬ Foreign Lr (HyperSelf.instE τ a)) ∧ ∀ j ∈ eqVars oc, τ j ≠ none := by
  refine ⟨fun a ha hf => ?_, fun j hj hτ => ?_⟩
  · obtain ⟨g, hg, hfg⟩ := loop_head_guard hL ha hf
    exact hb g hg hfg
  · obtain ⟨g, hg, hfg⟩ := eq_guard hL hj hτ
    exact hb g hg hfg

/-- **Hyper without foreign loops is the model's Hyper on `elimSE`.** -/
theorem hyperE_fwd_noForeign {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)}
    {oc : SClauseE F Con Rol} (hoc : oc ∈ O) (hL : LoopOK Lr oc) {τ : ℕ → Option (NT F)}
    (hb : ∀ g ∈ oc.body, ¬ Foreign Lr (HyperSelf.instE τ g)) :
    (∀ a ∈ oc.head, ¬ Foreign Lr (HyperSelf.instE τ a)) ∧
      instSE (xsE τ oc) oc ∈ elimSE O ∧
      (oc.body.map (HyperSelf.instE τ)).map HyperSelf.trX = (instSE (xsE τ oc) oc).body.map (CBAlg.inst (rest τ)) ∧
      (oc.head.map (HyperSelf.instE τ)).map HyperSelf.trX = (instSE (xsE τ oc) oc).head.map (CBAlg.inst (rest τ)) :=
  let h := hyper_noForeign hL hb
  let h' := hyperE_fwd hoc τ h.2
  ⟨h.1, h'.1, h'.2.1, h'.2.2.1⟩

/-! ## Non-vacuity -/

/-- `A(x) ∧ s(x, z₀) ∧ s(x, z₁) → z₀ ≈ z₁` (functional `s`) next to the
inclusion `r(x, z₀) → s(x, z₀)` with `Lr = {r}`: both meet `LoopOK`; matched
with `z₀ ↦ x` against the loop `r(x, x)` (a loop role) the inclusion derives
the foreign loop `s(x, x)`, so the invariant needs the hypothesis: the body
loop is `r(x, x)`, not foreign, yet the head loop is foreign. This is the
case `LoopSrc.up` excludes at the source (`r ⊑ s` with `s` counted). -/
theorem nv_noForeign :
    let Lr : Fin 2 → Prop := fun R => R = 0
    let fn : SClauseE Unit Unit (Fin 2) :=
      ⟨[.o (.out 1 (.z 0)), .o (.out 1 (.z 1))], [], [(.z 0, .z 1)], []⟩
    let inc : SClauseE Unit Unit (Fin 2) := ⟨[.o (.out 0 (.z 0))], [.o (.out 1 (.z 0))], [], []⟩
    LoopOK Lr fn ∧ ¬ LoopOK Lr inc ∧
      (∀ g ∈ fn.body, ¬ Foreign Lr (HyperSelf.instE (fun _ => some .y) g)) ∧
      Foreign Lr (HyperSelf.instE (fun _ => none) (.o (.out 1 (.z 0)) : SAt Unit Unit (Fin 2))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj
    simp only [eqVars, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.filterMap_cons,
      tvar, List.filterMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., 1, by simp [SAt.roleAt], by decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 1, by simp [SAt.roleAt], by decide⟩
  · intro a ha j R hR _
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., R, hR, by
        simp only [SAt.roleAt] at hR; split_ifs at hR; simp_all⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), R, hR, by
        simp only [SAt.roleAt] at hR; split_ifs at hR; simp_all⟩
  · intro R hR; simp at hR
  · intro h
    obtain ⟨g, hg, R, hgR, hR⟩ := h.2.1 (.o (.out 1 (.z 0))) (by simp) 0 1 (by simp [SAt.roleAt])
      (by decide)
    simp only [List.mem_singleton] at hg; subst hg
    simp [SAt.roleAt] at hgR; subst hgR; exact hR rfl
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [HyperSelf.instE, tX, Foreign]
  · simp [HyperSelf.instE, tX, Foreign]


/-! ## The other rules on loop atoms

KM's context atoms (calc.rs `Pred::Concept`, `Pred::Role`, `Lit::Eq`) are a
concept over a term, a role between two terms, and an equation; a loop is
`R(t, t)`.  Succ maps an atom along `f_i` with engine.rs `forwards`
(`f_i(x) ↦ x`, `x ↦ y`), Pred with `backwards` (`y ↦ x`, `x ↦ f_i(x)`), and
Eq rewrites one position of an atom (calc.rs `Lit::rewrite`: the first
argument of a role atom if it matches, else the second).  `ren` renames a
context atom into the loop-free atoms of `EqGlobal` over the signature
`Con ⊕ Rol`: the loop `R(t, t)` becomes the concept atom `(.inr R)(t)`;
role atoms with `x` on one side become `R(x, t)` or `R(t, x)`; a role atom
with `x` on neither side and two different terms is not a context atom
(`none`). -/

section Run

variable [DecidableEq F]

open EqGlobal

/-- KM's context atoms. -/
inductive EA (F Con Rol : Type) where
  | c : Con → EqGlobal.LT F → EA F Con Rol
  | r : Rol → EqGlobal.LT F → EqGlobal.LT F → EA F Con Rol
  | e : EqGlobal.LT F → EqGlobal.LT F → EA F Con Rol
deriving DecidableEq, Fintype

/-- Substitution of terms (calc.rs `Pred::apply`, `Lit::apply`). -/
def EA.app (φ : EqGlobal.LT F → EqGlobal.LT F) : EA F Con Rol → EA F Con Rol
  | .c B t => .c B (φ t)
  | .r R s t => .r R (φ s) (φ t)
  | .e s t => .e (φ s) (φ t)

/-- engine.rs `forwards` along `f_i` (not a composite edge). -/
def fwd (i : F) : EqGlobal.LT F → EqGlobal.LT F
  | some (.f j) => if j = i then none else some (.f j)
  | none => some .y
  | some .y => some .y

/-- engine.rs `backwards` along `f_i`. -/
def bwd (i : F) : EqGlobal.LT F → EqGlobal.LT F
  | some .y => none
  | none => some (.f i)
  | some (.f j) => some (.f j)

/-- calc.rs `Lit::rewrite` of `l` into `r`, on predicate atoms. -/
def EA.rw (l r : EqGlobal.LT F) : EA F Con Rol → Option (EA F Con Rol)
  | .c B t => if t = l then some (.c B r) else none
  | .r R s t => if s = l then some (.r R r t) else if t = l then some (.r R s r) else none
  | .e _ _ => none

/-- **The renaming** of context atoms into the loop-free atoms. -/
def ren : EA F Con Rol → Option (GA F (Con ⊕ Rol) Rol)
  | .c B t => some (.p (.c (.inl B)) t)
  | .r R s t =>
    if s = t then some (.p (.c (.inr R)) t)
    else if s = none then some (.p (.o R) t)
    else if t = none then some (.p (.i R) s) else none
  | .e s t => some (.e s t)

theorem ren_injective {a b : EA F Con Rol} {g : GA F (Con ⊕ Rol) Rol}
    (ha : ren a = some g) (hb : ren b = some g) : a = b := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩ <;> rcases b with ⟨B', t'⟩ | ⟨R', s', t'⟩ | ⟨s', t'⟩ <;>
    simp only [ren] at ha hb <;> (repeat' split_ifs at ha) <;> (repeat' split_ifs at hb) <;>
    simp only [Option.some.injEq] at ha hb <;> subst ha <;> simp_all

/-- **Pred** (`backwards`) on an interface atom is `upA` after renaming. -/
theorem ren_up (i : F) {a : EA F Con Rol} {g : GA F (Con ⊕ Rol) Rol} (ha : ren a = some g)
    (hI : IsI g) : ren (a.app (bwd i)) = some (upA i g) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [ren, Option.some.injEq] at ha; subst ha
    rcases t with _ | _ | j <;> simp_all [IsI, EA.app, bwd, ren, upA]
  · rcases s with _ | _ | j <;> rcases t with _ | _ | k <;> simp [ren] at ha <;>
      (try simp only [Option.some.injEq] at ha) <;> (try subst ha) <;>
      (try obtain ⟨rfl, rfl⟩ := ha) <;> (try simp [IsI] at hI) <;> (try simp_all [EA.app, bwd, ren, upA])
  · simp only [ren, Option.some.injEq] at ha; subst ha; simp [IsI] at hI

/-- **Succ** (`forwards`) on an atom over `f_i(x)` is `downA` after renaming. -/
theorem ren_down (i : F) {a : EA F Con Rol} {q : PS (Con ⊕ Rol) Rol}
    (ha : ren a = some (.p q (some (.f i)))) :
    ren (a.app (fwd i)) = some (downA (.p q (some (.f i)))) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [ren, Option.some.injEq, EqPred.MA.p.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    simp [EA.app, fwd, ren, downA]
  · rcases s with _ | _ | j <;> rcases t with _ | _ | k <;> simp [ren] at ha <;>
      (try obtain ⟨rfl, rfl⟩ := ha) <;> (try obtain ⟨rfl, rfl, rfl⟩ := ha) <;>
      simp_all [EA.app, fwd, ren, downA]
  · simp [ren] at ha

/-- The predecessor-label offer: a concept or loop over `x` goes to `y`. -/
theorem ren_offer (i : F) {a : EA F Con Rol} {C : Con ⊕ Rol}
    (ha : ren a = some (.p (.c C) none)) : ren (a.app (fwd i)) = some (.p (.c C) (some .y)) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [ren, Option.some.injEq, EqPred.MA.p.injEq, PS.c.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    simp [EA.app, fwd, ren]
  · rcases s with _ | _ | j <;> rcases t with _ | _ | k <;> simp [ren] at ha <;>
      (try obtain ⟨rfl, rfl⟩ := ha) <;> simp_all [EA.app, fwd, ren]
  · simp [ren] at ha

/-- **Eq** into a context atom that is not a loop: one rewrite is `supR`'s
`q(l) ↦ q(r)` after renaming (equations never mention `x`, `ShapeE.eqF`). -/
theorem ren_rw {a : EA F Con Rol} {q : PS (Con ⊕ Rol) Rol} {l r : EqGlobal.LT F}
    (ha : ren a = some (.p q l)) (hl : l ≠ none) (hr : r ≠ none) (hnl : ∀ R, q ≠ .c (.inr R)) :
    ∃ a', a.rw l r = some a' ∧ ren a' = some (.p q r) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [ren, Option.some.injEq, EqPred.MA.p.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    simp [EA.rw, ren]
  · simp only [ren] at ha
    split_ifs at ha with h1 h2 h3 <;> simp only [Option.some.injEq, EqPred.MA.p.injEq] at ha <;>
      obtain ⟨rfl, rfl⟩ := ha
    · exact (hnl R rfl).elim
    · subst h2; simp [EA.rw, ren, hl.symm, hr.symm]
    · subst h3; simp [EA.rw, ren, hr]
  · simp [ren] at ha

/-- **Eq** into a loop: KM rewrites one position, so `R(l, l)` becomes
`R(r, l)`, which is not a context atom, and a second rewrite gives the loop
`R(r, r)`, the renamed `supR` conclusion `(.inr R)(r)`. -/
theorem ren_rw_loop {R : Rol} {l r : EqGlobal.LT F} (hl : l ≠ none) (hr : r ≠ none) (hlr : l ≠ r) :
    ren (.r R l l : EA F Con Rol) = some (.p (.c (.inr R)) l) ∧
      (EA.r R l l : EA F Con Rol).rw l r = some (.r R r l) ∧ ren (.r R r l : EA F Con Rol) = none ∧
      (EA.r R r l : EA F Con Rol).rw l r = some (.r R r r) ∧
      ren (.r R r r : EA F Con Rol) = some (.p (.c (.inr R)) r) := by
  refine ⟨by simp [ren], by simp [EA.rw], ?_, by simp [EA.rw, Ne.symm hlr], by simp [ren]⟩
  simp [ren, Ne.symm hlr, hr, hl]

/-- **No rule creates a loop from atoms that are not loops**: Pred, Succ,
the offer and a rewrite of a context atom by a rewrite into a context atom
keep the loop symbol `(.inr R)` and its role. -/
theorem loop_of_up (i : F) {a : EA F Con Rol} {g : GA F (Con ⊕ Rol) Rol} (ha : ren a = some g)
    (hI : IsI g) {R : Rol} {t : EqGlobal.LT F} (h : ren (a.app (bwd i)) = some (.p (.c (.inr R)) t)) :
    ∃ t', g = .p (.c (.inr R)) t' := by
  rw [ren_up i ha hI, Option.some.injEq] at h
  rcases g with ⟨s, u⟩ | ⟨(C | S | S), (_ | _ | j)⟩ <;> simp_all [upA, IsI]

theorem loop_of_down (i : F) {a : EA F Con Rol} {q : PS (Con ⊕ Rol) Rol}
    (ha : ren a = some (.p q (some (.f i)))) {R : Rol} {t : EqGlobal.LT F}
    (h : ren (a.app (fwd i)) = some (.p (.c (.inr R)) t)) : q = .c (.inr R) := by
  rw [ren_down i ha, Option.some.injEq] at h
  rcases q with C | S | S <;> simp_all [downA]

theorem loop_of_rw {a a' : EA F Con Rol} {g : GA F (Con ⊕ Rol) Rol} {l r : EqGlobal.LT F}
    (ha : ren a = some g) (hl : l ≠ none) (hr : r ≠ none) (hw : a.rw l r = some a') {R : Rol} {t : EqGlobal.LT F}
    (h : ren a' = some (.p (.c (.inr R)) t)) : ∃ t', g = .p (.c (.inr R)) t' := by
  rcases a with ⟨B, u⟩ | ⟨S, s, u⟩ | ⟨s, u⟩
  · simp only [EA.rw] at hw; split_ifs at hw; simp only [Option.some.injEq] at hw; subst hw
    simp [ren] at h
  · simp only [EA.rw] at hw
    split_ifs at hw with h1 h2 <;> simp only [Option.some.injEq] at hw <;> subst hw <;>
      simp only [ren] at h ha <;> split_ifs at h with h3 h4 <;>
      simp only [Option.some.injEq, EqPred.MA.p.injEq, PS.c.injEq, Sum.inr.injEq, reduceCtorEq,
        false_and] at h <;> (try obtain ⟨rfl, rfl⟩ := h) <;> subst_vars <;>
      (repeat' split_ifs at ha) <;> simp_all <;> exact ⟨_, ha.symm⟩
  · simp [EA.rw] at hw

/-- Non-vacuity: a child's loop crosses Pred as the parent's loop at `f(x)`,
renamed the loop concept at `f(x)`; Succ brings it back to `x`. -/
theorem nv_run :
    ren ((EA.r () none none : EA Unit Unit Unit).app (bwd ())) = some (.p (.c (.inr ())) (some (.f ()))) ∧
      ren (((EA.r () none none : EA Unit Unit Unit).app (bwd ())).app (fwd ())) =
        some (.p (.c (.inr ())) none) := by
  simp [EA.app, bwd, fwd, ren]

end Run
end ContextCalculus.CBAlg.HyperSelfRun
