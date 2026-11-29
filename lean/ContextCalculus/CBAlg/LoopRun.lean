import ContextCalculus.CBAlg.LoopRw

/-!
# The whole run on loop atoms: no foreign loop is ever derived

`HyperSelfRun` proves the steps; this module does the induction over a whole
run. `Der` is the set of context clauses (`LoopRw.KC` over KM's context
atoms `EA`) that KM's rules derive from initial clauses, for a fixed
successor map, **without any order or strategy restriction** (so it
over-approximates every run of the engine):

* `hyper`: an ontology clause with loop atoms (`SClauseE`), the engine's
  instance `HyperSelf.instE τ` (a neighbour variable may be sent to `x`), premises
  whose heads hold the body instances (engine.rs `build_hyper_resolvent`);
* `pred`: a successor's clause over the interface (predicates over `x`, `y`)
  sent back with `bwd` (engine.rs `backwards`), its body atoms resolved
  against premises of the predecessor;
* `succ`: a head atom over `x` and `f_i(x)` (Succ) or over `x` alone (the
  offer) pushed as a hypothesis with `fwd` (engine.rs `forwards`);
* `eq`: KM's one-position rewrite (calc.rs `Lit::rewrite`) of any head
  literal by any head equation; `factor`, `ineq`.

`LoopInv Lr`: every role atom whose two terms are equal or both differ from
`x` (a loop, or an intermediate atom of a loop rewrite) has a role in `Lr`,
and no equation mentions `x`.

* **`der_inv`**: if every clause of `O` meets `LoopOK Lr` and the initial
  clauses meet `LoopInv`, every derived clause does.
* **`der_hyper_elimSE`**: so every Hyper inference of every run matches no
  foreign loop, and is the model's Hyper on `elimSE O` (`hyperE_fwd`): the
  engine's run on loop atoms is, rule by rule, the run on the loop-free
  instances that `FrontSelfE`'s theorems are about.
-/

namespace ContextCalculus.CBAlg.LoopRun

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontSelf FrontSelfE HyperSelf HyperSelfRun LoopRw

set_option linter.unusedSectionVars false

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- KM's context atom of an engine instance. -/
def toEA : LAX F Con Rol → HyperSelfRun.EA F Con Rol
  | .loop R => .r R none none
  | .a (.cx B) => .c B none
  | .a (.cn B n) => .c B (some n)
  | .a (.out R n) => .r R none (some n)
  | .a (.inn R n) => .r R (some n) none

/-- An equation of the ontology clause under the engine's substitution. -/
def eqI (τ : ℕ → Option (NT F)) (q : OT F × OT F) : HyperSelfRun.EA F Con Rol :=
  .e (HyperSelf.tX τ q.1) (HyperSelf.tX τ q.2)

/-- The Hyper conclusion. -/
def hyperK (τ : ℕ → Option (NT F)) (oc : SClauseE F Con Rol)
    (prem : SAt F Con Rol → KC F Con Rol) : KC F Con Rol :=
  ⟨(oc.body.map prem).foldr (fun c B => c.body ∪ B) ∅,
    (oc.body.map (fun g => (prem g).head.erase (true, toEA (HyperSelf.instE τ g)))).foldr (· ∪ ·) ∅ ∪
      (oc.head.map (fun a => (true, toEA (HyperSelf.instE τ a)))).toFinset ∪
      (oc.heq.map (fun q => (true, eqI τ q))).toFinset ∪
      (oc.hne.map (fun q => (false, eqI τ q))).toFinset⟩

/-- An interface atom: a predicate over `x` and `y` only. -/
def IfcA (a : HyperSelfRun.EA F Con Rol) : Prop :=
  isP a = true ∧ ∀ u ∈ tms a, u = none ∨ u = some .y

/-- A Succ atom along `f_i`: a predicate over `x` and `f_i(x)` only. -/
def SuccA (i : F) (a : HyperSelfRun.EA F Con Rol) : Prop :=
  isP a = true ∧ ∀ u ∈ tms a, u = none ∨ u = some (.f i)

/-- KM's one-position rewrite on a head literal (calc.rs `Lit::rewrite`,
equations and inequations at their larger side). -/
def rwL (l r : EqGlobal.LT F) : HyperSelfRun.EA F Con Rol → Option (HyperSelfRun.EA F Con Rol)
  | .e s t => if s = l then some (.e r t) else none
  | a => a.rw l r

/-- The clauses KM's rules derive. -/
inductive Der (O : List (SClauseE F Con Rol)) (init : Ctx → KC F Con Rol → Prop)
    (succ : Ctx → F → Option Ctx) : Ctx → KC F Con Rol → Prop where
  | init {v c} : init v c → Der O init succ v c
  | hyper {v} {oc : SClauseE F Con Rol} (τ : ℕ → Option (NT F)) (prem : SAt F Con Rol → KC F Con Rol) :
      oc ∈ O → (∀ g ∈ oc.body, Der O init succ v (prem g)) →
      (∀ g ∈ oc.body, (true, toEA (HyperSelf.instE τ g)) ∈ (prem g).head) →
      Der O init succ v (hyperK τ oc prem)
  | pred {u v i c} (body : List (HyperSelfRun.EA F Con Rol)) (prem : HyperSelfRun.EA F Con Rol → KC F Con Rol) :
      succ u i = some v → Der O init succ v c → (∀ a ∈ c.body, a ∈ body) →
      (∀ a ∈ c.body, IfcA a) → (∀ k ∈ c.head, IfcA k.2) →
      (∀ a ∈ body, Der O init succ u (prem a)) → (∀ a ∈ body, (true, a.app (bwd i)) ∈ (prem a).head) →
      Der O init succ u ⟨(body.map prem).foldr (fun d B => d.body ∪ B) ∅,
        (body.map (fun a => (prem a).head.erase (true, a.app (bwd i)))).foldr (· ∪ ·) ∅ ∪
          c.head.image (fun k => (k.1, k.2.app (bwd i)))⟩
  | succ {u v i c a} : succ u i = some v → Der O init succ u c → (true, a) ∈ c.head →
      (SuccA i a ∨ IfcA a ∧ ∀ u ∈ tms a, u = none) →
      Der O init succ v ⟨{a.app (fwd i)}, {(true, a.app (fwd i))}⟩
  | eq {v c₀ c l r b a a'} : Der O init succ v c₀ → Der O init succ v c → (true, .e l r) ∈ c₀.head →
      (b, a) ∈ c.head → rwL l r a = some a' →
      Der O init succ v ⟨c.body ∪ c₀.body, insert (b, a') (c.head.erase (b, a)) ∪ c₀.head.erase (true, .e l r)⟩
  | factor {v c s t t'} : Der O init succ v c → (true, .e s t) ∈ c.head → (true, .e s t') ∈ c.head →
      Der O init succ v ⟨c.body, insert (false, .e t t') (c.head.erase (true, .e s t))⟩
  | ineq {v c t} : Der O init succ v c → (false, .e t t) ∈ c.head →
      Der O init succ v ⟨c.body, c.head.erase (false, .e t t)⟩

/-- **The invariant** on one atom. -/
def LoopInvA (Lr : Rol → Prop) (a : HyperSelfRun.EA F Con Rol) : Prop :=
  (∀ R s t, a = .r R s t → (s = t ∨ (s ≠ none ∧ t ≠ none)) → Lr R) ∧
    ∀ s t, a = .e s t → s ≠ none ∧ t ≠ none

def LoopInv (Lr : Rol → Prop) (c : KC F Con Rol) : Prop :=
  (∀ a ∈ c.body, LoopInvA Lr a) ∧ ∀ k ∈ c.head, LoopInvA Lr k.2

theorem mem_foldr_union {α β : Type} [DecidableEq β] {f : α → Finset β} {L : List α} {x : β} :
    x ∈ (L.map f).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ L, x ∈ f a := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem mem_foldr_body {α : Type} {f : α → KC F Con Rol} {L : List α} {x : HyperSelfRun.EA F Con Rol} :
    x ∈ (L.map f).foldr (fun d B => d.body ∪ B) ∅ ↔ ∃ a ∈ L, x ∈ (f a).body := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- A non-foreign instance atom satisfies the invariant. -/
theorem inv_toEA {Lr : Rol → Prop} {b : LAX F Con Rol} (hb : ¬ Foreign Lr b) : LoopInvA Lr (toEA b) := by
  rcases b with (B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩) | R
  all_goals refine ⟨fun R' s t h hst => ?_, fun s t h => ?_⟩
  all_goals simp only [toEA, reduceCtorEq, EA.r.injEq] at h
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := h
       first | (simp only [Foreign, not_not] at hb; exact hb) | (simp at hst; done))
    | skip

theorem foreign_of {Lr : Rol → Prop} {b : LAX F Con Rol} (h : LoopInvA Lr (toEA b)) : ¬ Foreign Lr b := by
  rcases b with (B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩) | R <;> simp only [Foreign, not_false_eq_true, not_not]
  exact h.1 R none none rfl (Or.inl rfl)

theorem tX_ne {τ : ℕ → Option (NT F)} {oc : SClauseE F Con Rol} (hτ : ∀ j ∈ eqVars oc, τ j ≠ none)
    {q : OT F × OT F} (hq : q ∈ oc.heq ++ oc.hne) : HyperSelf.tX τ q.1 ≠ none ∧ HyperSelf.tX τ q.2 ≠ none := by
  have hv : ∀ t ∈ [q.1, q.2], tX τ t ≠ none := by
    intro t ht
    rcases t with j | i
    · exact hτ j (List.mem_flatMap.2 ⟨q, hq, List.mem_filterMap.2 ⟨.z j, ht, rfl⟩⟩)
    · simp [HyperSelf.tX]
  exact ⟨hv _ (by simp), hv _ (by simp)⟩

/-- The substitutions keep the invariant on interface and Succ atoms. -/
theorem inv_bwd {Lr : Rol → Prop} (i : F) {a : HyperSelfRun.EA F Con Rol} (hI : IfcA a)
    (h : LoopInvA Lr a) : LoopInvA Lr (a.app (bwd i)) := by
  obtain ⟨hP, hT⟩ := hI
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · exact ⟨fun _ _ _ h' => by simp [EA.app] at h', fun _ _ h' => by simp [EA.app] at h'⟩
  · refine ⟨fun R' s' t' he hst => ?_, fun _ _ h' => by simp [EA.app] at h'⟩
    simp only [EA.app, EA.r.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    apply h.1 R s t rfl
    have hs := hT s (by simp [tms]); have ht := hT t (by simp [tms])
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all [bwd]
  · simp [isP] at hP

theorem inv_fwd {Lr : Rol → Prop} (i : F) {a : HyperSelfRun.EA F Con Rol}
    (hS : SuccA i a ∨ IfcA a ∧ ∀ u ∈ tms a, u = none) (h : LoopInvA Lr a) :
    LoopInvA Lr (a.app (fwd i)) := by
  have hP : isP a = true := by rcases hS with h | h; exact h.1; exact h.1.1
  have hT : ∀ u ∈ tms a, u = none ∨ u = some (.f i) := by
    rcases hS with h | h
    · exact h.2
    · exact fun u hu => Or.inl (h.2 u hu)
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · exact ⟨fun _ _ _ h' => by simp [EA.app] at h', fun _ _ h' => by simp [EA.app] at h'⟩
  · refine ⟨fun R' s' t' he hst => ?_, fun _ _ h' => by simp [EA.app] at h'⟩
    simp only [EA.app, EA.r.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    apply h.1 R s t rfl
    have hs := hT s (by simp [tms]); have ht := hT t (by simp [tms])
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all [fwd]
  · simp [isP] at hP

theorem inv_rw {Lr : Rol → Prop} {l r : EqGlobal.LT F} (hl : l ≠ none) (hr : r ≠ none)
    {a a' : HyperSelfRun.EA F Con Rol} (hw : rwL l r a = some a') (h : LoopInvA Lr a) :
    LoopInvA Lr a' := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [rwL, EA.rw] at hw; split_ifs at hw; simp only [Option.some.injEq] at hw; subst hw
    exact ⟨fun _ _ _ h' => by simp at h', fun _ _ h' => by simp at h'⟩
  · simp only [rwL, EA.rw] at hw
    refine ⟨fun R' s' t' he hst => ?_, fun _ _ h' => ?_⟩
    · split_ifs at hw with h1 h2 <;> simp only [Option.some.injEq] at hw <;> subst hw <;>
        simp only [EA.r.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> apply h.1 R s t rfl
      · subst h1
        rcases hst with h' | ⟨-, h'⟩
        · by_cases ht : t = none
          · subst ht; exact absurd h' hr
          · exact Or.inr ⟨hl, ht⟩
        · exact Or.inr ⟨hl, h'⟩
      · subst h2
        rcases hst with h' | ⟨h', -⟩
        · by_cases hs : s = none
          · subst hs; exact absurd h'.symm hr
          · exact Or.inr ⟨hs, hl⟩
        · exact Or.inr ⟨h', hl⟩
    · split_ifs at hw <;> simp only [Option.some.injEq] at hw <;> subst hw <;> simp at h'
  · simp only [rwL] at hw; split_ifs at hw with h1; simp only [Option.some.injEq] at hw; subst hw
    refine ⟨fun _ _ _ h' => by simp at h', fun s' t' h' => ?_⟩
    simp only [EA.e.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hr, (h.2 _ _ rfl).2⟩

/-- **The whole-run induction.** -/
theorem der_inv {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)} (hO : ∀ oc ∈ O, LoopOK Lr oc)
    {init : Ctx → KC F Con Rol → Prop} (hinit : ∀ v c, init v c → LoopInv Lr c)
    {succ : Ctx → F → Option Ctx} {v : Ctx} {c : KC F Con Rol} (h : Der O init succ v c) :
    LoopInv Lr c := by
  induction h with
  | init h => exact hinit _ _ h
  | @hyper v oc τ prem hoc hD hM ih =>
    have hb : ∀ g ∈ oc.body, ¬ Foreign Lr (HyperSelf.instE τ g) := fun g hg =>
      foreign_of ((ih g hg).2 _ (hM g hg))
    obtain ⟨hhead, hτ⟩ := HyperSelfRun.hyper_noForeign (hO oc hoc) hb
    refine ⟨fun a ha => ?_, fun k hk => ?_⟩
    · obtain ⟨g, hg, hag⟩ := mem_foldr_body.1 ha
      exact (ih g hg).1 a hag
    · simp only [hyperK, Finset.mem_union, List.mem_toFinset, List.mem_map] at hk
      rcases hk with ((h | ⟨a, ha, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · obtain ⟨g, hg, hkg⟩ := mem_foldr_union.1 h
        exact (ih g hg).2 k (Finset.mem_erase.1 hkg).2
      · exact inv_toEA (hhead a ha)
      · exact ⟨fun _ _ _ h _ => by simp [eqI] at h, fun s t h => by
          simp only [eqI, EA.e.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact tX_ne hτ (List.mem_append_left _ hq)⟩
      · exact ⟨fun _ _ _ h _ => by simp [eqI] at h, fun s t h => by
          simp only [eqI, EA.e.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact tX_ne hτ (List.mem_append_right _ hq)⟩
  | @pred u v i c body prem hs hD hsub hIb hIh hDp hMp ih ihp =>
    refine ⟨fun a ha => ?_, fun k hk => ?_⟩
    · obtain ⟨g, hg, hag⟩ := mem_foldr_body.1 ha
      exact (ihp g hg).1 a hag
    · rcases Finset.mem_union.1 hk with h | h
      · obtain ⟨g, hg, hkg⟩ := mem_foldr_union.1 h
        exact (ihp g hg).2 k (Finset.mem_erase.1 hkg).2
      · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h
        exact inv_bwd i (hIh k' hk') (ih.2 k' hk')
  | @succ u v i c a hs hD hk hS ih =>
    have h := inv_fwd i hS (ih.2 _ hk)
    exact ⟨fun b hb => by simp at hb; rw [hb]; exact h, fun k hk => by simp at hk; rw [hk]; exact h⟩
  | @eq v c₀ c l r b a a' hD₀ hD hk₀ hk hw ih₀ ih =>
    have hlr := (ih₀.2 _ hk₀).2 l r rfl
    refine ⟨fun x hx => ?_, fun k hk' => ?_⟩
    · rcases Finset.mem_union.1 hx with h | h
      · exact ih.1 x h
      · exact ih₀.1 x h
    · rcases Finset.mem_union.1 hk' with h | h
      · rcases Finset.mem_insert.1 h with h' | h'
        · subst h'; exact inv_rw hlr.1 hlr.2 hw (ih.2 _ hk)
        · exact ih.2 k (Finset.mem_erase.1 h').2
      · exact ih₀.2 k (Finset.mem_erase.1 h).2
  | @factor v c s t t' hD hk hk' ih =>
    refine ⟨ih.1, fun k hk'' => ?_⟩
    rcases Finset.mem_insert.1 hk'' with h | h
    · subst h
      exact ⟨fun _ _ _ h _ => by simp at h, fun s₁ t₁ h => by
        simp only [EA.e.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨((ih.2 _ hk).2 s t rfl).2, ((ih.2 _ hk').2 s t' rfl).2⟩⟩
    · exact ih.2 k (Finset.mem_erase.1 h).2
  | @ineq v c t hD hk ih => exact ⟨ih.1, fun k hk' => ih.2 k (Finset.mem_erase.1 hk').2⟩

/-- **Every Hyper inference of every run is the model's Hyper on `elimSE O`**:
the premises match no foreign loop, so the head has none, no equation
variable is sent to `x`, and `hyperE_fwd` identifies the engine's instance
with the loop-free instance clause `instSE (xsE τ oc) oc ∈ elimSE O`. -/
theorem der_hyper_elimSE {Lr : Rol → Prop} {O : List (SClauseE F Con Rol)}
    (hO : ∀ oc ∈ O, LoopOK Lr oc) {init : Ctx → KC F Con Rol → Prop}
    (hinit : ∀ v c, init v c → LoopInv Lr c) {succ : Ctx → F → Option Ctx} {v : Ctx}
    {oc : SClauseE F Con Rol} (hoc : oc ∈ O) (τ : ℕ → Option (NT F))
    (prem : SAt F Con Rol → KC F Con Rol) (hD : ∀ g ∈ oc.body, Der O init succ v (prem g))
    (hM : ∀ g ∈ oc.body, (true, toEA (HyperSelf.instE τ g)) ∈ (prem g).head) :
    (∀ a ∈ oc.head, ¬ Foreign Lr (HyperSelf.instE τ a)) ∧
      instSE (xsE τ oc) oc ∈ elimSE O ∧
      (oc.body.map (HyperSelf.instE τ)).map HyperSelf.trX =
        (instSE (xsE τ oc) oc).body.map (CBAlg.inst (rest τ)) ∧
      (oc.head.map (HyperSelf.instE τ)).map HyperSelf.trX =
        (instSE (xsE τ oc) oc).head.map (CBAlg.inst (rest τ)) :=
  HyperSelfRun.hyperE_fwd_noForeign hoc (hO oc hoc) (fun g hg =>
    foreign_of ((der_inv hO hinit (hD g hg)).2 _ (hM g hg)))

end ContextCalculus.CBAlg.LoopRun
