import ContextCalculus.CBAlg.HyperSelfRun
import Mathlib.Data.Prod.Lex

/-!
# KM's rewrite of a loop: one position at a time, completed by closure

KM's Eq into a predicate (engine.rs `eq_from_pred`, `build_eq`; calc.rs
`Lit::rewrite`) rewrites **one** position: with `l ≈ r` maximal in `c₀` and a
maximal head literal `p` of `c` whose largest term is `l`, the conclusion has
`p` with its first occurrence of `l` replaced by `r`. On a loop `R(l, l)` the
first rewrite gives `R(r, l)`, which is not a context atom
(`HyperSelfRun.ren_rw_loop`); with the engine's literal order (calc.rs
`lteq`, `pred_lteq_base`) it need not even be maximal in its clause: role
atoms with the same largest term are ordered lexicographically on
`(source, target, role)`, so `R(y, f(x))` lies below `S(f(x), x)`.

This module transcribes the engine's order on head literals (`kle`, default
flags, no ground atoms) and its maximal-head test (`KMax`,
clause.rs `compute_max_head_mask`), and proves:

* `above_l`: in a head whose terms are at most `l` (a Skolem term), a
  predicate literal over `l` is below no literal that is not a predicate
  literal over `l`.
* `exists_kmax`: such a head with a predicate literal over `l` has a maximal
  literal that is a predicate literal over `l`.
* **`full_rw`**: in a clause set closed under KM's one-position Eq into
  predicates (`EqClosed`), for every equation clause `c₀` with `l ≈ r`
  maximal and every clause `c` whose head terms are at most `l`, the clause
  with **every** occurrence of `l` in `c`'s head predicates replaced by `r`
  (and `c₀`'s side literals) is subsumed. So the intermediate `R(r, l)` is
  always completed to `R(r, r)`, though possibly after the other atoms over
  `l` have been rewritten.
* `ren_fullRw`, **`km_supRF`**: after the renaming of context atoms
  (`HyperSelfRun.ren`, the loop `R(t, t)` as the loop concept at `t`) the
  subsumed clause is `EqPred.supRF`: the rewrite of every predicate atom over
  `l`, which is the second disjunct of `EqPred.Closed.supR`. The exact
  one-atom rewrite `EqPred.supR` need not be subsumed (`nv_not_supR`), which
  is why `EqPred.Closed` accepts the full rewrite.
-/

namespace ContextCalculus.CBAlg.LoopRw

open ContextCalculus.PropRes ContextCalculus.CBAlg HyperSelfRun

set_option linter.unusedSectionVars false

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

/-- A head literal: `(true, a)` a positive atom or equation, `(false, s ≈ t)`
an inequation (calc.rs `Lit`). -/
abbrev KL (F Con Rol : Type) := Bool × HyperSelfRun.EA F Con Rol

/-- KM's context clause: body atoms and head literals. -/
structure KC (F Con Rol : Type) where
  body : Finset (HyperSelfRun.EA F Con Rol)
  head : Finset (KL F Con Rol)
deriving DecidableEq

/-- Subsumption (calc.rs `strengthens`, as sets). -/
def KSub (d : KC F Con Rol) (S : Finset (KC F Con Rol)) : Prop :=
  ∃ e ∈ S, e.body ⊆ d.body ∧ e.head ⊆ d.head

/-! ## The engine's literal order -/

section Order

variable (tk : EqGlobal.LT F → ℕ) (rr : Rol → ℕ)

/-- Predicate atoms (not equations). -/
def isP : HyperSelfRun.EA F Con Rol → Bool
  | .e _ _ => false
  | _ => true

/-- The bottom of the order: atoms over the predecessor variable
(calc.rs `is_pred_bottom`). -/
def isBot : HyperSelfRun.EA F Con Rol → Bool
  | .c _ (some .y) => true
  | .r _ none (some .y) => true
  | .r _ (some .y) none => true
  | _ => false

/-- The rank of the largest term. -/
def mt : HyperSelfRun.EA F Con Rol → ℕ
  | .c _ t => tk t
  | .r _ s t => max (tk s) (tk t)
  | .e s _ => tk s

open Classical in
/-- calc.rs `pred_lteq_base` with the default flags. -/
noncomputable def predLe (p₁ p₂ : HyperSelfRun.EA F Con Rol) : Prop :=
  if isBot p₂ then p₁ = p₂ else if isBot p₁ then True else
  match p₁, p₂ with
  | .c B t₁, .c B' t₂ => if t₁ = t₂ then B = B' else tk t₁ < tk t₂
  | .r R s₁ t₁, .r R' s₂ t₂ =>
    if max (tk s₁) (tk t₁) = max (tk s₂) (tk t₂) then
      tk s₁ < tk s₂ ∨ (s₁ = s₂ ∧ (tk t₁ < tk t₂ ∨ (t₁ = t₂ ∧ rr R ≤ rr R')))
    else max (tk s₁) (tk t₁) < max (tk s₂) (tk t₂)
  | .r _ s t, .c _ u => if max (tk s) (tk t) = tk u then False else max (tk s) (tk t) < tk u
  | .c _ u, .r _ s t => if tk u = max (tk s) (tk t) then True else tk u < max (tk s) (tk t)
  | _, _ => False

open Classical in
/-- calc.rs `lteq` (no ground atoms): equations as the multiset extension
of the term order, an (in)equation below a predicate atom with a term at
least its larger side, predicates by `predLe`. -/
noncomputable def kle : KL F Con Rol → KL F Con Rol → Prop
  | (b₁, .e l₁ r₁), (b₂, .e l₂ r₂) =>
    if b₁ = b₂ then tk l₁ < tk l₂ ∨ (l₁ = l₂ ∧ tk r₁ ≤ tk r₂)
    else if b₁ then tk l₁ ≤ tk l₂ else tk l₁ < tk l₂
  | (_, .e l _), (_, .c _ t) => tk l ≤ tk t
  | (_, .e l _), (_, .r _ s t) => tk l ≤ tk s ∨ tk l ≤ tk t
  | (_, .c _ t), (_, .e l _) => ¬ tk l ≤ tk t
  | (_, .r _ s t), (_, .e l _) => ¬ (tk l ≤ tk s ∨ tk l ≤ tk t)
  | (_, p₁), (_, p₂) => predLe tk rr p₁ p₂

/-- A maximal head literal (clause.rs `compute_max_head_mask`: no different
head literal `k` with `a ≤ k`). -/
def KMax (H : Finset (KL F Con Rol)) (a : KL F Con Rol) : Prop :=
  a ∈ H ∧ ∀ k ∈ H, k ≠ a → ¬ kle tk rr a k

end Order

/-! ## Occurrences and rewriting -/

/-- The terms of an atom. -/
def tms : HyperSelfRun.EA F Con Rol → List (EqGlobal.LT F)
  | .c _ t => [t]
  | .r _ s t => [s, t]
  | .e s t => [s, t]

/-- Every term of the literal has rank at most that of `l`. -/
def Bnd (tk : EqGlobal.LT F → ℕ) (l : EqGlobal.LT F) (k : KL F Con Rol) : Prop :=
  ∀ u ∈ tms k.2, tk u ≤ tk l

/-- Occurrences of `l` at rewrite positions of a predicate atom. -/
def occ (l : EqGlobal.LT F) : HyperSelfRun.EA F Con Rol → ℕ
  | .c _ t => if t = l then 1 else 0
  | .r _ s t => (if s = l then 1 else 0) + (if t = l then 1 else 0)
  | .e _ _ => 0

/-- One rewrite step on a head literal (identity if `l` does not occur). -/
def rw1 (l r : EqGlobal.LT F) (k : KL F Con Rol) : KL F Con Rol := (k.1, (k.2.rw l r).getD k.2)

/-- Every occurrence of `l` replaced by `r`. -/
def fullRw (l r : EqGlobal.LT F) : HyperSelfRun.EA F Con Rol → HyperSelfRun.EA F Con Rol
  | .c B t => .c B (if t = l then r else t)
  | .r R s t => .r R (if s = l then r else s) (if t = l then r else t)
  | .e s t => .e s t

def fullK (l r : EqGlobal.LT F) (k : KL F Con Rol) : KL F Con Rol := (k.1, fullRw l r k.2)

/-- The literals reachable from `h` by rewriting. -/
def Part (l r : EqGlobal.LT F) (h k : KL F Con Rol) : Prop :=
  k = h ∨ k = rw1 l r h ∨ k = rw1 l r (rw1 l r h)

theorem rw_some {l r : EqGlobal.LT F} {p : HyperSelfRun.EA F Con Rol} (hp : 0 < occ l p) :
    p.rw l r = some (rw1 l r (true, p)).2 := by
  rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · by_cases hs : s = l <;> by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · simp [occ] at hp

theorem occ_rw1 {l r : EqGlobal.LT F} (hrl : r ≠ l) {k : KL F Con Rol} (hp : 0 < occ l k.2) :
    occ l (rw1 l r k).2 + 1 = occ l k.2 := by
  rcases k with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩
  · by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · by_cases hs : s = l <;> by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · simp [occ] at hp

theorem occ_rw2 {l r : EqGlobal.LT F} (hrl : r ≠ l) (h : KL F Con Rol) :
    occ l (rw1 l r (rw1 l r h)).2 = 0 := by
  rcases h with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩
  · by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · by_cases hs : s = l <;> by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ]
  · simp [rw1, EA.rw, occ]

theorem part_rw1 {l r : EqGlobal.LT F} (hrl : r ≠ l) {h k : KL F Con Rol} (hk : Part l r h k)
    (hp : 0 < occ l k.2) : Part l r h (rw1 l r k) := by
  rcases hk with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · rw [occ_rw2 hrl] at hp; exact absurd hp (lt_irrefl _)

theorem part_full {l r : EqGlobal.LT F} (hrl : r ≠ l) {h k : KL F Con Rol} (hk : Part l r h k)
    (h0 : occ l k.2 = 0) : k = fullK l r h := by
  rcases h with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩ <;> rcases hk with rfl | rfl | rfl
  all_goals first
    | (by_cases ht : t = l <;> by_cases hs : s = l <;> simp_all [rw1, EA.rw, occ, fullK, fullRw])
    | (by_cases ht : t = l <;> simp_all [rw1, EA.rw, occ, fullK, fullRw])
    | simp_all [rw1, EA.rw, occ, fullK, fullRw]

theorem part_bnd {tk : EqGlobal.LT F → ℕ} {l r : EqGlobal.LT F} (hrl : tk r < tk l)
    {h k : KL F Con Rol} (hk : Part l r h k) (hb : Bnd tk l h) : Bnd tk l k := by
  have h1 : ∀ k : KL F Con Rol, Bnd tk l k → Bnd tk l (rw1 l r k) := by
    rintro ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩ hk u hu <;>
      simp only [rw1, EA.rw, Bnd, tms] at hk hu <;> (try split_ifs at hu) <;>
      simp only [Option.getD_some, Option.getD_none, tms, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hu <;>
      rcases hu with rfl | rfl <;> first | omega | (apply hk; simp)
  rcases hk with rfl | rfl | rfl
  · exact hb
  · exact h1 _ hb
  · exact h1 _ (h1 _ hb)

/-! ## Predicate literals over `l` are on top -/

section Top

variable {tk : EqGlobal.LT F → ℕ} {rr : Rol → ℕ}

theorem isBot_false {l : EqGlobal.LT F} {i : F} (hl : l = some (.f i)) {p : HyperSelfRun.EA F Con Rol}
    (hp : 0 < occ l p) : isBot p = false := by
  subst hl
  rcases p with ⟨B, (_ | _ | j)⟩ | ⟨R, (_ | _ | j), (_ | _ | k)⟩ | ⟨s, t⟩ <;> simp_all [occ, isBot]

theorem mt_eq {l : EqGlobal.LT F} {p : HyperSelfRun.EA F Con Rol} (hp : 0 < occ l p)
    (hb : ∀ u ∈ tms p, tk u ≤ tk l) : mt tk p = tk l := by
  rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩ <;> simp only [occ, tms] at hp hb
  · split_ifs at hp with h
    · subst h; rfl
    · simp at hp
  · have h1 := hb s (by simp); have h2 := hb t (by simp)
    simp only [mt]
    by_cases hs : s = l
    · subst hs; omega
    · by_cases ht : t = l
      · subst ht; omega
      · simp [hs, ht] at hp
  · simp at hp

theorem mt_lt (hinj : Function.Injective tk) {l : EqGlobal.LT F} {p : HyperSelfRun.EA F Con Rol} (hp : occ l p = 0)
    (hP : isP p = true) (hb : ∀ u ∈ tms p, tk u ≤ tk l) : mt tk p < tk l := by
  have hne : ∀ u ∈ tms p, u ≠ l := by
    rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
    · by_cases ht : t = l <;> simp_all [occ, tms]
    · by_cases hs : s = l <;> by_cases ht : t = l <;> simp_all [occ, tms]
    · simp [isP] at hP
  have hlt : ∀ u ∈ tms p, tk u < tk l := fun u hu =>
    lt_of_le_of_ne (hb u hu) (fun h => hne u hu (hinj h))
  rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · exact hlt t (by simp [tms])
  · have := hlt s (by simp [tms]); have := hlt t (by simp [tms]); simp only [mt]; omega
  · simp [isP] at hP

/-- **A predicate literal over `l` is below no other kind of literal.** -/
theorem above_l (hinj : Function.Injective tk) {l : EqGlobal.LT F} {i : F} (hl : l = some (.f i))
    {p : HyperSelfRun.EA F Con Rol} (hp : 0 < occ l p) (hpb : ∀ u ∈ tms p, tk u ≤ tk l) {b : Bool}
    {k : KL F Con Rol} (hkb : Bnd tk l k) (hk : ¬ (isP k.2 = true ∧ 0 < occ l k.2)) :
    ¬ kle tk rr (b, p) k := by
  have hbot := isBot_false hl hp
  have hmt := mt_eq hp hpb
  rcases k with ⟨b', k⟩
  have hkb' : ∀ u ∈ tms k, tk u ≤ tk l := hkb
  intro hle
  by_cases hkP : isP k = true
  · have h0 : occ l k = 0 := Nat.eq_zero_of_not_pos (fun h => hk ⟨hkP, h⟩)
    have hlt := mt_lt hinj h0 hkP hkb'
    have hpk : p ≠ k := fun h => by subst h; omega
    rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩ <;> rcases k with ⟨B', t'⟩ | ⟨R', s', t'⟩ | ⟨s', t'⟩
    all_goals (try (simp [isP, occ] at hkP hp; done))
    all_goals simp only [kle, predLe, hbot, mt] at hle hlt hmt
    all_goals ((try split_ifs at hle) <;> simp_all <;> omega)
  · rcases k with ⟨B', t'⟩ | ⟨R', s', t'⟩ | ⟨s', t'⟩
    · simp [isP] at hkP
    · simp [isP] at hkP
    · have := hkb' s' (by simp [tms])
      rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
      · have ht : t = l := by by_contra ht; simp [occ, ht] at hp
        subst ht; simp only [kle] at hle; omega
      · simp only [kle] at hle
        apply hle
        by_cases hs : s = l
        · subst hs; exact Or.inl this
        · have ht : t = l := by by_contra ht; simp [occ, hs, ht] at hp
          subst ht; exact Or.inr this
      · simp [occ] at hp

open Classical in
/-- The key of a predicate literal over `l`: roles above concepts, roles
lexicographically on `(source, target, role)`. -/
noncomputable def key (tk : EqGlobal.LT F → ℕ) (rr : Rol → ℕ) : KL F Con Rol → ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))
  | (_, .r R s t) => toLex (1, toLex (tk s, toLex (tk t, rr R)))
  | _ => toLex (0, toLex (0, toLex (0, 0)))

theorem key_lt (hinj : Function.Injective tk) (hrr : Function.Injective rr) {l : EqGlobal.LT F}
    {i : F} (hl : l = some (.f i)) {a k : KL F Con Rol} (ha1 : a.1 = true) (hk1 : k.1 = true)
    (hap : 0 < occ l a.2) (hkp : 0 < occ l k.2) (hab : Bnd tk l a) (hkb : Bnd tk l k)
    (hne : k ≠ a) (hle : kle tk rr a k) : key tk rr a < key tk rr k := by
  rcases a with ⟨b, p⟩; rcases k with ⟨b', q⟩
  simp only at ha1 hk1 hap hkp; subst ha1; subst hk1
  have hb1 : isBot p = false := isBot_false hl hap
  have hb2 : isBot q = false := isBot_false hl hkp
  have hm1 := mt_eq hap hab
  have hm2 := mt_eq hkp hkb
  rcases p with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · rcases q with ⟨B', t'⟩ | ⟨R', s', t'⟩ | ⟨s', t'⟩
    · have h1 : t = l := by by_contra h; simp [occ, h] at hap
      have h2 : t' = l := by by_contra h; simp [occ, h] at hkp
      subst h1; subst h2
      simp only [kle, predLe, hb1, hb2, Bool.false_eq_true, if_false, if_true] at hle
      subst hle; exact absurd rfl hne
    · simp [key, Prod.Lex.toLex_lt_toLex]
    · simp [occ] at hkp
  · rcases q with ⟨B', t'⟩ | ⟨R', s', t'⟩ | ⟨s', t'⟩
    · simp only [kle, predLe, hb1, hb2, mt, Bool.false_eq_true, if_false] at hle hm1 hm2
      rw [if_pos (by omega)] at hle; exact hle.elim
    · simp only [kle, predLe, hb1, hb2, mt, Bool.false_eq_true, if_false] at hle hm1 hm2
      rw [if_pos (by omega)] at hle
      rcases hle with h | ⟨rfl, h | ⟨rfl, h⟩⟩
      · simp [key, Prod.Lex.toLex_lt_toLex, h]
      · simp [key, Prod.Lex.toLex_lt_toLex, h]
      · rcases lt_or_eq_of_le h with h | h
        · simp [key, Prod.Lex.toLex_lt_toLex, h]
        · have := hrr h; subst this; exact absurd rfl hne
    · simp [occ] at hkp
  · simp [occ] at hap

/-- **A maximal literal over `l` exists.** -/
theorem exists_kmax (hinj : Function.Injective tk) (hrr : Function.Injective rr) {l : EqGlobal.LT F}
    {i : F} (hl : l = some (.f i)) {H : Finset (KL F Con Rol)} (hb : ∀ k ∈ H, Bnd tk l k)
    (hw : ∀ k ∈ H, isP k.2 = true → k.1 = true) (hex : ∃ k ∈ H, isP k.2 = true ∧ 0 < occ l k.2) :
    ∃ p, (true, p) ∈ H ∧ isP p = true ∧ 0 < occ l p ∧ KMax tk rr H (true, p) := by
  classical
  let L := H.filter (fun k => isP k.2 = true ∧ 0 < occ l k.2)
  obtain ⟨k₀, hk₀, hex'⟩ := hex
  obtain ⟨a, haL, hmax⟩ := Finset.exists_max_image L (key tk rr) ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hex'⟩⟩
  obtain ⟨haH, haP, hao⟩ := Finset.mem_filter.1 haL
  rcases a with ⟨b, p⟩
  have hb1 : b = true := hw _ haH haP
  subst hb1
  refine ⟨p, haH, haP, hao, haH, fun k hk hne hle => ?_⟩
  by_cases hkL : isP k.2 = true ∧ 0 < occ l k.2
  · have hk1 := hw k hk hkL.1
    have := key_lt hinj hrr hl rfl hk1 hao hkL.2 (hb _ haH) (hb k hk) hne hle
    exact absurd (hmax k (Finset.mem_filter.2 ⟨hk, hkL⟩)) (not_le.2 this)
  · exact above_l hinj hl hao (hb _ haH) (hb k hk) hkL hle

end Top

/-! ## Closure under the one-position rewrite gives the full rewrite -/

/-- KM's Eq conclusion (engine.rs `build_eq` for a predicate target). -/
def eqC (c₀ c : KC F Con Rol) (l r : EqGlobal.LT F) (p p' : HyperSelfRun.EA F Con Rol) : KC F Con Rol :=
  ⟨c.body ∪ c₀.body, insert (true, p') (c.head.erase (true, p)) ∪ c₀.head.erase (true, .e l r)⟩

/-- Closure under KM's Eq into predicates modulo subsumption: `l ≈ r`
maximal in `c₀`, a maximal predicate `p` of `c` with largest term `l`
(engine.rs `eq_from_pred`: `s == max_term`). -/
def EqClosed (tk : EqGlobal.LT F → ℕ) (rr : Rol → ℕ) (S : Finset (KC F Con Rol)) : Prop :=
  ∀ c₀ ∈ S, ∀ c ∈ S, ∀ (l r : EqGlobal.LT F) (p p' : HyperSelfRun.EA F Con Rol),
    KMax tk rr c₀.head (true, .e l r) → KMax tk rr c.head (true, p) → isP p = true →
    mt tk p = tk l → p.rw l r = some p' → KSub (eqC c₀ c l r p p') S

/-- The full rewrite of `c` by the equation of `c₀`. -/
def fullC (c₀ c : KC F Con Rol) (l r : EqGlobal.LT F) : KC F Con Rol :=
  ⟨c.body ∪ c₀.body, c.head.image (fullK l r) ∪ c₀.head.erase (true, .e l r)⟩

/-- The side literals of a maximal equation: below `l`, no predicate over `l`. -/
theorem side_of_kmax {tk : EqGlobal.LT F → ℕ} {rr : Rol → ℕ} {H : Finset (KL F Con Rol)}
    {l r : EqGlobal.LT F} (hM : KMax tk rr H (true, .e l r))
    (hor : ∀ k ∈ H, ∀ s t, k.2 = .e s t → tk t < tk s) :
    ∀ k ∈ H, k ≠ (true, .e l r) → Bnd tk l k ∧ ¬ (isP k.2 = true ∧ 0 < occ l k.2) := by
  intro k hk hne
  have hnle := hM.2 k hk hne
  rcases k with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩
  · simp only [kle, not_le] at hnle
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · simp only [tms, List.mem_singleton] at hu; subst hu; omega
    · have := h.2; simp only [occ] at this; split_ifs at this with h'
      · subst h'; omega
      · simp at this
  · simp only [kle, not_or, not_le] at hnle
    refine ⟨fun u hu => ?_, fun h => ?_⟩
    · simp only [tms, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> omega
    · have := h.2; simp only [occ] at this
      split_ifs at this with h1 h2 h2 <;> first | (subst h1; omega) | (subst h2; omega) | simp at this
  · have ho := hor _ hk s t rfl
    refine ⟨fun u hu => ?_, fun h => by simp [isP] at h⟩
    simp only [tms, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    have hsl : tk s ≤ tk l := by
      simp only [kle] at hnle
      split_ifs at hnle with h1 h2 <;> simp_all <;> omega
    rcases hu with rfl | rfl <;> omega

/-- **KM's one-position rewrite, closed, gives the full rewrite.** -/
theorem full_rw {tk : EqGlobal.LT F → ℕ} {rr : Rol → ℕ} (hinj : Function.Injective tk)
    (hrr : Function.Injective rr) {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → tk t < tk s)
    (hEq : EqClosed tk rr S) {l r : EqGlobal.LT F} {i : F} (hl : l = some (.f i))
    {c₀ c : KC F Con Rol} (hc₀ : c₀ ∈ S) (hc : c ∈ S) (hM₀ : KMax tk rr c₀.head (true, .e l r))
    (hbc : ∀ k ∈ c.head, Bnd tk l k) : KSub (fullC c₀ c l r) S := by
  classical
  have hrl : tk r < tk l := hor c₀ hc₀ _ hM₀.1 l r rfl
  have hrl' : r ≠ l := fun h => by rw [h] at hrl; exact lt_irrefl _ hrl
  have hside := side_of_kmax hM₀ (hor c₀ hc₀)
  let μ : KC F Con Rol → ℕ := fun d => ∑ k ∈ d.head, occ l k.2
  let Good : KC F Con Rol → Prop := fun d => d.body ⊆ c.body ∪ c₀.body ∧
    ∀ k ∈ d.head, k ∈ c₀.head.erase (true, .e l r) ∨ ∃ h ∈ c.head, Part l r h k
  suffices key : ∀ n, ∀ d ∈ S, μ d ≤ n → Good d → KSub (fullC c₀ c l r) S by
    exact key _ c hc le_rfl ⟨Finset.subset_union_left, fun k hk => Or.inr ⟨k, hk, Or.inl rfl⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hd hμ hG
  have hbd : ∀ k ∈ d.head, Bnd tk l k := by
    intro k hk
    rcases hG.2 k hk with h | ⟨h, hh, hp⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h
      exact (hside k hm hne).1
    · exact part_bnd hrl hp (hbc h hh)
  by_cases hex : ∃ k ∈ d.head, isP k.2 = true ∧ 0 < occ l k.2
  · obtain ⟨p, hpd, hpP, hpo, hpM⟩ := exists_kmax hinj hrr hl hbd (hw d hd) hex
    have hmt : mt tk p = tk l := mt_eq hpo (hbd _ hpd)
    have hrw := rw_some (r := r) hpo
    obtain ⟨e, he, heb, heh⟩ := hEq c₀ hc₀ d hd l r p _ hM₀ hpM hpP hmt hrw
    have hdecr : μ e < μ d := by
      have h1 : μ e ≤ ∑ k ∈ eqC c₀ d l r p (rw1 l r (true, p)).2 |>.head, occ l k.2 :=
        Finset.sum_le_sum_of_subset heh
      have hU : ∀ (A B : Finset (KL F Con Rol)), ∑ k ∈ A ∪ B, occ l k.2 ≤
          ∑ k ∈ A, occ l k.2 + ∑ k ∈ B, occ l k.2 := fun A B => by
        have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun k => occ l k.2); omega
      have hI : ∀ (a : KL F Con Rol) (A : Finset (KL F Con Rol)), ∑ k ∈ insert a A, occ l k.2 ≤
          occ l a.2 + ∑ k ∈ A, occ l k.2 := fun a A => by
        by_cases ha : a ∈ A
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]
      have h2 : ∑ k ∈ (eqC c₀ d l r p (rw1 l r (true, p)).2).head, occ l k.2 ≤
          occ l (rw1 l r (true, p)).2 + ∑ k ∈ d.head.erase (true, p), occ l k.2 +
            ∑ k ∈ c₀.head.erase (true, .e l r), occ l k.2 := by
        simp only [eqC]
        have := hU (insert (true, (rw1 l r (true, p)).2) (d.head.erase (true, p)))
          (c₀.head.erase (true, .e l r))
        have := hI (true, (rw1 l r (true, p)).2) (d.head.erase (true, p))
        simp only at this
        omega
      have h3 : ∑ k ∈ c₀.head.erase (true, .e l r), occ l k.2 = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hk
        have := (hside k hm hne).2
        by_contra h0
        rcases k with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩
        · exact this ⟨rfl, Nat.pos_of_ne_zero h0⟩
        · exact this ⟨rfl, Nat.pos_of_ne_zero h0⟩
        · simp [occ] at h0
      have h4 : ∑ k ∈ d.head.erase (true, p), occ l k.2 + occ l p = ∑ k ∈ d.head, occ l k.2 :=
        Finset.sum_erase_add d.head (fun k => occ l k.2) hpd
      have h5 : occ l (rw1 l r (true, p)).2 + 1 = occ l p := occ_rw1 hrl' (k := (true, p)) hpo
      have h1' : ∑ k ∈ e.head, occ l k.2 ≤
          ∑ k ∈ (eqC c₀ d l r p (rw1 l r (true, p)).2).head, occ l k.2 := h1
      show ∑ k ∈ e.head, occ l k.2 < ∑ k ∈ d.head, occ l k.2
      omega
    refine ih (μ e) (by omega) e he le_rfl ⟨fun a ha => ?_, fun k hk => ?_⟩
    · rcases Finset.mem_union.1 (heb ha) with h | h
      · exact hG.1 h
      · exact Finset.mem_union_right _ h
    · rcases Finset.mem_union.1 (heh hk) with h | h
      · rcases Finset.mem_insert.1 h with h' | h'
        · subst h'
          rcases hG.2 _ hpd with h'' | ⟨h₁, hh₁, hp₁⟩
          · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h''
            exact absurd ⟨hpP, hpo⟩ (hside _ hm hne).2
          · exact Or.inr ⟨h₁, hh₁, part_rw1 hrl' hp₁ hpo⟩
        · exact hG.2 k (Finset.mem_erase.1 h').2
      · exact Or.inl h
  · push Not at hex
    refine ⟨d, hd, hG.1, fun k hk => ?_⟩
    rcases hG.2 k hk with h | ⟨h, hh, hp⟩
    · exact Finset.mem_union_right _ h
    · have h0 : occ l k.2 = 0 := by
        by_cases hP : isP k.2 = true
        · exact Nat.le_zero.1 (hex k hk hP)
        · rcases k with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩ <;> simp_all [isP, occ]
      rw [part_full hrl' hp h0]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)

/-! ## After the renaming: `EqPred.supRF` -/

/-- The renaming of a context atom commutes with the full rewrite, for an
equation that does not mention `x`. -/
theorem ren_fullRw {l r : EqGlobal.LT F} (hl : l ≠ none) (hr : r ≠ none)
    {a : HyperSelfRun.EA F Con Rol} {g : EqGlobal.GA F (Con ⊕ Rol) Rol} (ha : ren a = some g) :
    ren (fullRw l r a) = some (EqPred.rwP l r g) := by
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩
  · simp only [ren, Option.some.injEq] at ha; subst ha; simp [fullRw, ren, EqPred.rwP]
  · simp only [ren] at ha
    split_ifs at ha with h1 h2 h3 <;> simp only [Option.some.injEq, reduceCtorEq] at ha <;> subst ha
    · subst h1; simp [fullRw, ren, EqPred.rwP]
    · subst h2
      have h1' : t ≠ none := fun h => h1 h.symm
      have hsb : (if t = l then r else t) ≠ none := by split_ifs <;> simp_all
      simp [fullRw, ren, EqPred.rwP, Ne.symm hl, Ne.symm hsb]
    · subst h3
      have hsb : (if s = l then r else s) ≠ none := by split_ifs <;> simp_all
      simp [fullRw, ren, EqPred.rwP, Ne.symm hl, hsb]
  · simp only [ren, Option.some.injEq] at ha; subst ha; simp [fullRw, ren, EqPred.rwP]

/-- Every atom of the clause is a context atom (has a renaming). -/
def AllRen (c : KC F Con Rol) : Prop :=
  (∀ a ∈ c.body, ren a ≠ none) ∧ ∀ k ∈ c.head, ren k.2 ≠ none

/-- The renamed clause: body atoms and inequations negative, the other head
literals positive (`EqGlobal`'s clauses over the loop concepts). -/
def renC (c : KC F Con Rol) : EqGlobal.GC F (Con ⊕ Rol) Rol :=
  ⟨c.body.biUnion (fun a => (ren a).toFinset) ∪
      (c.head.filter (fun k => k.1 = false)).biUnion (fun k => (ren k.2).toFinset),
    (c.head.filter (fun k => k.1 = true)).biUnion (fun k => (ren k.2).toFinset)⟩

open Classical in
/-- The renamed state: the renamings of the clauses made of context atoms. -/
noncomputable def renS (S : Finset (KC F Con Rol)) : Finset (EqGlobal.GC F (Con ⊕ Rol) Rol) :=
  (S.filter AllRen).image renC

/-- **The run-level Eq step on loops.** A state closed under KM's one-position
Eq into predicates satisfies, after the renaming, the full-rewrite disjunct
of `EqPred.Closed.supR` for every equation `l ≈ r` that does not mention `x`
and every clause whose head terms are at most `l`. -/
theorem km_supRF {tk : EqGlobal.LT F → ℕ} {rr : Rol → ℕ} (hinj : Function.Injective tk)
    (hrr : Function.Injective rr) {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → tk t < tk s)
    (hEq : EqClosed tk rr S) {l r : EqGlobal.LT F} {i : F} (hl : l = some (.f i)) (hr : r ≠ none)
    {c₀ c : KC F Con Rol} (hc₀ : c₀ ∈ S) (hc : c ∈ S) (hM₀ : KMax tk rr c₀.head (true, .e l r))
    (hbc : ∀ k ∈ c.head, Bnd tk l k) (hR₀ : AllRen c₀) (hR : AllRen c) :
    EqPred.Subsumed (EqPred.supRF (renC c₀) (renC c) l r) (renS S) := by
  classical
  have hln : l ≠ none := by rw [hl]; simp
  obtain ⟨e, he, heb, heh⟩ := full_rw hinj hrr hw hor hEq hl hc₀ hc hM₀ hbc
  -- the atoms of `e` are context atoms
  have hfull : ∀ k ∈ c.head, ∃ g, ren k.2 = some g ∧ ren (fullK l r k).2 = some (EqPred.rwP l r g) := by
    intro k hk
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hR.2 k hk)
    exact ⟨g, hg, ren_fullRw hln hr hg⟩
  have hheadE : ∀ k ∈ e.head, (∃ k' ∈ c.head, k = fullK l r k') ∨
      (k ∈ c₀.head ∧ k ≠ (true, .e l r)) := by
    intro k hk
    rcases Finset.mem_union.1 (heh hk) with h | h
    · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨k', hk', rfl⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.1 h
      exact Or.inr ⟨hm, hne⟩
  have hRe : AllRen e := by
    refine ⟨fun a ha => ?_, fun k hk => ?_⟩
    · rcases Finset.mem_union.1 (heb ha) with h | h
      · exact hR.1 a h
      · exact hR₀.1 a h
    · rcases hheadE k hk with ⟨k', hk', rfl⟩ | ⟨hm, -⟩
      · obtain ⟨g, -, hg⟩ := hfull k' hk'; rw [hg]; simp
      · exact hR₀.2 k hm
  refine ⟨renC e, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hRe⟩, rfl⟩, ?_, ?_⟩
  · intro g hg
    simp only [renC, EqPred.supRF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Option.mem_toFinset, Option.mem_def] at hg ⊢
    rcases hg with ⟨a, ha, hag⟩ | ⟨k, ⟨hk, hk1⟩, hkg⟩
    · rcases Finset.mem_union.1 (heb ha) with h | h
      · exact Or.inr (Or.inl ⟨a, h, hag⟩)
      · exact Or.inl (Or.inl ⟨a, h, hag⟩)
    · rcases hheadE k hk with ⟨k', hk', rfl⟩ | ⟨hm, -⟩
      · -- an inequation: the full rewrite leaves it unchanged
        have hk1' : k'.1 = false := hk1
        have hnP : isP k'.2 = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; rw [hw c hc k' hk' h] at hk1'; cases hk1'
        rcases k' with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩ <;> simp only [isP, reduceCtorEq] at hnP
        exact Or.inr (Or.inr ⟨(b, .e s t), ⟨hk', hk1'⟩, by simpa [fullK, fullRw] using hkg⟩)
      · exact Or.inl (Or.inr ⟨k, ⟨hm, hk1⟩, hkg⟩)
  · intro g hg
    simp only [renC, EqPred.supRF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Option.mem_toFinset, Option.mem_def, Finset.mem_erase, Finset.mem_image] at hg ⊢
    obtain ⟨k, ⟨hk, hk1⟩, hkg⟩ := hg
    rcases hheadE k hk with ⟨k', hk', rfl⟩ | ⟨hm, hne⟩
    · obtain ⟨g', hg', hgr⟩ := hfull k' hk'
      rw [hgr, Option.some.injEq] at hkg
      exact Or.inr ⟨g', ⟨k', ⟨hk', hk1⟩, hg'⟩, hkg⟩
    · refine Or.inl ⟨fun hge => hne ?_, k, ⟨hm, hk1⟩, hkg⟩
      have h2 : k.2 = .e l r := ren_injective hkg (by rw [hge]; rfl)
      rcases k with ⟨b, k⟩
      simp only at hk1 h2
      rw [hk1, h2]

/-- The positive part of a renamed clause comes from head literals. -/
theorem mem_renC_pos {c : KC F Con Rol} {g : EqGlobal.GA F (Con ⊕ Rol) Rol} (h : g ∈ (renC c).pos) :
    ∃ k ∈ c.head, k.1 = true ∧ ren k.2 = some g := by
  simp only [renC, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset, Option.mem_def] at h
  obtain ⟨k, ⟨hk, hk1⟩, hg⟩ := h
  exact ⟨k, hk, hk1, hg⟩

/-- **The renamed state of a KM state closed under its one-position Eq
satisfies the predicate part of `EqPred.Closed`** (the field `supR`, through
its full-rewrite disjunct), for any rank whose maximal equations are KM's
maximal equations (`hcomp`) and under which a maximal predicate atom over
`s` bounds the clause's terms by `s` (`hbnd`, the term-major condition
`EqPred.OrdOK.pp`, `pe`), when no equation mentions `x` (`heqx`, the
loop-role fragment). -/
theorem km_closed_supR {fr : F → ℕ} {rr : Rol → ℕ} (hfr : Function.Injective fr)
    (hrr : Function.Injective rr) {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hEq : EqClosed (EqGlobal.trk fr) rr S)
    (hcomp : ∀ c ∈ S, AllRen c → ∀ s t, EqPred.IsMax lr (renC c) (true, .e s t) →
      KMax (EqGlobal.trk fr) rr c.head (true, .e s t))
    (hbnd : ∀ c ∈ S, AllRen c → ∀ q s, EqPred.IsMax lr (renC c) (true, .p q s) →
      ∀ k ∈ c.head, Bnd (EqGlobal.trk fr) s k) :
    ∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t q, EqPred.IsMax lr c₀ (true, .e s t) →
      EqPred.IsMax lr c (true, .p q s) →
      EqPred.Subsumed (EqPred.supR c₀ c s t q) (renS S) ∨
        EqPred.Subsumed (EqPred.supRF c₀ c s t) (renS S) := by
  classical
  intro c₀' hc₀' c' hc' s t q hM₀ hM
  obtain ⟨c₀, hc₀f, rfl⟩ := Finset.mem_image.1 hc₀'
  obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.1 hc'
  obtain ⟨hc₀, hR₀⟩ := Finset.mem_filter.1 hc₀f
  obtain ⟨hc, hR⟩ := Finset.mem_filter.1 hcf
  have hK₀ := hcomp c₀ hc₀ hR₀ s t hM₀
  have hst := hor c₀ hc₀ _ hK₀.1 s t rfl
  have hx := heqx c₀ hc₀ _ hK₀.1 s t rfl
  obtain ⟨i, rfl⟩ : ∃ i, s = some (.f i) := by
    rcases s with _ | _ | i
    · exact absurd rfl hx.1
    · simp [EqGlobal.trk] at hst
    · exact ⟨i, rfl⟩
  exact Or.inr (km_supRF (EqGlobal.trk_inj hfr) hrr hw hor hEq rfl hx.2 hc₀ hc hK₀
    (hbnd c hc hR q _ hM) hR₀ hR)

/-- **`hbnd` from the rank conditions.** Under the term-major conditions of
`EqPred.OrdOK` (`pp`, `pe`), a maximal predicate atom over a Skolem term `s`
in a renamed clause bounds every term of the KM clause by `s` (a role atom
`R(x, t)` renamed `(.o R)(t)` loses its `x`, whose rank `1` is below every
Skolem term). -/
theorem bnd_of_isMax {fr : F → ℕ} {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) {c : KC F Con Rol} (hR : AllRen c)
    (hor : ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    {q : EqGlobal.PS (Con ⊕ Rol) Rol} {i : F}
    (hM : EqPred.IsMax lr (renC c) (true, .p q (some (.f i)))) :
    ∀ k ∈ c.head, Bnd (EqGlobal.trk fr) (some (.f i)) k := by
  classical
  intro k hk
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hR.2 k hk)
  have hmem : (k.1, g) ∈ EqPred.mlits (renC c) := by
    rcases k with ⟨b, a⟩
    cases b
    · refine EqPred.mem_mlits.2 (Or.inr ⟨rfl, ?_⟩)
      simp only [renC, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Option.mem_toFinset, Option.mem_def]
      exact Or.inr ⟨(false, a), ⟨hk, rfl⟩, hg⟩
    · refine EqPred.mem_mlits.2 (Or.inl ⟨rfl, ?_⟩)
      simp only [renC, Finset.mem_biUnion, Finset.mem_filter, Option.mem_toFinset, Option.mem_def]
      exact ⟨(true, a), ⟨hk, rfl⟩, hg⟩
  have hle := hM.2 _ hmem
  have hs2 : 2 ≤ EqGlobal.trk fr (some (.f i)) := by simp [EqGlobal.trk]
  -- the rank bound on the renamed atom
  have hp : ∀ q' u, g = .p q' u → EqGlobal.trk fr u ≤ EqGlobal.trk fr (some (.f i)) := by
    intro q' u hgu
    by_contra h
    have := hord.pp true k.1 q q' (some (.f i)) u (not_le.1 h)
    rw [hgu] at hle; omega
  have he : ∀ a b, g = .e a b → EqGlobal.trk fr a ≤ EqGlobal.trk fr (some (.f i)) := by
    intro a b hgab
    by_contra h
    have := hord.pe k.1 true a b q (some (.f i)) (not_le.1 h)
    rw [hgab] at hle; omega
  intro u hu
  rcases k with ⟨b, ⟨B, t⟩ | ⟨R, s, t⟩ | ⟨s, t⟩⟩
  · simp only [ren, Option.some.injEq] at hg
    simp only [tms, List.mem_singleton] at hu; subst hu
    exact hp _ _ hg.symm
  · simp only [ren] at hg
    simp only [tms, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    have hx : EqGlobal.trk fr (none : EqGlobal.LT F) ≤ EqGlobal.trk fr (some (.f i)) := by
      simp [EqGlobal.trk]
    split_ifs at hg with h1 h2 h3 <;> simp only [Option.some.injEq, reduceCtorEq] at hg
    · subst h1; rcases hu with rfl | rfl <;> exact hp _ _ hg.symm
    · subst h2; rcases hu with rfl | rfl
      · exact hx
      · exact hp _ _ hg.symm
    · subst h3; rcases hu with rfl | rfl
      · exact hp _ _ hg.symm
      · exact hx
  · simp only [ren, Option.some.injEq] at hg
    have h1 := he s t hg.symm
    have h2 := hor _ hk s t rfl
    simp only [tms, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega

/-- **`km_closed_supR` with the bound from the rank**: only KM's maximal
equations (`hcomp`) remain a hypothesis on the rank. -/
theorem km_closed_supR_ord {fr : F → ℕ} {rr : Rol → ℕ} (hfr : Function.Injective fr)
    (hrr : Function.Injective rr) {lr : Bool × EqGlobal.GA F (Con ⊕ Rol) Rol → ℕ}
    (hord : EqPred.OrdOK (EqGlobal.trk fr) lr) {S : Finset (KC F Con Rol)}
    (hw : ∀ c ∈ S, ∀ k ∈ c.head, isP k.2 = true → k.1 = true)
    (hor : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → EqGlobal.trk fr t < EqGlobal.trk fr s)
    (heqx : ∀ c ∈ S, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → s ≠ none ∧ t ≠ none)
    (hEq : EqClosed (EqGlobal.trk fr) rr S)
    (hcomp : ∀ c ∈ S, AllRen c → ∀ s t, EqPred.IsMax lr (renC c) (true, .e s t) →
      KMax (EqGlobal.trk fr) rr c.head (true, .e s t)) :
    ∀ c₀ ∈ renS S, ∀ c ∈ renS S, ∀ s t q, EqPred.IsMax lr c₀ (true, .e s t) →
      EqPred.IsMax lr c (true, .p q s) →
      EqPred.Subsumed (EqPred.supR c₀ c s t q) (renS S) ∨
        EqPred.Subsumed (EqPred.supRF c₀ c s t) (renS S) := by
  classical
  intro c₀' hc₀' c' hc' s t q hM₀ hM
  obtain ⟨c₀, hc₀f, rfl⟩ := Finset.mem_image.1 hc₀'
  obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.1 hc'
  obtain ⟨hc₀, hR₀⟩ := Finset.mem_filter.1 hc₀f
  obtain ⟨hc, hR⟩ := Finset.mem_filter.1 hcf
  have hK₀ := hcomp c₀ hc₀ hR₀ s t hM₀
  have hst := hor c₀ hc₀ _ hK₀.1 s t rfl
  have hx := heqx c₀ hc₀ _ hK₀.1 s t rfl
  obtain ⟨i, rfl⟩ : ∃ i, s = some (.f i) := by
    rcases s with _ | _ | i
    · exact absurd rfl hx.1
    · simp [EqGlobal.trk] at hst
    · exact ⟨i, rfl⟩
  exact Or.inr (km_supRF (EqGlobal.trk_inj hfr) hrr hw hor hEq rfl hx.2 hc₀ hc hK₀
    (bnd_of_isMax hord hR (hor c hc) hM) hR₀ hR)

end ContextCalculus.CBAlg.LoopRw
