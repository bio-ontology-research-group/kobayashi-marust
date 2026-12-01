import ContextCalculus.CBAlg.EqFlat
import ContextCalculus.CompletenessExchange

/-!
# The per-context model with equality and predicate atoms

Step 1 of the equality completeness (docs/CB-ALGORITHM-PROOF.md section
4.10).  A context clause is ground over the context's terms: `y`, `x` and the
Skolem terms `f_i(x)`.  Every predicate atom of the engine has one term that
can be rewritten (`B(t)`, `R(x,t)`, `R(t,x)` for a neighbour term `t`; `B(x)`
has the term `x`), so a predicate atom is modelled as `p q t`: a predicate
symbol `q` (concept, outgoing or incoming role) and its term `t`.  Equality
atoms `e s t` relate two terms, oriented with the larger first.

The literal order is the engine's (calc.rs `lteq` since the change of
2026-11-28): term-major on the larger term; for one larger term `s` every
equation lies below every inequation, and every (in)equation with larger
side `s` lies below every predicate atom over `s`, which lies below every
(in)equation with a larger larger side.

`pred_model`: let `S` be closed under the engine's Eq (into equations,
inequations and predicate atoms; `build_eq`) and Factor, modulo subsumption,
with negative predicate atoms only over terms of the interface (rank below
`k₀`, the atoms over `x` and `y` that the parent fixes), and let the
interface values `J₀` satisfy every clause over the interface.  Then a
normal-form map `nf` (idempotent, rank-decreasing, the identity on the
interface) and a predicate valuation `J` over normal forms (equal to `J₀` on
the interface) satisfy every clause of `S`; every true predicate atom over
an irreducible non-interface term has a productive clause (`Supp`), which is
what Hyper needs.

The proof goes up the term order.  At a term `s` the equational layer is
`EqFlat.step` applied to the clauses whose predicate atoms lie below `s` and
are false (`flatSet`); the predicate atoms over `s` are then produced as in
the propositional candidate model if `s` is irreducible (`ItrueOver`), and
copied from the normal form of `s` otherwise, where Eq into predicate atoms
with the productive clause of `s` removes a false clause (induction on the
number of atoms over `s`).
-/

namespace ContextCalculus.CBAlg.EqPred

open ContextCalculus.PropRes ContextCalculus.Exchange

/-- Atoms of a ground context clause: equalities between terms and predicate
atoms over one term. -/
inductive MA (Tm P : Type) where
  | e : Tm → Tm → MA Tm P
  | p : P → Tm → MA Tm P
deriving DecidableEq

variable {Tm P : Type} [DecidableEq Tm] [DecidableEq P]

abbrev MC (Tm P : Type) := PClause (MA Tm P)

/-- Value of an atom: equality of normal forms; a predicate atom is read at
the normal form of its term. -/
def val (nf : Tm → Tm) (J : P → Tm → Prop) : MA Tm P → Prop
  | .e a b => nf a = nf b
  | .p q u => J q (nf u)

/-- The (larger) term of an atom. -/
def lev (tr : Tm → ℕ) : MA Tm P → ℕ
  | .e a _ => tr a
  | .p _ u => tr u

/-- The equational atoms of a set of atoms. -/
def eqs (X : Finset (MA Tm P)) : Finset (EqFlat.At Tm) :=
  X.biUnion (fun a => match a with
    | .e s t => {(s, t)}
    | .p _ _ => ∅)

theorem mem_eqs {X : Finset (MA Tm P)} {a : EqFlat.At Tm} : a ∈ eqs X ↔ MA.e a.1 a.2 ∈ X := by
  constructor
  · intro h
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 h
    cases b with
    | e s t =>
      simp only [Finset.mem_singleton] at hab
      subst hab; exact hb
    | p _ _ => simp at hab
  · intro h
    exact Finset.mem_biUnion.2 ⟨.e a.1 a.2, h, by simp⟩

theorem eqs_mono {X Y : Finset (MA Tm P)} (h : X ⊆ Y) : eqs X ⊆ eqs Y := fun a ha =>
  mem_eqs.2 (h (mem_eqs.1 ha))

theorem eqs_union (X Y : Finset (MA Tm P)) : eqs (X ∪ Y) = eqs X ∪ eqs Y := by
  ext a; simp [mem_eqs]

theorem eqs_erase_e (X : Finset (MA Tm P)) (s t : Tm) :
    eqs (X.erase (.e s t)) = (eqs X).erase (s, t) := by
  ext a
  simp only [mem_eqs, Finset.mem_erase, ne_eq, MA.e.injEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h]; simp), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Prod.ext h.1 h.2), h2⟩

theorem eqs_insert_e (X : Finset (MA Tm P)) (a : EqFlat.At Tm) :
    eqs (insert (.e a.1 a.2) X) = insert a (eqs X) := by
  ext b
  simp only [mem_eqs, Finset.mem_insert, MA.e.injEq]
  constructor
  · rintro (h | h)
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr h

/-- The equational part of a clause. -/
def flat (c : MC Tm P) : EqFlat.Cl Tm := ⟨eqs c.neg, eqs c.pos⟩

/-- The literals of a clause (`true`: in the head). -/
def mlits (c : MC Tm P) : Finset (Bool × MA Tm P) :=
  c.pos.image (fun a => (true, a)) ∪ c.neg.image (fun a => (false, a))

theorem mem_mlits {c : MC Tm P} {l : Bool × MA Tm P} :
    l ∈ mlits c ↔ (l.1 = true ∧ l.2 ∈ c.pos) ∨ (l.1 = false ∧ l.2 ∈ c.neg) := by
  rcases l with ⟨b, a⟩
  cases b <;> simp [mlits]

variable (tr : Tm → ℕ) (lr : Bool × MA Tm P → ℕ)

/-- `l` is a maximal literal of `c`. -/
def IsMax (c : MC Tm P) (l : Bool × MA Tm P) : Prop := l ∈ mlits c ∧ ∀ l' ∈ mlits c, lr l' ≤ lr l

def Subsumed (c : MC Tm P) (S : Finset (MC Tm P)) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- The literal rank on equational literals. -/
def flr : EqFlat.Lit Tm → ℕ := fun l => lr (l.1, .e l.2.1 l.2.2)

/-- Eq of `s ≈ t` (maximal in `c₀`) into the equation `s ≈ u` of `c`. -/
def supP (c₀ c : MC Tm P) (s t u : Tm) : MC Tm P :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪
    insert (.e (EqFlat.ori tr t u).1 (EqFlat.ori tr t u).2) (c.pos.erase (.e s u))⟩

/-- Eq of `s ≈ t` into the inequation `s ≉ u` of `c`; `t ≉ t` is dropped. -/
def supN (c₀ c : MC Tm P) (s t u : Tm) : MC Tm P :=
  ⟨c₀.neg ∪ (if u = t then c.neg.erase (.e s u) else
      insert (.e (EqFlat.ori tr t u).1 (EqFlat.ori tr t u).2) (c.neg.erase (.e s u))),
    c₀.pos.erase (.e s t) ∪ c.pos⟩

/-- Factor: `s ≈ t ∨ s ≈ t'` gives `t ≉ t' ∨ s ≈ t'`. -/
def fact (c : MC Tm P) (s t t' : Tm) : MC Tm P :=
  ⟨insert (.e (EqFlat.ori tr t t').1 (EqFlat.ori tr t t').2) c.neg, c.pos.erase (.e s t)⟩

/-- Eq of `s ≈ t` into the predicate atom `q(s)` of `c` (engine.rs
`eq_from_equation` with a predicate target). -/
def supR (c₀ c : MC Tm P) (s t : Tm) (q : P) : MC Tm P :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪ insert (.p q t) (c.pos.erase (.p q s))⟩

/-- Rewrite every predicate atom over `s` into `t` (KM's Eq applied until no
predicate atom over `s` is left; on a loop `R(s, s)` KM rewrites one position
at a time, `HyperSelfRun.ren_rw_loop`, `LoopRw`). -/
def rwP (s t : Tm) : MA Tm P → MA Tm P
  | .p q u => .p q (if u = s then t else u)
  | a => a

/-- Eq of `s ≈ t` into every predicate atom over `s` of `c`. -/
def supRF (c₀ c : MC Tm P) (s t : Tm) : MC Tm P :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪ c.pos.image (rwP s t)⟩

/-- Closure under the equality rules modulo subsumption. Into a predicate
atom, either the one-atom rewrite (`supR`) or the rewrite of every predicate
atom over the term (`supRF`) is subsumed. -/
structure Closed (S : Finset (MC Tm P)) : Prop where
  supP : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, .e s t) → IsMax lr c (true, .e s u) →
    u ≠ t → Subsumed (supP tr c₀ c s t u) S
  supN : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, .e s t) → IsMax lr c (false, .e s u) →
    Subsumed (supN tr c₀ c s t u) S
  fact : ∀ c ∈ S, ∀ s t t', IsMax lr c (true, .e s t) → MA.e s t' ∈ c.pos → t' ≠ t →
    Subsumed (fact tr c s t t') S
  supR : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t q, IsMax lr c₀ (true, .e s t) → IsMax lr c (true, .p q s) →
    Subsumed (supR c₀ c s t q) S ∨ Subsumed (supRF c₀ c s t) S

/-- The literal order (calc.rs `lteq`). -/
structure OrdOK : Prop where
  flat : EqFlat.OrdOK tr (flr lr)
  pinj : ∀ b b' q q' u u', lr (b, .p q u) = lr (b', .p q' u') → q = q' ∧ u = u'
  ep : ∀ b b' a c q u, tr a ≤ tr u → lr (b, .e a c) < lr (b', .p q u)
  pe : ∀ b b' a c q u, tr u < tr a → lr (b', .p q u) < lr (b, .e a c)
  pp : ∀ b b' q q' u u', tr u < tr u' → lr (b, .p q u) < lr (b', .p q' u')

/-- The atom rank used by the candidate model. -/
def rk (a : MA Tm P) : ℕ := lr (true, a)

/-- A productive clause for the predicate atom `q(u)`. -/
def Supp (S : Finset (MC Tm P)) (nf : Tm → Tm) (J : P → Tm → Prop) (q : P) (u : Tm) : Prop :=
  ∃ c ∈ S, StrictMaxR (rk lr) c (.p q u) ∧ (∀ b ∈ c.neg, val nf J b) ∧
    ∀ b ∈ c.pos, b ≠ .p q u → ¬ val nf J b

variable {tr lr}

theorem rk_inj (hord : OrdOK tr lr) : Function.Injective (rk (P := P) lr) := by
  intro a b h
  simp only [rk] at h
  cases a with
  | e a c =>
    cases b with
    | e a' c' =>
      have := hord.flat.linj (a₁ := (true, (a, c))) (a₂ := (true, (a', c'))) h
      simp only [Prod.mk.injEq, true_and] at this
      rw [this.1, this.2]
    | p q u =>
      rcases le_or_gt (tr a) (tr u) with h1 | h1
      · exact absurd h (ne_of_lt (hord.ep _ _ _ _ _ _ h1))
      · exact absurd h (ne_of_gt (hord.pe _ _ _ _ _ _ h1))
  | p q u =>
    cases b with
    | e a c =>
      rcases le_or_gt (tr a) (tr u) with h1 | h1
      · exact absurd h (ne_of_gt (hord.ep _ _ _ _ _ _ h1))
      · exact absurd h (ne_of_lt (hord.pe _ _ _ _ _ _ h1))
    | p q' u' =>
      obtain ⟨h1, h2⟩ := hord.pinj _ _ _ _ _ _ h
      rw [h1, h2]

/-- The atoms of a productive clause of `q(u)` lie at or below `u`. -/
theorem lev_le_of_smax (hord : OrdOK tr lr) {c : MC Tm P} {q : P} {u : Tm}
    (h : StrictMaxR (rk lr) c (.p q u)) : ∀ b ∈ c.neg ∪ c.pos, lev tr b ≤ tr u := by
  intro b hb
  by_cases hbe : b = .p q u
  · subst hbe; exact le_rfl
  have hlt := h.2.2 b (mem_lits.2 (Finset.mem_union.1 hb)) hbe
  simp only [rk] at hlt
  by_contra hgt
  push Not at hgt
  cases b with
  | e a c' => exact absurd hlt (not_lt.2 (le_of_lt (hord.pe true true a c' q u hgt)))
  | p q' u' => exact absurd hlt (not_lt.2 (le_of_lt (hord.pp true true q q' u u' hgt)))

/-- An atom whose terms lie below `k`. -/
def Low (k : ℕ) : MA Tm P → Prop
  | .e a c => tr a < k ∧ tr c < k
  | .p _ u => tr u < k

/-- Values below `k` depend only on `nf` and `J` below `k`. -/
theorem val_agree {k : ℕ} {nf nf' : Tm → Tm} {J J' : P → Tm → Prop}
    (hdec : ∀ u, tr (nf u) ≤ tr u) (hn : ∀ u, tr u < k → nf' u = nf u)
    (hj : ∀ q u, tr u < k → (J' q u ↔ J q u)) {b : MA Tm P} (hb : Low (tr := tr) k b) :
    val nf' J' b ↔ val nf J b := by
  cases b with
  | e a c => simp only [val]; rw [hn a hb.1, hn c hb.2]
  | p q u =>
    simp only [val]; rw [hn u hb]
    exact hj q (nf u) (lt_of_le_of_lt (hdec u) hb)

/-- A productive clause stays productive when nothing at or below its atom
changes. -/
theorem supp_transport (hord : OrdOK tr lr) {S : Finset (MC Tm P)} {nf nf' : Tm → Tm}
    {J J' : P → Tm → Prop} {q : P} {u : Tm} (hs : Supp lr S nf J q u)
    (h : ∀ c ∈ S, ∀ b ∈ c.neg ∪ c.pos, lev tr b ≤ tr u → (val nf' J' b ↔ val nf J b)) :
    Supp lr S nf' J' q u := by
  obtain ⟨c, hc, hsm, hneg, hpos⟩ := hs
  have hle := lev_le_of_smax hord hsm
  refine ⟨c, hc, hsm, fun b hb => ?_, fun b hb hne => ?_⟩
  · exact (h c hc b (Finset.mem_union_left _ hb) (hle b (Finset.mem_union_left _ hb))).2
      (hneg b hb)
  · rw [h c hc b (Finset.mem_union_right _ hb) (hle b (Finset.mem_union_right _ hb))]
    exact hpos b hb hne

/-! ## The invariant and the reduction to flat clauses -/

variable (tr lr) in
/-- The invariant after the terms of rank below `k`. -/
structure Inv (S : Finset (MC Tm P)) (k₀ : ℕ) (J₀ : P → Tm → Prop) (k : ℕ) (nf : Tm → Tm)
    (J : P → Tm → Prop) : Prop where
  kge : k₀ ≤ k
  above : ∀ u, k ≤ tr u → nf u = u
  idem : ∀ u, nf (nf u) = nf u
  dec : ∀ u, tr (nf u) ≤ tr u
  low0 : ∀ u, tr u < k₀ → nf u = u
  jint : ∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)
  sat : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k) → c.sat (val nf J)
  supp : ∀ q u, k₀ ≤ tr u → tr u < k → nf u = u → J q u → Supp lr S nf J q u
  side : ∀ u, nf u = u ∨ ∃ c ∈ S, ∃ a, MA.e a (nf u) ∈ c.neg ∪ c.pos
  red : ∀ u, nf u ≠ u → ∃ c ∈ S, ∃ t, MA.e u t ∈ c.pos

variable (tr) in
/-- Every predicate atom of `c` lies below `k` and is false. -/
def PredLow (k : ℕ) (nf : Tm → Tm) (J : P → Tm → Prop) (c : MC Tm P) : Prop :=
  ∀ q u, (MA.p q u ∈ c.pos → tr u < k ∧ ¬ J q (nf u)) ∧ (MA.p q u ∈ c.neg → tr u < k ∧ J q (nf u))

open Classical in
variable (tr) in
/-- The flat clauses at stage `k`. -/
noncomputable def flatSet (S : Finset (MC Tm P)) (k : ℕ) (nf : Tm → Tm) (J : P → Tm → Prop) :
    Finset (EqFlat.Cl Tm) :=
  (S.filter (PredLow tr k nf J)).image flat

theorem mem_flatSet {S : Finset (MC Tm P)} {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop}
    {c' : EqFlat.Cl Tm} : c' ∈ flatSet tr S k nf J ↔ ∃ c ∈ S, PredLow tr k nf J c ∧ flat c = c' := by
  classical
  simp only [flatSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

/-- Pred atoms of a subsumer come from the premises. -/
theorem predLow_of {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop} {c₀ c d : MC Tm P}
    (h₀ : PredLow tr k nf J c₀) (h : PredLow tr k nf J c)
    (hp : ∀ q u, MA.p q u ∈ d.pos → MA.p q u ∈ c₀.pos ∨ MA.p q u ∈ c.pos)
    (hn : ∀ q u, MA.p q u ∈ d.neg → MA.p q u ∈ c₀.neg ∨ MA.p q u ∈ c.neg) :
    PredLow tr k nf J d := by
  intro q u
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rcases hp q u hq with h' | h'
    · exact (h₀ q u).1 h'
    · exact (h q u).1 h'
  · rcases hn q u hq with h' | h'
    · exact (h₀ q u).2 h'
    · exact (h q u).2 h'

theorem isMax_flat (hord : OrdOK tr lr) {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop}
    {c : MC Tm P} (hc : PredLow tr k nf J c) {s : Tm} (hs : tr s = k) {b : Bool} {t : Tm}
    (h : EqFlat.IsMax (flr lr) (flat c) (b, (s, t))) : IsMax lr c (b, .e s t) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rcases EqFlat.mem_lits.1 h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 <;> subst h1 <;>
      rw [mem_mlits]
    · exact Or.inl ⟨rfl, mem_eqs.1 h2⟩
    · exact Or.inr ⟨rfl, mem_eqs.1 h2⟩
  · rcases l with ⟨b', a⟩
    cases a with
    | e x y =>
      have : (b', (x, y)) ∈ EqFlat.lits (flat c) := by
        rw [EqFlat.mem_lits]
        rcases mem_mlits.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 <;> subst h1
        · exact Or.inl ⟨rfl, mem_eqs.2 h2⟩
        · exact Or.inr ⟨rfl, mem_eqs.2 h2⟩
      exact h.2 _ this
    | p q u =>
      have hu : tr u < k := by
        rcases mem_mlits.1 hl with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ((hc q u).1 h2).1
        · exact ((hc q u).2 h2).1
      exact le_of_lt (hord.pe b b' s t q u (by omega))

/-! ## The step -/

section Step

variable {S : Finset (MC Tm P)} (hord : OrdOK tr lr)
  (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
  {k₀ : ℕ} (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : Closed tr lr S)
  {J₀ : P → Tm → Prop}

include hord hor hnegp hcl in
theorem step {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop} (hinv : Inv tr lr S k₀ J₀ k nf J) :
    ∃ nf' J', Inv tr lr S k₀ J₀ (k + 1) nf' J' := by
  classical
  by_cases hex : ∃ s, tr s = k
  swap
  · refine ⟨nf, J, ⟨by have := hinv.kge; omega, fun u hu => hinv.above u (by omega), hinv.idem,
      hinv.dec, hinv.low0, hinv.jint, fun c hc hlow => hinv.sat c hc (fun a ha => ?_),
      fun q u h1 h2 h3 h4 => hinv.supp q u h1 ?_ h3 h4, hinv.side, hinv.red⟩⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlow a ha)) with h | h
      · exact h
      · cases a with
        | e x _ => exact absurd ⟨x, h⟩ hex
        | p _ u => exact absurd ⟨u, h⟩ hex
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with h | h
      · exact h
      · exact absurd ⟨u, h⟩ hex
  obtain ⟨s, hs⟩ := hex
  have hk₀ := hinv.kge
  -- the flat clauses
  have hfor : EqFlat.Oriented tr (flatSet tr S k nf J) := by
    intro c' hc' a ha
    obtain ⟨c, hc, -, rfl⟩ := mem_flatSet.1 hc'
    rcases Finset.mem_union.1 ha with h | h
    · exact hor c hc a.1 a.2 (Finset.mem_union_left _ (mem_eqs.1 h))
    · exact hor c hc a.1 a.2 (Finset.mem_union_right _ (mem_eqs.1 h))
  have hIf : EqFlat.Inv (tr := tr) (flatSet tr S k nf J) k nf := by
    refine ⟨hinv.above, hinv.idem, hinv.dec, fun c' hc' hlow => ?_⟩
    obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSet.1 hc'
    have hsat := hinv.sat c hc (fun a ha => by
      cases a with
      | e x y =>
        rcases Finset.mem_union.1 ha with h | h
        · exact hlow (x, y) (Finset.mem_union_left _ (mem_eqs.2 h))
        · exact hlow (x, y) (Finset.mem_union_right _ (mem_eqs.2 h))
      | p q u =>
        rcases Finset.mem_union.1 ha with h | h
        · exact ((hpl q u).2 h).1
        · exact ((hpl q u).1 h).1)
    intro hneg
    obtain ⟨b, hb, hbt⟩ := hsat (fun b hb => by
      cases b with
      | e x y => exact hneg (x, y) (mem_eqs.2 hb)
      | p q u => exact ((hpl q u).2 hb).2)
    cases b with
    | e x y => exact ⟨(x, y), mem_eqs.2 hb, hbt⟩
    | p q u => exact absurd hbt ((hpl q u).1 hb).2
  have hclk : ∀ s', tr s' = k → EqFlat.ClosedAt tr (flr lr) (flatSet tr S k nf J) s' := by
    intro s' hs'
    refine ⟨fun c₀' hc₀' c' hc' t u hM₀ hM hne => ?_, fun c₀' hc₀' c' hc' t u hM₀ hM => ?_,
      fun c' hc' t t' hM ht' hne => ?_⟩
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSet.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSet.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supP c₀ hc₀ c hc s' t u (isMax_flat hord hpl₀ hs' hM₀)
        (isMax_flat hord hpl hs' hM) hne
      refine ⟨flat d, mem_flatSet.2 ⟨d, hd, predLow_of hpl₀ hpl (fun q v hq => ?_)
        (fun q v hq => Finset.mem_union.1 (hdn hq)), rfl⟩, ?_, ?_⟩
      · have := hdp hq
        simp only [supP, Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at this
        rcases this with h | h | h
        · exact Or.inl h.2
        · exact absurd h (by simp)
        · exact Or.inr h.2
      · intro a ha
        have h := mem_eqs.2 (hdn (mem_eqs.1 ha))
        simp only [supP, eqs_union] at h
        simpa [flat, EqFlat.supP] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [supP, eqs_union, eqs_erase_e, eqs_insert_e] at h
        simpa [flat, EqFlat.supP] using h
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSet.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSet.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supN c₀ hc₀ c hc s' t u (isMax_flat hord hpl₀ hs' hM₀)
        (isMax_flat hord hpl hs' hM)
      refine ⟨flat d, mem_flatSet.2 ⟨d, hd, predLow_of hpl₀ hpl (fun q v hq => ?_)
        (fun q v hq => ?_), rfl⟩, ?_, ?_⟩
      · have := hdp hq
        simp only [supN, Finset.mem_union, Finset.mem_erase] at this
        rcases this with h | h
        · exact Or.inl h.2
        · exact Or.inr h
      · have := hdn hq
        simp only [supN, Finset.mem_union] at this
        rcases this with h | h
        · exact Or.inl h
        · right
          split_ifs at h
          · exact (Finset.mem_erase.1 h).2
          · rcases Finset.mem_insert.1 h with h' | h'
            · exact absurd h' (by simp)
            · exact (Finset.mem_erase.1 h').2
      · intro a ha
        have h := mem_eqs.2 (hdn (mem_eqs.1 ha))
        simp only [supN, eqs_union] at h
        simp only [flat, EqFlat.supN]
        split_ifs at h ⊢
        · simpa [eqs_erase_e] using h
        · simpa [eqs_erase_e, eqs_insert_e] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [supN, eqs_union, eqs_erase_e] at h
        simpa [flat, EqFlat.supN] using h
    · obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSet.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.fact c hc s' t t' (isMax_flat hord hpl hs' hM)
        (mem_eqs.1 ht') hne
      refine ⟨flat d, mem_flatSet.2 ⟨d, hd, predLow_of hpl hpl (fun q v hq => ?_)
        (fun q v hq => ?_), rfl⟩, ?_, ?_⟩
      · exact Or.inl (Finset.mem_erase.1 (hdp hq)).2
      · have := hdn hq
        rcases Finset.mem_insert.1 this with h' | h'
        · exact absurd h' (by simp)
        · exact Or.inl h'
      · intro a ha
        have h := mem_eqs.2 (hdn (mem_eqs.1 ha))
        simp only [fact, eqs_insert_e] at h
        simpa [flat, EqFlat.fact] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [fact, eqs_erase_e] at h
        simpa [flat, EqFlat.fact] using h
  obtain ⟨nf', hI', hag, hprod⟩ := EqFlat.step hord.flat hfor hIf hclk
  have hag' : ∀ u, tr u < k → nf' u = nf u := fun u hu => hag u (by omega)
  have hnflow : ∀ u, tr u < k → tr (nf' u) < k := fun u hu =>
    lt_of_le_of_lt (hI'.dec u) hu
  have hnfne : ∀ u, tr u < k → nf' u ≠ s := fun u hu h => by
    have := hnflow u hu; rw [h, hs] at this; exact lt_irrefl _ this
  -- the predicate atoms over `s`
  let Vs : MA Tm P → Prop := fun a => ∀ q, a ≠ .p q s
  obtain ⟨It, hIt⟩ : ∃ It : MA Tm P → Prop, It = ItrueOver (rk lr) S Vs (val nf' J) := ⟨_, rfl⟩
  let J' : P → Tm → Prop := fun q u => if u = s ∧ nf' s = s then It (.p q s) else J q u
  have hJ'low : ∀ q u, tr u < k → (J' q u ↔ J q u) := by
    intro q u hu
    have : u ≠ s := by rintro rfl; omega
    simp [J', this]
  have V1 : ∀ b, Low (tr := tr) k b → (val nf' J' b ↔ val nf J b) :=
    fun b hb => val_agree hinv.dec hag' hJ'low hb
  have V2 : ∀ b, Vs b → Low (tr := tr) (k + 1) b → (val nf' J' b ↔ val nf' J b) := by
    intro b hV hb
    cases b with
    | e a c => exact Iff.rfl
    | p q u =>
      have hu : u ≠ s := fun h => hV q (by rw [h])
      have hu' : tr u < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (show tr u < k + 1 from hb)) with h | h
        · exact h
        · exact absurd (hord.flat.tinj (h.trans hs.symm)) hu
      simp only [val]
      exact hJ'low q (nf' u) (hnflow u hu')
  have V3 : nf' s = s → ∀ q, (val nf' J' (.p q s) ↔ It (.p q s)) := by
    intro h q
    simp only [val, h, J', and_self, if_true]
  have lowOf : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → ∀ b ∈ c.neg ∪ c.pos,
      Low (tr := tr) (k + 1) b := by
    intro c hc hlev b hb
    cases b with
    | e a c' =>
      have := hor c hc a c' hb
      have h2 : tr a < k + 1 := hlev _ hb
      exact ⟨h2, by omega⟩
    | p q u => exact hlev _ hb
  have itv : nf' s = s → ∀ b, Low (tr := tr) (k + 1) b → (It b ↔ val nf' J' b) := by
    intro h b hb
    by_cases hV : Vs b
    · rw [hIt, ItrueOver_of_V (rk lr) S Vs (val nf' J) hV, V2 b hV hb]
    · simp only [Vs, not_forall, not_not] at hV
      obtain ⟨q, rfl⟩ := hV
      exact (V3 h q).symm
  -- clauses without a predicate atom over `s`
  have hA : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → (∀ q, MA.p q s ∉ c.pos) →
      c.sat (val nf' J') := by
    intro c hc hlev hns hneg
    by_cases hpl : PredLow tr k nf J c
    · obtain ⟨a, ha, hat⟩ := hI'.sat (flat c) (mem_flatSet.2 ⟨c, hc, hpl, rfl⟩)
        (fun a ha => by
          rcases Finset.mem_union.1 ha with h | h
          · exact hlev _ (Finset.mem_union_left _ (mem_eqs.1 h))
          · exact hlev _ (Finset.mem_union_right _ (mem_eqs.1 h)))
        (fun a ha => hneg _ (mem_eqs.1 ha))
      exact ⟨_, mem_eqs.1 ha, hat⟩
    · simp only [PredLow, not_forall, not_and_or] at hpl
      obtain ⟨q, u, hpl⟩ := hpl
      rcases hpl with hpl | hpl
      · obtain ⟨hq, hpl⟩ := hpl
        have hu : tr u < k := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlev _ (Finset.mem_union_right _ hq))) with
            h | h
          · exact h
          · exact absurd (by rw [hord.flat.tinj (h.trans hs.symm)] at hq; exact hq) (hns q)
        have hpl' : J q (nf u) := by simpa [hu] using hpl
        exact ⟨_, hq, (V1 (.p q u) hu).2 hpl'⟩
      · obtain ⟨hq, hpl⟩ := hpl
        have hu : tr u < k := by have := hnegp c hc q u hq; omega
        have hpl' : ¬ J q (nf u) := by simpa [hu] using hpl
        exact absurd ((V1 (.p q u) hu).1 (hneg _ hq)) hpl'
  -- the maximal literal of a clause with a predicate atom over `s`
  have hmaxS : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → ∀ q₁, MA.p q₁ s ∈ c.pos →
      ∃ q, IsMax lr c (true, .p q s) ∧ ∀ b ∈ c.neg ∪ c.pos, b ≠ .p q s → rk lr b < rk lr (.p q s) := by
    intro c hc hlev q₁ hq₁
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (c.neg ∪ c.pos) (rk lr)
      ⟨_, Finset.mem_union_right _ hq₁⟩
    have hlev' : ∀ b ∈ c.neg ∪ c.pos, lev tr b ≤ k := fun b hb => Nat.lt_succ_iff.1 (hlev b hb)
    obtain ⟨q, rfl⟩ : ∃ q, m = .p q s := by
      cases m with
      | e a c' =>
        have h1 : tr a ≤ tr s := by have := hlev' _ hm; simp only [lev] at this; omega
        exact absurd (hmax _ (Finset.mem_union_right _ hq₁))
          (not_le.2 (hord.ep true true a c' q₁ s h1))
      | p q u =>
        refine ⟨q, ?_⟩
        have h1 : tr u ≤ tr s := by have := hlev' _ hm; simp only [lev] at this; omega
        rcases lt_or_eq_of_le h1 with h | h
        · exact absurd (hmax _ (Finset.mem_union_right _ hq₁))
            (not_le.2 (hord.pp true true q q₁ u s h))
        · rw [hord.flat.tinj h]
    have hmpos : MA.p q s ∈ c.pos := by
      rcases Finset.mem_union.1 hm with h | h
      · have := hnegp c hc q s h; omega
      · exact h
    have hstrict : ∀ b ∈ c.neg ∪ c.pos, b ≠ .p q s → rk lr b < rk lr (.p q s) := fun b hb hne =>
      lt_of_le_of_ne (hmax b hb) (fun h => hne (rk_inj hord h))
    refine ⟨q, ⟨mem_mlits.2 (Or.inl ⟨rfl, hmpos⟩), fun l hl => ?_⟩, hstrict⟩
    rcases l with ⟨b, a⟩
    have ha : a ∈ c.neg ∪ c.pos := by
      rcases mem_mlits.1 hl with ⟨_, h⟩ | ⟨_, h⟩
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    by_cases hae : a = .p q s
    · subst hae
      cases b with
      | true => exact le_rfl
      | false =>
        rcases mem_mlits.1 hl with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by simp)
        · have := hnegp c hc q s h; omega
    · have := hstrict a ha hae
      simp only [rk] at this
      cases a with
      | e x y =>
        have h1 : tr x ≤ tr s := by have := hlev' _ ha; simp only [lev] at this; omega
        exact le_of_lt (hord.ep b true x y q s h1)
      | p q' u =>
        have h1 : tr u ≤ tr s := by have := hlev' _ ha; simp only [lev] at this; omega
        rcases lt_or_eq_of_le h1 with h | h
        · exact le_of_lt (hord.pp b true q' q u s h)
        · obtain rfl := hord.flat.tinj h
          cases b with
          | true => exact le_of_lt this
          | false =>
            rcases mem_mlits.1 hl with ⟨h', _⟩ | ⟨_, h'⟩
            · exact absurd h' (by simp)
            · have := hnegp c hc q' u h'; omega
  -- irreducible `s`: the candidate model
  have hB : nf' s = s → ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → ∀ q₁,
      MA.p q₁ s ∈ c.pos → c.sat (val nf' J') := by
    intro hirr c hc hlev q₁ hq₁ hneg
    by_contra hpos
    push Not at hpos
    obtain ⟨q, hM, hstrict⟩ := hmaxS c hc hlev q₁ hq₁
    have hmpos : MA.p q s ∈ c.pos := ((mem_mlits.1 hM.1).resolve_right (by simp)).2
    have hmneg : MA.p q s ∉ c.neg := fun h => by have := hnegp c hc q s h; omega
    have hsm : StrictMaxR (rk lr) c (.p q s) :=
      ⟨hmpos, hmneg, fun b hb hne => hstrict b (Finset.mem_union.2 (mem_lits.1 hb)) hne⟩
    have hlow := lowOf c hc hlev
    apply hpos _ hmpos
    rw [V3 hirr q, hIt, ItrueOver_def, ← hIt]
    refine Or.inr ⟨fun h => h q rfl, c, hc, hsm, fun b hb => ?_, fun b hb hne => ?_⟩
    · exact (itv hirr b (hlow b (Finset.mem_union_left _ hb))).2 (hneg b hb)
    · rw [itv hirr b (hlow b (Finset.mem_union_right _ hb))]
      exact hpos b hb
  -- reducible `s`: Eq into the predicate atoms over `s`
  have hC : nf' s ≠ s → ∀ n, ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) →
      (c.pos.filter (fun a => ∃ q, a = MA.p q s)).card ≤ n → c.sat (val nf' J') := by
    intro hred n
    obtain ⟨c₀', hc₀', t₀, hM₀', ht₀, hlev₀, hneg₀, hpos₀⟩ := hprod s hs hred
    obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSet.1 hc₀'
    have hM₀ := isMax_flat hord hpl₀ hs hM₀'
    have he₀ : MA.e s t₀ ∈ c₀.pos := ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have ht₀s : tr t₀ < tr s := hor c₀ hc₀ s t₀ (Finset.mem_union_right _ he₀)
    induction n with
    | zero =>
      intro c hc hlev hcard
      apply hA c hc hlev
      intro q hq
      have : (c.pos.filter (fun a => ∃ q, a = MA.p q s)).Nonempty :=
        ⟨_, Finset.mem_filter.2 ⟨hq, q, rfl⟩⟩
      have := this.card_pos
      omega
    | succ n ih =>
      intro c hc hlev hcard
      by_cases hex : ∃ q, MA.p q s ∈ c.pos
      swap
      · push Not at hex; exact hA c hc hlev hex
      obtain ⟨q₁, hq₁⟩ := hex
      obtain ⟨q, hM, -⟩ := hmaxS c hc hlev q₁ hq₁
      have hmpos : MA.p q s ∈ c.pos := ((mem_mlits.1 hM.1).resolve_right (by simp)).2
      intro hneg
      by_contra hpos
      push Not at hpos
      rcases hcl.supR c₀ hc₀ c hc s t₀ q hM₀ hM with ⟨d, hd, hdn, hdp⟩ | ⟨d, hd, hdn, hdp⟩
      · have hdl : ∀ a ∈ d.neg ∪ d.pos, lev tr a < k + 1 := by
          intro a ha
          rcases Finset.mem_union.1 ha with h | h
          · rcases Finset.mem_union.1 (hdn h) with h' | h'
            · cases a with
              | e x y =>
                have := hlev₀ (x, y) (Finset.mem_union_left _ (mem_eqs.2 h'))
                simp only at this; show tr x < k + 1; omega
              | p q' u => have := ((hpl₀ q' u).2 h').1; show tr u < k + 1; omega
            · exact hlev a (Finset.mem_union_left _ h')
          · rcases Finset.mem_union.1 (hdp h) with h' | h'
            · have h'' := (Finset.mem_erase.1 h').2
              cases a with
              | e x y =>
                have := hlev₀ (x, y) (Finset.mem_union_right _ (mem_eqs.2 h''))
                simp only at this; show tr x < k + 1; omega
              | p q' u => have := ((hpl₀ q' u).1 h'').1; show tr u < k + 1; omega
            · rcases Finset.mem_insert.1 h' with h'' | h''
              · subst h''; show tr t₀ < k + 1; omega
              · exact hlev a (Finset.mem_union_right _ (Finset.mem_erase.1 h'').2)
        have hdcard : (d.pos.filter (fun a => ∃ q, a = MA.p q s)).card ≤ n := by
          have hsub : d.pos.filter (fun a => ∃ q, a = MA.p q s) ⊆
              (c.pos.filter (fun a => ∃ q, a = MA.p q s)).erase (.p q s) := by
            intro a ha
            obtain ⟨ha, q', rfl⟩ := Finset.mem_filter.1 ha
            rcases Finset.mem_union.1 (hdp ha) with h' | h'
            · have := ((hpl₀ q' s).1 (Finset.mem_erase.1 h').2).1; omega
            · rcases Finset.mem_insert.1 h' with h'' | h''
              · simp only [MA.p.injEq] at h''; rw [h''.2] at ht₀s; exact absurd ht₀s (lt_irrefl _)
              · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h''
                exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hmem, q', rfl⟩⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hmpos, q, rfl⟩)] at this
          omega
        obtain ⟨a, ha, hat⟩ := ih d hd hdl hdcard (fun b hb => by
          rcases Finset.mem_union.1 (hdn hb) with h | h
          · cases b with
            | e x y => exact hneg₀ (x, y) (mem_eqs.2 h)
            | p q' u =>
              have := (hpl₀ q' u).2 h
              exact (V1 (.p q' u) this.1).2 this.2
          · exact hneg b h)
        rcases Finset.mem_union.1 (hdp ha) with h | h
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
          cases a with
          | e x y =>
            exact hpos₀ (x, y) (mem_eqs.2 hmem) (fun h' => hne (by rw [show x = s from
              congrArg Prod.fst h', show y = t₀ from congrArg Prod.snd h'])) hat
          | p q' u =>
            have := (hpl₀ q' u).1 hmem
            exact this.2 ((V1 (.p q' u) this.1).1 hat)
        · rcases Finset.mem_insert.1 h with h' | h'
          · subst h'
            apply hpos _ hmpos
            show J' q (nf' s)
            rw [← ht₀]; exact hat
          · exact hpos a (Finset.mem_erase.1 h').2 hat
      · -- the full rewrite of every predicate atom over `s` (KM's rewrite of a loop)
        have hdl : ∀ a ∈ d.neg ∪ d.pos, lev tr a < k + 1 := by
          intro a ha
          rcases Finset.mem_union.1 ha with h | h
          · rcases Finset.mem_union.1 (hdn h) with h' | h'
            · cases a with
              | e x y =>
                have := hlev₀ (x, y) (Finset.mem_union_left _ (mem_eqs.2 h'))
                simp only at this; show tr x < k + 1; omega
              | p q' u => have := ((hpl₀ q' u).2 h').1; show tr u < k + 1; omega
            · exact hlev a (Finset.mem_union_left _ h')
          · rcases Finset.mem_union.1 (hdp h) with h' | h'
            · have h'' := (Finset.mem_erase.1 h').2
              cases a with
              | e x y =>
                have := hlev₀ (x, y) (Finset.mem_union_right _ (mem_eqs.2 h''))
                simp only at this; show tr x < k + 1; omega
              | p q' u => have := ((hpl₀ q' u).1 h'').1; show tr u < k + 1; omega
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h'
              cases b with
              | e x y => exact hlev _ (Finset.mem_union_right _ hb)
              | p q' u =>
                by_cases hus : u = s
                · simp only [rwP, hus, if_true]; show tr t₀ < k + 1; omega
                · simp only [rwP, hus, if_false]; exact hlev _ (Finset.mem_union_right _ hb)
        have hdcard : (d.pos.filter (fun a => ∃ q, a = MA.p q s)).card ≤ n := by
          have : d.pos.filter (fun a => ∃ q, a = MA.p q s) = ∅ := by
            refine Finset.eq_empty_of_forall_notMem (fun a ha => ?_)
            obtain ⟨ha, q', rfl⟩ := Finset.mem_filter.1 ha
            rcases Finset.mem_union.1 (hdp ha) with h' | h'
            · have := ((hpl₀ q' s).1 (Finset.mem_erase.1 h').2).1; omega
            · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h'
              cases b with
              | e x y => simp [rwP] at hb
              | p q'' u =>
                simp only [rwP, MA.p.injEq] at hb
                split_ifs at hb with hus
                · rw [hb.2] at ht₀s; exact absurd ht₀s (lt_irrefl _)
                · exact hus hb.2
          rw [this]; simp
        obtain ⟨a, ha, hat⟩ := ih d hd hdl hdcard (fun b hb => by
          rcases Finset.mem_union.1 (hdn hb) with h | h
          · cases b with
            | e x y => exact hneg₀ (x, y) (mem_eqs.2 h)
            | p q' u =>
              have := (hpl₀ q' u).2 h
              exact (V1 (.p q' u) this.1).2 this.2
          · exact hneg b h)
        rcases Finset.mem_union.1 (hdp ha) with h | h
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
          cases a with
          | e x y =>
            exact hpos₀ (x, y) (mem_eqs.2 hmem) (fun h' => hne (by rw [show x = s from
              congrArg Prod.fst h', show y = t₀ from congrArg Prod.snd h'])) hat
          | p q' u =>
            have := (hpl₀ q' u).1 hmem
            exact this.2 ((V1 (.p q' u) this.1).1 hat)
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
          cases b with
          | e x y => exact hpos _ hb hat
          | p q' u =>
            by_cases hus : u = s
            · subst hus
              simp only [rwP, if_true] at hat
              apply hpos _ hb
              show J' q' (nf' u)
              rw [← ht₀]; exact hat
            · simp only [rwP, hus, if_false] at hat
              exact hpos _ hb hat
  refine ⟨nf', J', ⟨by omega, fun u hu => ?_, hI'.idem, hI'.dec, fun u hu => ?_,
    fun q u hu => ?_, fun c hc hlev => ?_, fun q u hu1 hu2 hu3 hu4 => ?_, fun u => ?_,
    fun u hu => ?_⟩⟩
  · rw [hag u (by omega)]; exact hinv.above u (by omega)
  · rw [hag' u (by omega)]; exact hinv.low0 u hu
  · rw [hJ'low q u (by omega)]; exact hinv.jint q u hu
  · by_cases hex : ∃ q, MA.p q s ∈ c.pos
    · obtain ⟨q₁, hq₁⟩ := hex
      by_cases hirr : nf' s = s
      · exact hB hirr c hc hlev q₁ hq₁
      · exact hC hirr _ c hc hlev le_rfl
    · push Not at hex; exact hA c hc hlev hex
  · by_cases hus : u = s
    · subst hus
      have h4 : It (.p q u) := by simpa [J', hu3] using hu4
      rw [hIt, ItrueOver_def, ← hIt] at h4
      rcases h4 with ⟨h, _⟩ | ⟨-, c, hc, hsm, hn, hp⟩
      · exact absurd rfl (h q)
      have hle := lev_le_of_smax hord hsm
      have hlow := lowOf c hc (fun b hb => by have := hle b hb; omega)
      refine ⟨c, hc, hsm, fun b hb => ?_, fun b hb hne => ?_⟩
      · exact (itv hu3 b (hlow b (Finset.mem_union_left _ hb))).1 (hn b hb)
      · rw [← itv hu3 b (hlow b (Finset.mem_union_right _ hb))]; exact hp b hb hne
    · have hu : tr u < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hu2) with h | h
        · exact h
        · exact absurd (hord.flat.tinj (h.trans hs.symm)) hus
      have hnfu : nf u = u := by rw [← hag' u hu]; exact hu3
      have hJ : J q u := (hJ'low q u hu).1 hu4
      refine supp_transport hord (hinv.supp q u hu1 hu hnfu hJ) (fun c hc b hb hble => ?_)
      apply V1
      cases b with
      | e a c' =>
        have := hor c hc a c' hb
        exact ⟨lt_of_le_of_lt hble hu, by simp only [lev] at hble; omega⟩
      | p q' v => exact lt_of_le_of_lt hble hu
  · by_cases hu : tr u = k
    · obtain rfl : u = s := hord.flat.tinj (hu.trans hs.symm)
      by_cases hred : nf' u = u
      · exact Or.inl hred
      right
      obtain ⟨c₀', hc₀', t₀, hM₀', ht₀, -, -, -⟩ := hprod u hs hred
      obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSet.1 hc₀'
      have he₀ : MA.e u t₀ ∈ c₀.pos :=
        mem_eqs.1 ((EqFlat.mem_lits.1 hM₀'.1).resolve_right (by simp)).2
      have ht : tr t₀ < k := by have := hor c₀ hc₀ u t₀ (Finset.mem_union_right _ he₀); omega
      rw [← ht₀, hag' t₀ ht]
      rcases hinv.side t₀ with h | h
      · rw [h]; exact ⟨c₀, hc₀, u, Finset.mem_union_right _ he₀⟩
      · exact h
    · rw [hag u hu]; exact hinv.side u
  · by_cases hk : tr u = k
    · obtain rfl : u = s := hord.flat.tinj (hk.trans hs.symm)
      obtain ⟨c₀', hc₀', t₀, hM₀', -, -, -, -⟩ := hprod u hs hu
      obtain ⟨c₀, hc₀, -, rfl⟩ := mem_flatSet.1 hc₀'
      exact ⟨c₀, hc₀, t₀, mem_eqs.1 ((EqFlat.mem_lits.1 hM₀'.1).resolve_right (by simp)).2⟩
    · rw [hag u hk] at hu; exact hinv.red u hu

end Step

/-! ## The model -/

theorem inv_base {S : Finset (MC Tm P)} {k₀ : ℕ} {J₀ : P → Tm → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (val id J₀)) :
    Inv tr lr S k₀ J₀ k₀ id J₀ :=
  ⟨le_rfl, fun _ _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
    hint, fun _ _ h1 h2 => absurd h2 (not_lt.2 h1), fun _ => Or.inl rfl, fun _ h => absurd rfl h⟩

/-- **The per-context model with equality.** -/
theorem pred_model [Fintype Tm] {S : Finset (MC Tm P)} (hord : OrdOK tr lr)
    (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
    {k₀ : ℕ} (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : Closed tr lr S)
    {J₀ : P → Tm → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (val id J₀)) :
    ∃ (nf : Tm → Tm) (J : P → Tm → Prop), (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ u, tr u < k₀ → nf u = u) ∧ (∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)) ∧
      (∀ c ∈ S, c.sat (val nf J)) ∧
      (∀ q u, k₀ ≤ tr u → nf u = u → J q u → Supp lr S nf J q u) ∧
      ∀ u, nf u = u ∨ ∃ c ∈ S, ∃ a, MA.e a (nf u) ∈ c.neg ∪ c.pos := by
  have key : ∀ n, ∃ nf J, Inv tr lr S k₀ J₀ (k₀ + n) nf J := by
    intro n
    induction n with
    | zero => exact ⟨id, J₀, inv_base (lr := lr) hint⟩
    | succ n ih =>
      obtain ⟨nf, J, h⟩ := ih
      exact step hord hor hnegp hcl h
  obtain ⟨nf, J, h⟩ := key (Finset.univ.sup tr + 1)
  have hbig : ∀ u, tr u < k₀ + (Finset.univ.sup tr + 1) := fun u => by
    have := Finset.le_sup (f := tr) (Finset.mem_univ u); omega
  refine ⟨nf, J, h.idem, h.dec, h.low0, h.jint, fun c hc => h.sat c hc (fun a _ => ?_),
    fun q u h1 h2 h3 => h.supp q u h1 (hbig u) h2 h3, h.side⟩
  cases a with
  | e x _ => exact hbig x
  | p _ u => exact hbig u

/-- **`pred_model` with the reduced terms named**: a term that the
normal-form map moves is the larger side of an equation in a head of `S`
(so a term that is the larger side of no head equation is its own normal
form). -/
theorem pred_model_red [Fintype Tm] {S : Finset (MC Tm P)} (hord : OrdOK tr lr)
    (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
    {k₀ : ℕ} (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : Closed tr lr S)
    {J₀ : P → Tm → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (val id J₀)) :
    ∃ (nf : Tm → Tm) (J : P → Tm → Prop), (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ u, tr u < k₀ → nf u = u) ∧ (∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)) ∧
      (∀ c ∈ S, c.sat (val nf J)) ∧
      (∀ q u, k₀ ≤ tr u → nf u = u → J q u → Supp lr S nf J q u) ∧
      (∀ u, nf u ≠ u → ∃ c ∈ S, ∃ t, MA.e u t ∈ c.pos) := by
  have key : ∀ n, ∃ nf J, Inv tr lr S k₀ J₀ (k₀ + n) nf J := by
    intro n
    induction n with
    | zero => exact ⟨id, J₀, inv_base (lr := lr) hint⟩
    | succ n ih =>
      obtain ⟨nf, J, h⟩ := ih
      exact step hord hor hnegp hcl h
  obtain ⟨nf, J, h⟩ := key (Finset.univ.sup tr + 1)
  have hbig : ∀ u, tr u < k₀ + (Finset.univ.sup tr + 1) := fun u => by
    have := Finset.le_sup (f := tr) (Finset.mem_univ u); omega
  refine ⟨nf, J, h.idem, h.dec, h.low0, h.jint, fun c hc => h.sat c hc (fun a _ => ?_),
    fun q u h1 h2 h3 => h.supp q u h1 (hbig u) h2 h3, h.red⟩
  cases a with
  | e x _ => exact hbig x
  | p _ u => exact hbig u

end ContextCalculus.CBAlg.EqPred
