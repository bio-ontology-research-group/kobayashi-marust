import ContextCalculus.CBAlg.EqPred

/-!
# The per-context model with equality, read through a canonical encoding

`EqPred` models a predicate atom as `p q u` (a symbol `q` and the one term
`u` that Eq may rewrite) and reads it as `J q (nf u)`.  In KM's ground
context a role atom `R(a, o)` between two individuals has two such
encodings, `out R a (o)` and `inn R o (a)`, at two levels; KM stores one atom
and ranks it at `max(a, o)` (docs/CB-ALGORITHM-PROOF.md section 4.56).

This file generalises `EqPred.pred_model` so that every atom has one
encoding (route A of section 4.56):

* a **canonical encoding** `cn : P → Tm → P × Tm` (`cn q u` is the canonical
  pair of the atom that `p q u` stands for), idempotent and monotone
  (`CnOK`); the clauses hold canonical atoms only;
* the valuation reads an atom through `cn` after normalising its term:
  `valC (p q u) = J (cn q (nf u))`, so the two encodings of one atom share
  one truth value;
* Eq into a predicate atom produces the **canonical** encoding of the
  rewritten atom (`supRC`: `p q s` with `s ≈ t` becomes `p (cn q t)`), which
  is KM's rewrite followed by KM's ranking of the result;
* when re-encoding moves an atom to another term, both terms are
  irreducible (`NoRed`: never the larger side of a head equation): in the
  ground context they are individuals.

**`pred_modelC`**: as `EqPred.pred_model_red`, for `valC` and the
canonical-encoding closure `ClosedC`.
-/

namespace ContextCalculus.CBAlg.EqPredC

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg.EqPred

variable {Tm P : Type} [DecidableEq Tm] [DecidableEq P]

variable (cn : P → Tm → P × Tm)

/-- Value of an atom, read through the canonical encoding. -/
def valC (nf : Tm → Tm) (J : P → Tm → Prop) : MA Tm P → Prop
  | .e a b => nf a = nf b
  | .p q u => J (cn q (nf u)).1 (cn q (nf u)).2

/-- A canonical atom. -/
def Can : MA Tm P → Prop
  | .e _ _ => True
  | .p q u => cn q u = (q, u)

/-- `w` is the larger side of no head equation of `S`. -/
def NoRed (S : Finset (MC Tm P)) (w : Tm) : Prop := ∀ c ∈ S, ∀ t, MA.e w t ∉ c.pos

/-- Eq of `s ≈ t` into the predicate atom `q(s)`, producing the canonical
encoding of the rewritten atom. -/
def supRC (c₀ c : MC Tm P) (s t : Tm) (q : P) : MC Tm P :=
  ⟨c₀.neg ∪ c.neg, c₀.pos.erase (.e s t) ∪ insert (.p (cn q t).1 (cn q t).2) (c.pos.erase (.p q s))⟩

variable (tr : Tm → ℕ) (lr : Bool × MA Tm P → ℕ)

/-- Closure under the equality rules modulo subsumption, Eq into predicate
atoms with re-encoding. -/
structure ClosedC (S : Finset (MC Tm P)) : Prop where
  supP : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, .e s t) → IsMax lr c (true, .e s u) →
    u ≠ t → Subsumed (EqPred.supP tr c₀ c s t u) S
  supN : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t u, IsMax lr c₀ (true, .e s t) → IsMax lr c (false, .e s u) →
    Subsumed (EqPred.supN tr c₀ c s t u) S
  fact : ∀ c ∈ S, ∀ s t t', IsMax lr c (true, .e s t) → MA.e s t' ∈ c.pos → t' ≠ t →
    Subsumed (EqPred.fact tr c s t t') S
  supR : ∀ c₀ ∈ S, ∀ c ∈ S, ∀ s t q, IsMax lr c₀ (true, .e s t) → IsMax lr c (true, .p q s) →
    Subsumed (supRC cn c₀ c s t q) S

/-- The canonical encoding is idempotent and never lifts a canonical atom
above its own term when the term is replaced by a smaller one. -/
structure CnOK : Prop where
  idem : ∀ q u, cn (cn q u).1 (cn q u).2 = cn q u
  mono : ∀ q u v, cn q u = (q, u) → tr v ≤ tr u → tr (cn q v).2 ≤ tr u

/-- A productive clause for the predicate atom `q(u)`. -/
def SuppC (S : Finset (MC Tm P)) (nf : Tm → Tm) (J : P → Tm → Prop) (q : P) (u : Tm) : Prop :=
  ∃ c ∈ S, StrictMaxR (rk lr) c (.p q u) ∧ (∀ b ∈ c.neg, valC cn nf J b) ∧
    ∀ b ∈ c.pos, b ≠ .p q u → ¬ valC cn nf J b

/-- A canonical atom whose terms lie below `k`. -/
def LowC (k : ℕ) : MA Tm P → Prop
  | .e a c => tr a < k ∧ tr c < k
  | .p q u => tr u < k ∧ cn q u = (q, u)

variable {cn tr lr}

/-- Values below `k` depend only on `nf` and `J` below `k`. -/
theorem val_agreeC (hcn : CnOK cn tr) {k : ℕ} {nf nf' : Tm → Tm} {J J' : P → Tm → Prop}
    (hdec : ∀ u, tr (nf u) ≤ tr u) (hn : ∀ u, tr u < k → nf' u = nf u)
    (hj : ∀ q u, tr u < k → (J' q u ↔ J q u)) {b : MA Tm P} (hb : LowC cn tr k b) :
    valC cn nf' J' b ↔ valC cn nf J b := by
  cases b with
  | e a c => simp only [valC]; rw [hn a hb.1, hn c hb.2]
  | p q u =>
    simp only [valC]; rw [hn u hb.1]
    exact hj _ _ (lt_of_le_of_lt (hcn.mono q u (nf u) hb.2 (hdec u)) hb.1)

/-- A productive clause stays productive when nothing at or below its atom
changes. -/
theorem supp_transportC (hord : OrdOK tr lr) {S : Finset (MC Tm P)} {nf nf' : Tm → Tm}
    {J J' : P → Tm → Prop} {q : P} {u : Tm} (hs : SuppC cn lr S nf J q u)
    (h : ∀ c ∈ S, ∀ b ∈ c.neg ∪ c.pos, lev tr b ≤ tr u → (valC cn nf' J' b ↔ valC cn nf J b)) :
    SuppC cn lr S nf' J' q u := by
  obtain ⟨c, hc, hsm, hneg, hpos⟩ := hs
  have hle := lev_le_of_smax hord hsm
  refine ⟨c, hc, hsm, fun b hb => ?_, fun b hb hne => ?_⟩
  · exact (h c hc b (Finset.mem_union_left _ hb) (hle b (Finset.mem_union_left _ hb))).2
      (hneg b hb)
  · rw [h c hc b (Finset.mem_union_right _ hb) (hle b (Finset.mem_union_right _ hb))]
    exact hpos b hb hne

/-! ## The invariant and the reduction to flat clauses -/

variable (cn tr lr) in
/-- The invariant after the terms of rank below `k`. -/
structure InvC (S : Finset (MC Tm P)) (k₀ : ℕ) (J₀ : P → Tm → Prop) (k : ℕ) (nf : Tm → Tm)
    (J : P → Tm → Prop) : Prop where
  kge : k₀ ≤ k
  above : ∀ u, k ≤ tr u → nf u = u
  idem : ∀ u, nf (nf u) = nf u
  dec : ∀ u, tr (nf u) ≤ tr u
  low0 : ∀ u, tr u < k₀ → nf u = u
  jint : ∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)
  sat : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k) → c.sat (valC cn nf J)
  supp : ∀ q u, k₀ ≤ tr u → tr u < k → nf u = u → J q u → SuppC cn lr S nf J q u
  red : ∀ u, nf u ≠ u → ∃ c ∈ S, ∃ t, MA.e u t ∈ c.pos

variable (cn tr) in
/-- Every predicate atom of `c` lies below `k` and is false. -/
def PredLowC (k : ℕ) (nf : Tm → Tm) (J : P → Tm → Prop) (c : MC Tm P) : Prop :=
  ∀ q u, (MA.p q u ∈ c.pos → tr u < k ∧ ¬ valC cn nf J (.p q u)) ∧
    (MA.p q u ∈ c.neg → tr u < k ∧ valC cn nf J (.p q u))

open Classical in
variable (cn tr) in
/-- The flat clauses at stage `k`. -/
noncomputable def flatSetC (S : Finset (MC Tm P)) (k : ℕ) (nf : Tm → Tm) (J : P → Tm → Prop) :
    Finset (EqFlat.Cl Tm) :=
  (S.filter (PredLowC cn tr k nf J)).image flat

theorem mem_flatSetC {S : Finset (MC Tm P)} {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop}
    {c' : EqFlat.Cl Tm} :
    c' ∈ flatSetC cn tr S k nf J ↔ ∃ c ∈ S, PredLowC cn tr k nf J c ∧ flat c = c' := by
  classical
  simp only [flatSetC, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

theorem predLow_ofC {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop} {c₀ c d : MC Tm P}
    (h₀ : PredLowC cn tr k nf J c₀) (h : PredLowC cn tr k nf J c)
    (hp : ∀ q u, MA.p q u ∈ d.pos → MA.p q u ∈ c₀.pos ∨ MA.p q u ∈ c.pos)
    (hn : ∀ q u, MA.p q u ∈ d.neg → MA.p q u ∈ c₀.neg ∨ MA.p q u ∈ c.neg) :
    PredLowC cn tr k nf J d := by
  intro q u
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rcases hp q u hq with h' | h'
    · exact (h₀ q u).1 h'
    · exact (h q u).1 h'
  · rcases hn q u hq with h' | h'
    · exact (h₀ q u).2 h'
    · exact (h q u).2 h'

theorem isMax_flatC (hord : OrdOK tr lr) {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop}
    {c : MC Tm P} (hc : PredLowC cn tr k nf J c) {s : Tm} (hs : tr s = k) {b : Bool} {t : Tm}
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
  {k₀ : ℕ} (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : ClosedC cn tr lr S)
  (hcn : CnOK cn tr) (hcan : ∀ c ∈ S, ∀ a ∈ c.neg ∪ c.pos, Can cn a)
  (hnr : ∀ q v, cn q v = (q, v) ∨ (NoRed S v ∧ NoRed S (cn q v).2))
  {J₀ : P → Tm → Prop}

include hord hor hnegp hcl hcn hcan hnr in
theorem stepC {k : ℕ} {nf : Tm → Tm} {J : P → Tm → Prop} (hinv : InvC cn tr lr S k₀ J₀ k nf J) :
    ∃ nf' J', InvC cn tr lr S k₀ J₀ (k + 1) nf' J' := by
  classical
  by_cases hex : ∃ s, tr s = k
  swap
  · refine ⟨nf, J, ⟨by have := hinv.kge; omega, fun u hu => hinv.above u (by omega), hinv.idem,
      hinv.dec, hinv.low0, hinv.jint, fun c hc hlow => hinv.sat c hc (fun a ha => ?_),
      fun q u h1 h2 h3 h4 => hinv.supp q u h1 ?_ h3 h4, hinv.red⟩⟩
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
  have hfor : EqFlat.Oriented tr (flatSetC cn tr S k nf J) := by
    intro c' hc' a ha
    obtain ⟨c, hc, -, rfl⟩ := mem_flatSetC.1 hc'
    rcases Finset.mem_union.1 ha with h | h
    · exact hor c hc a.1 a.2 (Finset.mem_union_left _ (mem_eqs.1 h))
    · exact hor c hc a.1 a.2 (Finset.mem_union_right _ (mem_eqs.1 h))
  have hIf : EqFlat.Inv (tr := tr) (flatSetC cn tr S k nf J) k nf := by
    refine ⟨hinv.above, hinv.idem, hinv.dec, fun c' hc' hlow => ?_⟩
    obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetC.1 hc'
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
  have hclk : ∀ s', tr s' = k → EqFlat.ClosedAt tr (flr lr) (flatSetC cn tr S k nf J) s' := by
    intro s' hs'
    refine ⟨fun c₀' hc₀' c' hc' t u hM₀ hM hne => ?_, fun c₀' hc₀' c' hc' t u hM₀ hM => ?_,
      fun c' hc' t t' hM ht' hne => ?_⟩
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetC.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetC.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supP c₀ hc₀ c hc s' t u (isMax_flatC hord hpl₀ hs' hM₀)
        (isMax_flatC hord hpl hs' hM) hne
      refine ⟨flat d, mem_flatSetC.2 ⟨d, hd, predLow_ofC hpl₀ hpl (fun q v hq => ?_)
        (fun q v hq => Finset.mem_union.1 (hdn hq)), rfl⟩, ?_, ?_⟩
      · have := hdp hq
        simp only [EqPred.supP, Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at this
        rcases this with h | h | h
        · exact Or.inl h.2
        · exact absurd h (by simp)
        · exact Or.inr h.2
      · intro a ha
        have h := mem_eqs.2 (hdn (mem_eqs.1 ha))
        simp only [EqPred.supP, eqs_union] at h
        simpa [flat, EqFlat.supP] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [EqPred.supP, eqs_union, eqs_erase_e, eqs_insert_e] at h
        simpa [flat, EqFlat.supP] using h
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetC.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetC.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supN c₀ hc₀ c hc s' t u (isMax_flatC hord hpl₀ hs' hM₀)
        (isMax_flatC hord hpl hs' hM)
      refine ⟨flat d, mem_flatSetC.2 ⟨d, hd, predLow_ofC hpl₀ hpl (fun q v hq => ?_)
        (fun q v hq => ?_), rfl⟩, ?_, ?_⟩
      · have := hdp hq
        simp only [EqPred.supN, Finset.mem_union, Finset.mem_erase] at this
        rcases this with h | h
        · exact Or.inl h.2
        · exact Or.inr h
      · have := hdn hq
        simp only [EqPred.supN, Finset.mem_union] at this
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
        simp only [EqPred.supN, eqs_union] at h
        simp only [flat, EqFlat.supN]
        split_ifs at h ⊢
        · simpa [eqs_erase_e] using h
        · simpa [eqs_erase_e, eqs_insert_e] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [EqPred.supN, eqs_union, eqs_erase_e] at h
        simpa [flat, EqFlat.supN] using h
    · obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetC.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.fact c hc s' t t' (isMax_flatC hord hpl hs' hM)
        (mem_eqs.1 ht') hne
      refine ⟨flat d, mem_flatSetC.2 ⟨d, hd, predLow_ofC hpl hpl (fun q v hq => ?_)
        (fun q v hq => ?_), rfl⟩, ?_, ?_⟩
      · exact Or.inl (Finset.mem_erase.1 (hdp hq)).2
      · have := hdn hq
        rcases Finset.mem_insert.1 this with h' | h'
        · exact absurd h' (by simp)
        · exact Or.inl h'
      · intro a ha
        have h := mem_eqs.2 (hdn (mem_eqs.1 ha))
        simp only [EqPred.fact, eqs_insert_e] at h
        simpa [flat, EqFlat.fact] using h
      · intro a ha
        have h := mem_eqs.2 (hdp (mem_eqs.1 ha))
        simp only [EqPred.fact, eqs_erase_e] at h
        simpa [flat, EqFlat.fact] using h
  obtain ⟨nf', hI', hag, hprod⟩ := EqFlat.step hord.flat hfor hIf hclk
  have hag' : ∀ u, tr u < k → nf' u = nf u := fun u hu => hag u (by omega)
  have hnflow : ∀ u, tr u < k → tr (nf' u) < k := fun u hu =>
    lt_of_le_of_lt (hI'.dec u) hu
  -- a term below `k` that is the larger side of no head equation is fixed
  have hfixNR : ∀ w, tr w < k → NoRed S w → nf' w = w := by
    intro w hw hnrw
    rw [hag' w hw]
    by_contra hne
    obtain ⟨c, hc, t, ht⟩ := hinv.red w hne
    exact hnrw c hc t ht
  -- the predicate atoms over `s`
  let Vs : MA Tm P → Prop := fun a => ∀ q, a ≠ .p q s
  obtain ⟨It, hIt⟩ : ∃ It : MA Tm P → Prop, It = ItrueOver (rk lr) S Vs (valC cn nf' J) := ⟨_, rfl⟩
  let J' : P → Tm → Prop := fun q u => if u = s ∧ nf' s = s then It (.p q s) else J q u
  have hJ'low : ∀ q u, tr u < k → (J' q u ↔ J q u) := by
    intro q u hu
    have : u ≠ s := by rintro rfl; omega
    simp [J', this]
  have V1 : ∀ b, LowC cn tr k b → (valC cn nf' J' b ↔ valC cn nf J b) :=
    fun b hb => val_agreeC hcn hinv.dec hag' hJ'low hb
  have V2 : ∀ b, Vs b → LowC cn tr (k + 1) b → (valC cn nf' J' b ↔ valC cn nf' J b) := by
    intro b hV hb
    cases b with
    | e a c => exact Iff.rfl
    | p q u =>
      have hu : u ≠ s := fun h => hV q (by rw [h])
      have hu' : tr u < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hb.1) with h | h
        · exact h
        · exact absurd (hord.flat.tinj (h.trans hs.symm)) hu
      simp only [valC]
      exact hJ'low _ _ (lt_of_le_of_lt (hcn.mono q u (nf' u) hb.2 (hI'.dec u)) hu')
  have V3 : nf' s = s → ∀ q, cn q s = (q, s) → (valC cn nf' J' (.p q s) ↔ It (.p q s)) := by
    intro h q hq
    simp only [valC, h, hq, J', and_self, if_true]
  have lowOf : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → ∀ b ∈ c.neg ∪ c.pos,
      LowC cn tr (k + 1) b := by
    intro c hc hlev b hb
    cases b with
    | e a c' =>
      have := hor c hc a c' hb
      have h2 : tr a < k + 1 := hlev _ hb
      exact ⟨h2, by omega⟩
    | p q u => exact ⟨hlev _ hb, hcan c hc _ hb⟩
  have itv : nf' s = s → ∀ b, LowC cn tr (k + 1) b → (It b ↔ valC cn nf' J' b) := by
    intro h b hb
    by_cases hV : Vs b
    · rw [hIt, ItrueOver_of_V (rk lr) S Vs (valC cn nf' J) hV, V2 b hV hb]
    · simp only [Vs, not_forall, not_not] at hV
      obtain ⟨q, rfl⟩ := hV
      exact (V3 h q hb.2).symm
  -- clauses without a predicate atom over `s`
  have hA : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) → (∀ q, MA.p q s ∉ c.pos) →
      c.sat (valC cn nf' J') := by
    intro c hc hlev hns hneg
    by_cases hpl : PredLowC cn tr k nf J c
    · obtain ⟨a, ha, hat⟩ := hI'.sat (flat c) (mem_flatSetC.2 ⟨c, hc, hpl, rfl⟩)
        (fun a ha => by
          rcases Finset.mem_union.1 ha with h | h
          · exact hlev _ (Finset.mem_union_left _ (mem_eqs.1 h))
          · exact hlev _ (Finset.mem_union_right _ (mem_eqs.1 h)))
        (fun a ha => hneg _ (mem_eqs.1 ha))
      exact ⟨_, mem_eqs.1 ha, hat⟩
    · simp only [PredLowC, not_forall, not_and_or] at hpl
      obtain ⟨q, u, hpl⟩ := hpl
      rcases hpl with hpl | hpl
      · obtain ⟨hq, hpl⟩ := hpl
        have hu : tr u < k := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlev _ (Finset.mem_union_right _ hq))) with
            h | h
          · exact h
          · exact absurd (by rw [hord.flat.tinj (h.trans hs.symm)] at hq; exact hq) (hns q)
        have hpl' : valC cn nf J (.p q u) := by simpa [hu] using hpl
        exact ⟨_, hq, (V1 (.p q u) ⟨hu, hcan c hc _ (Finset.mem_union_right _ hq)⟩).2 hpl'⟩
      · obtain ⟨hq, hpl⟩ := hpl
        have hu : tr u < k := by have := hnegp c hc q u hq; omega
        have hpl' : ¬ valC cn nf J (.p q u) := by simpa [hu] using hpl
        exact absurd ((V1 (.p q u) ⟨hu, hcan c hc _ (Finset.mem_union_left _ hq)⟩).1
          (hneg _ hq)) hpl'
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
      MA.p q₁ s ∈ c.pos → c.sat (valC cn nf' J') := by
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
    rw [V3 hirr q (hcan c hc _ (Finset.mem_union_right _ hmpos)), hIt, ItrueOver_def, ← hIt]
    refine Or.inr ⟨fun h => h q rfl, c, hc, hsm, fun b hb => ?_, fun b hb hne => ?_⟩
    · exact (itv hirr b (hlow b (Finset.mem_union_left _ hb))).2 (hneg b hb)
    · rw [itv hirr b (hlow b (Finset.mem_union_right _ hb))]
      exact hpos b hb
  -- reducible `s`: Eq into the predicate atoms over `s`, with re-encoding
  have hC : nf' s ≠ s → ∀ n, ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k + 1) →
      (c.pos.filter (fun a => ∃ q, a = MA.p q s)).card ≤ n → c.sat (valC cn nf' J') := by
    intro hred n
    obtain ⟨c₀', hc₀', t₀, hM₀', ht₀, hlev₀, hneg₀, hpos₀⟩ := hprod s hs hred
    obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetC.1 hc₀'
    have hM₀ := isMax_flatC hord hpl₀ hs hM₀'
    have he₀ : MA.e s t₀ ∈ c₀.pos := ((mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have ht₀s : tr t₀ < tr s := hor c₀ hc₀ s t₀ (Finset.mem_union_right _ he₀)
    -- the re-encoded atom lies strictly below `s`
    have hw : ∀ q, cn q s = (q, s) → tr (cn q t₀).2 < tr s := by
      intro q hq
      rcases lt_or_eq_of_le (hcn.mono q s t₀ hq (le_of_lt ht₀s)) with h | h
      · exact h
      · exfalso
        have hws : (cn q t₀).2 = s := hord.flat.tinj h
        rcases hnr q t₀ with h' | ⟨-, h'⟩
        · rw [h'] at hws; simp only at hws; rw [hws] at ht₀s; exact lt_irrefl _ ht₀s
        · rw [hws] at h'; exact h' c₀ hc₀ t₀ he₀
    -- the re-encoded atom has the value of the rewritten one
    have hval : ∀ q, cn q s = (q, s) →
        valC cn nf' J' (.p (cn q t₀).1 (cn q t₀).2) → valC cn nf' J' (.p q s) := by
      intro q hq hat
      simp only [valC] at hat ⊢
      rw [← ht₀]
      rcases hnr q t₀ with h' | ⟨h1, h2⟩
      · rw [h'] at hat; simpa using hat
      · have ht₀k : tr t₀ < k := by omega
        have hwk : tr (cn q t₀).2 < k := by have := hw q hq; omega
        rw [hfixNR _ hwk h2, hcn.idem] at hat
        rw [hfixNR _ ht₀k h1]; exact hat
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
      have hqc : cn q s = (q, s) := hcan c hc _ (Finset.mem_union_right _ hmpos)
      have hwq := hw q hqc
      intro hneg
      by_contra hpos
      push Not at hpos
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supR c₀ hc₀ c hc s t₀ q hM₀ hM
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
          · rcases Finset.mem_insert.1 h' with h'' | h''
            · subst h''; show tr (cn q t₀).2 < k + 1; omega
            · exact hlev a (Finset.mem_union_right _ (Finset.mem_erase.1 h'').2)
      have hdcard : (d.pos.filter (fun a => ∃ q, a = MA.p q s)).card ≤ n := by
        have hsub : d.pos.filter (fun a => ∃ q, a = MA.p q s) ⊆
            (c.pos.filter (fun a => ∃ q, a = MA.p q s)).erase (.p q s) := by
          intro a ha
          obtain ⟨ha, q', rfl⟩ := Finset.mem_filter.1 ha
          rcases Finset.mem_union.1 (hdp ha) with h' | h'
          · have := ((hpl₀ q' s).1 (Finset.mem_erase.1 h').2).1; omega
          · rcases Finset.mem_insert.1 h' with h'' | h''
            · simp only [MA.p.injEq] at h''; rw [← h''.2] at hwq; exact absurd hwq (lt_irrefl _)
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
            exact (V1 (.p q' u) ⟨this.1, hcan c₀ hc₀ _ (Finset.mem_union_left _ h)⟩).2 this.2
        · exact hneg b h)
      rcases Finset.mem_union.1 (hdp ha) with h | h
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
        cases a with
        | e x y =>
          exact hpos₀ (x, y) (mem_eqs.2 hmem) (fun h' => hne (by rw [show x = s from
            congrArg Prod.fst h', show y = t₀ from congrArg Prod.snd h'])) hat
        | p q' u =>
          have := (hpl₀ q' u).1 hmem
          exact this.2 ((V1 (.p q' u) ⟨this.1, hcan c₀ hc₀ _ (Finset.mem_union_right _ hmem)⟩).1 hat)
      · rcases Finset.mem_insert.1 h with h' | h'
        · subst h'
          exact hpos _ hmpos (hval q hqc hat)
        · exact hpos a (Finset.mem_erase.1 h').2 hat
  refine ⟨nf', J', ⟨by omega, fun u hu => ?_, hI'.idem, hI'.dec, fun u hu => ?_,
    fun q u hu => ?_, fun c hc hlev => ?_, fun q u hu1 hu2 hu3 hu4 => ?_, fun u hu => ?_⟩⟩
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
      refine supp_transportC hord (hinv.supp q u hu1 hu hnfu hJ) (fun c hc b hb hble => ?_)
      apply V1
      cases b with
      | e a c' =>
        have := hor c hc a c' hb
        exact ⟨lt_of_le_of_lt hble hu, by simp only [lev] at hble; omega⟩
      | p q' v => exact ⟨lt_of_le_of_lt hble hu, hcan c hc _ hb⟩
  · by_cases hk : tr u = k
    · obtain rfl : u = s := hord.flat.tinj (hk.trans hs.symm)
      obtain ⟨c₀', hc₀', t₀, hM₀', -, -, -, -⟩ := hprod u hs hu
      obtain ⟨c₀, hc₀, -, rfl⟩ := mem_flatSetC.1 hc₀'
      exact ⟨c₀, hc₀, t₀, mem_eqs.1 ((EqFlat.mem_lits.1 hM₀'.1).resolve_right (by simp)).2⟩
    · rw [hag u hk] at hu; exact hinv.red u hu

end Step

/-! ## The model -/

theorem inv_baseC {S : Finset (MC Tm P)} {k₀ : ℕ} {J₀ : P → Tm → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (valC cn id J₀)) :
    InvC cn tr lr S k₀ J₀ k₀ id J₀ :=
  ⟨le_rfl, fun _ _ => rfl, fun _ => rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
    hint, fun _ _ h1 h2 => absurd h2 (not_lt.2 h1), fun _ h => absurd rfl h⟩

/-- **The per-context model with equality, read through the canonical
encoding.**  As `EqPred.pred_model_red`, for clauses of canonical atoms
closed under Eq with re-encoding (`ClosedC`). -/
theorem pred_modelC [Fintype Tm] {S : Finset (MC Tm P)} (hord : OrdOK tr lr)
    (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a)
    {k₀ : ℕ} (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : ClosedC cn tr lr S)
    (hcn : CnOK cn tr) (hcan : ∀ c ∈ S, ∀ a ∈ c.neg ∪ c.pos, Can cn a)
    (hnr : ∀ q v, cn q v = (q, v) ∨ (NoRed S v ∧ NoRed S (cn q v).2))
    {J₀ : P → Tm → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (valC cn id J₀)) :
    ∃ (nf : Tm → Tm) (J : P → Tm → Prop), (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ u, tr u < k₀ → nf u = u) ∧ (∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)) ∧
      (∀ c ∈ S, c.sat (valC cn nf J)) ∧
      (∀ q u, k₀ ≤ tr u → nf u = u → J q u → SuppC cn lr S nf J q u) ∧
      (∀ u, nf u ≠ u → ∃ c ∈ S, ∃ t, MA.e u t ∈ c.pos) := by
  have key : ∀ n, ∃ nf J, InvC cn tr lr S k₀ J₀ (k₀ + n) nf J := by
    intro n
    induction n with
    | zero => exact ⟨id, J₀, inv_baseC hint⟩
    | succ n ih =>
      obtain ⟨nf, J, h⟩ := ih
      exact stepC hord hor hnegp hcl hcn hcan hnr h
  obtain ⟨nf, J, h⟩ := key (Finset.univ.sup tr + 1)
  have hbig : ∀ u, tr u < k₀ + (Finset.univ.sup tr + 1) := fun u => by
    have := Finset.le_sup (f := tr) (Finset.mem_univ u); omega
  refine ⟨nf, J, h.idem, h.dec, h.low0, h.jint, fun c hc => h.sat c hc (fun a _ => ?_),
    fun q u h1 h2 h3 => h.supp q u h1 (hbig u) h2 h3, h.red⟩
  cases a with
  | e x _ => exact hbig x
  | p _ u => exact hbig u

end ContextCalculus.CBAlg.EqPredC
