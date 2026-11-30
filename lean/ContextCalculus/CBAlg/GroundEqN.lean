import ContextCalculus.CBAlg.GroundEqKM

/-!
# H5 (d): the ground context's candidate model with merged individuals

`GroundEq`/`EqPredC` model a ground atom with one rewritable term and its
individual end fixed inside the predicate symbol (`out R a`, `inn R a`).
After a merge `a ≈ b` the individual inside the symbol must be read through
its normal form, and renaming the clause set first fails (renaming changes
maximal literals; docs/CB-ALGORITHM-PROOF.md section 4.56, forty-second
session).  This file builds the candidate model **directly on KM's atoms**
(`KA`: concept atoms `B(t)`, role atoms `R(u, v)`, equations), where every
argument of an atom is rewritable, as in KM's Eq (`KClosed.supR` rewrites a
role atom at either end, `OnS`).  Skolem terms stay constants: Eq never
rewrites inside them.

* The valuation reads an atom at the normal forms of its arguments
  (`valK nf J`, `J` on atoms over normal forms).
* The literal order `lk` is any rank with `OrdK`: term-major on the largest
  argument (`levA`), equations below atoms over the same term, and
  **monotone**: replacing arguments by smaller terms lowers the rank
  (`OrdK.mono`).  `GroundEqNOrd` derives `OrdK` for KM's order read through
  the canonical encoding.
* The construction goes up the term order (as `EqPred.step`): at term `s`
  the equational layer is `EqFlat.step`; the atoms over `s` whose arguments
  are in normal form are produced as in the propositional candidate model;
  an atom over `s` with a reducible argument takes the value of its normal
  form (`IcG`, a candidate model with redirection), and a clause whose
  maximal atom has a reducible argument `w` is true because KM's Eq of the
  productive equation of `w` into it gives a smaller clause (induction on
  the ranks of the atoms over `s`).
* **`model_n`**: a closed set of KM ground clauses of the ground context's
  shape (no atom in a body, oriented equations, no empty clause) has a
  normal-form map `nf` and a valuation `J` satisfying every clause, with a
  productive clause for every true atom over normal forms (`SuppN`, what
  Hyper needs) and a **productive equation for every reducible term**
  (`ProdE`: a clause with `w ≈ t` maximal, every other literal false, and
  `nf t = nf w`).  No hypothesis on merges between individuals.
-/

namespace ContextCalculus.CBAlg.GroundEqN

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM

set_option linter.unusedSectionVars false

/-! ## A candidate model with redirection -/

section Cand

variable {A : Type} [DecidableEq A] (rk : A → ℕ) (S : Finset (PClause A)) (Ov : A → Prop) (nrm : A → A)
  (base : A → Prop)

open Classical in
/-- The candidate model over a base valuation: an atom outside `Ov` takes
its `base` value; an atom of `Ov` that `nrm` lowers takes the value of
`nrm a`; any other atom of `Ov` is true iff some clause produces it. -/
noncomputable def IcG : A → Prop :=
  (InvImage.wf rk wellFounded_lt).fix fun a ih =>
    if h : Ov a ∧ rk (nrm a) < rk a then ih (nrm a) h.2 else
    if Ov a then ∃ c ∈ S, ∃ hsm : StrictMaxR rk c a,
      (∀ b (hb : b ∈ c.neg), ih b (hsm.2.2 b (mem_lits.2 (Or.inl hb))
          (by rintro rfl; exact hsm.2.1 hb))) ∧
      (∀ b (hb : b ∈ c.pos) (hba : b ≠ a),
          ¬ ih b (hsm.2.2 b (mem_lits.2 (Or.inr hb)) hba))
    else base a

theorem IcG_red {a : A} (h : Ov a ∧ rk (nrm a) < rk a) :
    IcG rk S Ov nrm base a ↔ IcG rk S Ov nrm base (nrm a) := by
  classical
  conv_lhs => unfold IcG; rw [(InvImage.wf rk wellFounded_lt).fix_eq]
  rw [dif_pos h]; rfl

theorem IcG_prod {a : A} (hO : Ov a) (hn : ¬ rk (nrm a) < rk a) :
    IcG rk S Ov nrm base a ↔ ∃ c ∈ S, StrictMaxR rk c a ∧
      (∀ b ∈ c.neg, IcG rk S Ov nrm base b) ∧ (∀ b ∈ c.pos, b ≠ a → ¬ IcG rk S Ov nrm base b) := by
  classical
  conv_lhs => unfold IcG; rw [(InvImage.wf rk wellFounded_lt).fix_eq]
  rw [dif_neg (fun h => hn h.2), if_pos hO]
  constructor
  · rintro ⟨c, hc, hsm, hneg, hpos⟩
    exact ⟨c, hc, hsm, fun b hb => hneg b hb, fun b hb hba => hpos b hb hba⟩
  · rintro ⟨c, hc, hsm, hneg, hpos⟩
    exact ⟨c, hc, hsm, fun b hb => hneg b hb, fun b hb hba => hpos b hb hba⟩

theorem IcG_base {a : A} (hO : ¬ Ov a) : IcG rk S Ov nrm base a ↔ base a := by
  classical
  conv_lhs => unfold IcG; rw [(InvImage.wf rk wellFounded_lt).fix_eq]
  rw [dif_neg (fun h => hO h.1), if_neg hO]

end Cand

/-! ## Atoms, values, the order -/

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable (tr : GT F Ind → ℕ)

/-- The level of a ground atom: its largest argument. -/
def levA : GA F Con Rol Ind → ℕ
  | .c _ t => tr t
  | .r _ u v => max (tr u) (tr v)

/-- The level of a KM atom (an equation: its larger side). -/
def levK : KA F Con Rol Ind → ℕ
  | .a x => levA tr x
  | .e a _ => tr a

/-- An atom whose terms lie below `k`. -/
def LowK (k : ℕ) : KA F Con Rol Ind → Prop
  | .a x => levA tr x < k
  | .e a b => tr a < k ∧ tr b < k

/-- The atom at the normal forms of its arguments. -/
def nfA (nf : GT F Ind → GT F Ind) : GA F Con Rol Ind → GA F Con Rol Ind
  | .c B t => .c B (nf t)
  | .r R u v => .r R (nf u) (nf v)

/-- The value of a KM atom: an equation by the normal forms, an atom by `J`
at the normal forms of its arguments. -/
def valK (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop) : KA F Con Rol Ind → Prop
  | .a x => J (nfA nf x)
  | .e a b => nf a = nf b

/-- `y` is `x` with some arguments replaced by terms of at most their rank. -/
def Below : GA F Con Rol Ind → GA F Con Rol Ind → Prop
  | .c B' t', .c B t => B' = B ∧ tr t' ≤ tr t
  | .r R' u' v', .r R u v => R' = R ∧ tr u' ≤ tr u ∧ tr v' ≤ tr v
  | _, _ => False

variable (lk : Bool × KA F Con Rol Ind → ℕ)

/-- `l` is a maximal literal of `c` in the order `lk`. -/
def MaxK (c : KC F Con Rol Ind) (l : Bool × KA F Con Rol Ind) : Prop :=
  l ∈ mlitsK c ∧ ∀ l' ∈ mlitsK c, lk l' ≤ lk l

/-- The atom rank of the candidate model. -/
def rkK (y : KA F Con Rol Ind) : ℕ := lk (true, y)

/-- The order on equational literals. -/
def flrK : EqFlat.Lit (GT F Ind) → ℕ := fun l => lk (l.1, .e l.2.1 l.2.2)

/-- **KM's Eq rules**, closed modulo subsumption, for the order `lk`. -/
structure KClosedN (KS : Finset (KC F Con Rol Ind)) : Prop where
  supP : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, MaxK lk c₀ (true, .e s t) → MaxK lk c (true, .e s u) →
    u ≠ t → SubsumedK (supPK tr c₀ c s t u) KS
  supN : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t u, MaxK lk c₀ (true, .e s t) → MaxK lk c (false, .e s u) →
    SubsumedK (supNK tr c₀ c s t u) KS
  fact : ∀ c ∈ KS, ∀ s t t', MaxK lk c (true, .e s t) → KA.e s t' ∈ c.pos → t' ≠ t →
    SubsumedK (factK tr c s t t') KS
  supR : ∀ c₀ ∈ KS, ∀ c ∈ KS, ∀ s t x, MaxK lk c₀ (true, .e s t) → MaxK lk c (true, .a x) →
    OnS s x → SubsumedK (supRK c₀ c s t x) KS

/-- **The literal order**: term-major on the level, equations below atoms
over the same term, injective on atoms of the ground context, and monotone
under replacing arguments by smaller terms. -/
structure OrdK : Prop where
  flat : EqFlat.OrdOK tr (flrK lk)
  ainj : ∀ b b' x y, GAOK x → GAOK y → lk (b, .a x) = lk (b', .a y) → x = y
  ep : ∀ b b' a c x, GAOK x → tr a ≤ levA tr x → lk (b, .e a c) < lk (b', .a x)
  pe : ∀ b b' a c x, GAOK x → levA tr x < tr a → lk (b', .a x) < lk (b, .e a c)
  pp : ∀ b b' x y, GAOK x → GAOK y → levA tr x < levA tr y → lk (b, .a x) < lk (b', .a y)
  mono : ∀ x y, GAOK x → GAOK y → Below tr y x → y ≠ x → lk (true, .a y) < lk (true, .a x)

/-- A productive clause for the atom `x`. -/
def SuppN (S : Finset (KC F Con Rol Ind)) (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop)
    (x : GA F Con Rol Ind) : Prop :=
  ∃ c ∈ S, StrictMaxR (rkK lk) c (.a x) ∧ (∀ b ∈ c.neg, valK nf J b) ∧
    ∀ b ∈ c.pos, b ≠ .a x → ¬ valK nf J b

/-- A productive equation for the term `w`. -/
def ProdE (S : Finset (KC F Con Rol Ind)) (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop)
    (w : GT F Ind) : Prop :=
  ∃ c ∈ S, ∃ t, MaxK lk c (true, .e w t) ∧ tr t < tr w ∧ nf t = nf w ∧
    (∀ b ∈ c.neg, valK nf J b) ∧ ∀ b ∈ c.pos, b ≠ .e w t → ¬ valK nf J b

/-- The invariant after the terms of rank below `k`. -/
structure InvN (S : Finset (KC F Con Rol Ind)) (k : ℕ) (nf : GT F Ind → GT F Ind)
    (J : GA F Con Rol Ind → Prop) : Prop where
  above : ∀ u, k ≤ tr u → nf u = u
  idem : ∀ u, nf (nf u) = nf u
  dec : ∀ u, tr (nf u) ≤ tr u
  sat : ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k) → c.sat (valK nf J)
  supp : ∀ x, GAOK x → levA tr x < k → nfA nf x = x → J x → SuppN lk S nf J x
  prod : ∀ w, tr w < k → nf w ≠ w → ProdE tr lk S nf J w

variable {tr lk}

/-! ## Basic facts -/

theorem mem_mlitsK {c : KC F Con Rol Ind} {l : Bool × KA F Con Rol Ind} :
    l ∈ mlitsK c ↔ (l.1 = true ∧ l.2 ∈ c.pos) ∨ (l.1 = false ∧ l.2 ∈ c.neg) := by
  rcases l with ⟨b, a⟩
  cases b <;> simp [mlitsK]

theorem levA_nfA {nf : GT F Ind → GT F Ind} (hdec : ∀ u, tr (nf u) ≤ tr u) (x : GA F Con Rol Ind) :
    levA tr (nfA nf x) ≤ levA tr x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · exact hdec t
  · simp only [levA, nfA]; have := hdec u; have := hdec v; omega

theorem below_nfA {nf : GT F Ind → GT F Ind} (hdec : ∀ u, tr (nf u) ≤ tr u) (x : GA F Con Rol Ind) :
    Below tr (nfA nf x) x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · exact ⟨rfl, hdec t⟩
  · exact ⟨rfl, hdec u, hdec v⟩

theorem nfA_nfA {nf : GT F Ind → GT F Ind} (hid : ∀ u, nf (nf u) = nf u) (x : GA F Con Rol Ind) :
    nfA nf (nfA nf x) = nfA nf x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩ <;> simp [nfA, hid]

/-- An individual's normal form is an individual. -/
theorem ind_of_le (hlow : IndLow tr) {o : Ind} {t : GT F Ind} (h : tr t ≤ tr (.i o)) :
    ∃ o', t = .i o' := by
  rcases t with o' | ⟨k, o'⟩
  · exact ⟨o', rfl⟩
  · exact absurd h (not_le.2 (hlow o k o'))

theorem gaok_below (hlow : IndLow tr) {x y : GA F Con Rol Ind} (hx : GAOK x) (h : Below tr y x) :
    GAOK y := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩ <;> rcases y with ⟨B', t'⟩ | ⟨R', u', v'⟩
  · trivial
  · exact h.elim
  · exact h.elim
  · obtain ⟨-, hu, hv⟩ := h
    rcases u with a | ⟨k, o⟩
    · obtain ⟨a', rfl⟩ := ind_of_le hlow hu
      rcases v' <;> trivial
    · rcases v with b | ⟨k', o'⟩
      · obtain ⟨b', rfl⟩ := ind_of_le hlow hv
        rcases u' <;> trivial
      · exact hx.elim

theorem nfA_agree {k : ℕ} {nf nf' : GT F Ind → GT F Ind} (h : ∀ u, tr u < k → nf' u = nf u)
    {x : GA F Con Rol Ind} (hx : levA tr x < k) : nfA nf' x = nfA nf x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · simp only [nfA]; rw [h t hx]
  · simp only [levA] at hx
    simp only [nfA]; rw [h u (by omega), h v (by omega)]

/-- Values below `k` depend only on `nf` and `J` below `k`. -/
theorem valK_agree {k : ℕ} {nf nf' : GT F Ind → GT F Ind} {J J' : GA F Con Rol Ind → Prop}
    (hdec : ∀ u, tr (nf u) ≤ tr u) (hn : ∀ u, tr u < k → nf' u = nf u)
    (hj : ∀ x, levA tr x < k → (J' x ↔ J x)) {y : KA F Con Rol Ind} (hy : LowK tr k y) :
    valK nf' J' y ↔ valK nf J y := by
  rcases y with x | ⟨a, b⟩
  · simp only [valK]; rw [nfA_agree hn hy]
    exact hj _ (lt_of_le_of_lt (levA_nfA hdec x) hy)
  · simp only [valK]; rw [hn a hy.1, hn b hy.2]

theorem onS_lev {s : GT F Ind} {x : GA F Con Rol Ind} (h : OnS s x) : tr s ≤ levA tr x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · simp only [OnS] at h; subst h; exact le_rfl
  · simp only [OnS] at h; simp only [levA]; rcases h with rfl | rfl <;> omega

theorem onS_of_lev (hinj : Function.Injective tr) {s : GT F Ind} {x : GA F Con Rol Ind}
    (h : levA tr x = tr s) : OnS s x := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · exact hinj h
  · simp only [levA] at h
    rcases le_total (tr u) (tr v) with h' | h'
    · rw [max_eq_right h'] at h; exact Or.inr (hinj h)
    · rw [max_eq_left h'] at h; exact Or.inl (hinj h)

theorem exists_red {nf : GT F Ind → GT F Ind} {x : GA F Con Rol Ind} (h : nfA nf x ≠ x) :
    ∃ w, OnS w x ∧ nf w ≠ w := by
  rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
  · exact ⟨t, rfl, fun h' => h (by simp [nfA, h'])⟩
  · by_cases hu : nf u = u
    · by_cases hv : nf v = v
      · exact absurd (by simp [nfA, hu, hv]) h
      · exact ⟨v, Or.inr rfl, hv⟩
    · exact ⟨u, Or.inl rfl, hu⟩

theorem nfA_rwG {nf : GT F Ind → GT F Ind} {w t : GT F Ind} (h : nf t = nf w) (x : GA F Con Rol Ind) :
    nfA nf (rwG w t x) = nfA nf x := by
  have key : ∀ u, nf (if u = w then t else u) = nf u := fun u => by
    split_ifs with hu
    · rw [h, hu]
    · rfl
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [rwG, nfA, key]
  · simp only [rwG, nfA, key]

theorem below_rwG {w t : GT F Ind} (h : tr t < tr w) (x : GA F Con Rol Ind) :
    Below tr (rwG w t x) x := by
  have key : ∀ u, tr (if u = w then t else u) ≤ tr u := fun u => by
    split_ifs with hu
    · rw [hu]; exact le_of_lt h
    · exact le_rfl
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · exact ⟨rfl, key u⟩
  · exact ⟨rfl, key u, key v⟩

theorem rwG_ne {w t : GT F Ind} (h : t ≠ w) {x : GA F Con Rol Ind} (hx : OnS w x) : rwG w t x ≠ x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · simp only [OnS] at hx; subst hx; simp [rwG, h]
  · simp only [OnS] at hx
    rcases hx with rfl | rfl
    · simp [rwG, h]
    · intro h'
      simp only [rwG, GA.r.injEq, if_true] at h'
      exact h h'.2.2

theorem levA_rwG {w t : GT F Ind} (h : tr t < tr w) (x : GA F Con Rol Ind) :
    levA tr (rwG w t x) ≤ levA tr x := by
  have key : ∀ u, tr (if u = w then t else u) ≤ tr u := fun u => by
    split_ifs with hu
    · rw [hu]; exact le_of_lt h
    · exact le_rfl
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · exact key u
  · simp only [levA, rwG]; have := key u; have := key v; omega

/-- `rkK` is injective on the atoms of the ground context. -/
theorem rkK_inj (hord : OrdK tr lk) {y y' : KA F Con Rol Ind}
    (hy : ∀ x, y = .a x → GAOK x) (hy' : ∀ x, y' = .a x → GAOK x) (h : rkK lk y = rkK lk y') :
    y = y' := by
  simp only [rkK] at h
  rcases y with x | ⟨a, c⟩ <;> rcases y' with x' | ⟨a', c'⟩
  · rw [hord.ainj _ _ x x' (hy x rfl) (hy' x' rfl) h]
  · rcases le_or_gt (tr a') (levA tr x) with h1 | h1
    · exact absurd h (ne_of_gt (hord.ep _ _ _ _ _ (hy x rfl) h1))
    · exact absurd h (ne_of_lt (hord.pe _ _ _ _ _ (hy x rfl) h1))
  · rcases le_or_gt (tr a) (levA tr x') with h1 | h1
    · exact absurd h (ne_of_lt (hord.ep _ _ _ _ _ (hy' x' rfl) h1))
    · exact absurd h (ne_of_gt (hord.pe _ _ _ _ _ (hy' x' rfl) h1))
  · have := hord.flat.linj (a₁ := (true, (a, c))) (a₂ := (true, (a', c'))) h
    simp only [Prod.mk.injEq, true_and] at this
    rw [this.1, this.2]

/-- The literals of a clause with a maximal equation `w ≈ t` lie at or
below `w`, its atoms strictly below. -/
theorem maxK_e_bounds (hord : OrdK tr lk) {c : KC F Con Rol Ind} {w t : GT F Ind}
    (hok : ∀ x, KA.a x ∈ c.neg ∪ c.pos → GAOK x) (hM : MaxK lk c (true, .e w t)) :
    ∀ y ∈ c.neg ∪ c.pos, (∀ x, y = .a x → levA tr x < tr w) ∧ levK tr y ≤ tr w := by
  intro y hy
  have hl : ∃ b, (b, y) ∈ mlitsK c := by
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨false, mem_mlitsK.2 (Or.inr ⟨rfl, h⟩)⟩
    · exact ⟨true, mem_mlitsK.2 (Or.inl ⟨rfl, h⟩)⟩
  obtain ⟨b, hb⟩ := hl
  have hle := hM.2 _ hb
  rcases y with x | ⟨a, a'⟩
  · have hxw : levA tr x < tr w := by
      by_contra hc
      exact absurd hle (not_le.2 (hord.ep true b w t x (hok x hy) (not_lt.1 hc)))
    exact ⟨fun x' hx' => by cases hx'; exact hxw, le_of_lt hxw⟩
  · refine ⟨fun x' hx' => (by cases hx'), ?_⟩
    by_contra hc
    push Not at hc
    exact absurd hle (not_le.2 (hord.flat.term true b (w, t) (a, a') hc))

/-- The literals of a clause with a strictly maximal atom `x` lie at or
below `x`'s level. -/
theorem smax_bounds (hord : OrdK tr lk) {c : KC F Con Rol Ind} {x : GA F Con Rol Ind}
    (hok : ∀ x, KA.a x ∈ c.neg ∪ c.pos → GAOK x) (hx : GAOK x)
    (h : StrictMaxR (rkK lk) c (.a x)) : ∀ y ∈ c.neg ∪ c.pos, levK tr y ≤ levA tr x := by
  intro y hy
  by_cases hyx : y = .a x
  · subst hyx; exact le_rfl
  have hlt := h.2.2 y (mem_lits.2 (Finset.mem_union.1 hy)) hyx
  simp only [rkK] at hlt
  by_contra hgt
  push Not at hgt
  rcases y with x' | ⟨a, a'⟩
  · exact absurd hlt (not_lt.2 (le_of_lt (hord.pp true true x x' hx (hok x' hy) hgt)))
  · exact absurd hlt (not_lt.2 (le_of_lt (hord.pe true true a a' x hx hgt)))

/-! ## The flat clauses -/

/-- The equational atoms of a set of KM atoms. -/
def eqsK (X : Finset (KA F Con Rol Ind)) : Finset (EqFlat.At (GT F Ind)) :=
  X.biUnion (fun a => match a with
    | .e s t => {(s, t)}
    | .a _ => ∅)

theorem mem_eqsK {X : Finset (KA F Con Rol Ind)} {a : EqFlat.At (GT F Ind)} :
    a ∈ eqsK X ↔ KA.e a.1 a.2 ∈ X := by
  constructor
  · intro h
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 h
    cases b with
    | e s t =>
      simp only [Finset.mem_singleton] at hab
      subst hab; exact hb
    | a _ => simp at hab
  · intro h
    exact Finset.mem_biUnion.2 ⟨.e a.1 a.2, h, by simp⟩

theorem eqsK_union (X Y : Finset (KA F Con Rol Ind)) : eqsK (X ∪ Y) = eqsK X ∪ eqsK Y := by
  ext a; simp [mem_eqsK]

theorem eqsK_erase_e (X : Finset (KA F Con Rol Ind)) (s t : GT F Ind) :
    eqsK (X.erase (.e s t)) = (eqsK X).erase (s, t) := by
  ext a
  simp only [mem_eqsK, Finset.mem_erase, ne_eq, KA.e.injEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (by rw [h]; simp), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Prod.ext h.1 h.2), h2⟩

theorem eqsK_insert_e (X : Finset (KA F Con Rol Ind)) (a : EqFlat.At (GT F Ind)) :
    eqsK (insert (.e a.1 a.2) X) = insert a (eqsK X) := by
  ext b
  simp only [mem_eqsK, Finset.mem_insert, KA.e.injEq]
  constructor
  · rintro (h | h)
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr h

/-- The equational part of a clause. -/
def flatK (c : KC F Con Rol Ind) : EqFlat.Cl (GT F Ind) := ⟨eqsK c.neg, eqsK c.pos⟩

variable (tr) in
/-- Every atom in the head of `c` lies below `k` and is false. -/
def PredLowK (k : ℕ) (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop)
    (c : KC F Con Rol Ind) : Prop :=
  ∀ x, KA.a x ∈ c.pos → levA tr x < k ∧ ¬ valK nf J (.a x)

open Classical in
variable (tr) in
/-- The flat clauses at stage `k`. -/
noncomputable def flatSetK (S : Finset (KC F Con Rol Ind)) (k : ℕ) (nf : GT F Ind → GT F Ind)
    (J : GA F Con Rol Ind → Prop) : Finset (EqFlat.Cl (GT F Ind)) :=
  (S.filter (PredLowK tr k nf J)).image flatK

theorem mem_flatSetK {S : Finset (KC F Con Rol Ind)} {k : ℕ} {nf : GT F Ind → GT F Ind}
    {J : GA F Con Rol Ind → Prop} {c' : EqFlat.Cl (GT F Ind)} :
    c' ∈ flatSetK tr S k nf J ↔ ∃ c ∈ S, PredLowK tr k nf J c ∧ flatK c = c' := by
  classical
  simp only [flatSetK, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, h3⟩; exact ⟨c, h1, h2, h3⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, h3⟩

theorem predLow_ofK {k : ℕ} {nf : GT F Ind → GT F Ind} {J : GA F Con Rol Ind → Prop}
    {c₀ c d : KC F Con Rol Ind} (h₀ : PredLowK tr k nf J c₀) (h : PredLowK tr k nf J c)
    (hp : ∀ x, KA.a x ∈ d.pos → KA.a x ∈ c₀.pos ∨ KA.a x ∈ c.pos) : PredLowK tr k nf J d := by
  intro x hx
  rcases hp x hx with h' | h'
  · exact h₀ x h'
  · exact h x h'

theorem isMax_flatK (hord : OrdK tr lk) {k : ℕ} {nf : GT F Ind → GT F Ind}
    {J : GA F Con Rol Ind → Prop} {c : KC F Con Rol Ind}
    (hok : ∀ x, KA.a x ∈ c.neg ∪ c.pos → GAOK x) (hnp : ∀ x, KA.a x ∉ c.neg)
    (hc : PredLowK tr k nf J c) {s : GT F Ind} (hs : tr s = k) {b : Bool} {t : GT F Ind}
    (h : EqFlat.IsMax (flrK lk) (flatK c) (b, (s, t))) : MaxK lk c (b, .e s t) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rcases EqFlat.mem_lits.1 h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 <;> subst h1 <;>
      rw [mem_mlitsK]
    · exact Or.inl ⟨rfl, mem_eqsK.1 h2⟩
    · exact Or.inr ⟨rfl, mem_eqsK.1 h2⟩
  · rcases l with ⟨b', a⟩
    cases a with
    | e x y =>
      have : (b', (x, y)) ∈ EqFlat.lits (flatK c) := by
        rw [EqFlat.mem_lits]
        rcases mem_mlitsK.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 <;> subst h1
        · exact Or.inl ⟨rfl, mem_eqsK.2 h2⟩
        · exact Or.inr ⟨rfl, mem_eqsK.2 h2⟩
      exact h.2 _ this
    | a x =>
      rcases mem_mlitsK.1 hl with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hu := (hc x h2).1
        exact le_of_lt (hord.pe b b' s t x (hok x (Finset.mem_union_right _ h2)) (by omega))
      · exact absurd h2 (hnp x)

/-! ## The step -/

/-- Atoms over the term `s`. -/
def OvK (s : GT F Ind) (y : KA F Con Rol Ind) : Prop := ∃ x, y = .a x ∧ OnS s x

/-- The atom at the normal forms of its arguments. -/
def nrmK (nf : GT F Ind → GT F Ind) : KA F Con Rol Ind → KA F Con Rol Ind
  | .a x => .a (nfA nf x)
  | .e a b => .e a b

section Step

variable {S : Finset (KC F Con Rol Ind)} (hord : OrdK tr lk) (hlow : IndLow tr)
  (hok : ∀ c ∈ S, ∀ x, KA.a x ∈ c.neg ∪ c.pos → GAOK x) (hnp : ∀ c ∈ S, ∀ x, KA.a x ∉ c.neg)
  (hor : ∀ c ∈ S, ∀ a b, KA.e a b ∈ c.neg ∪ c.pos → tr b < tr a) (hcl : KClosedN tr lk S)

include hord hlow hok hnp hor hcl in
theorem stepN {k : ℕ} {nf : GT F Ind → GT F Ind} {J : GA F Con Rol Ind → Prop}
    (hinv : InvN tr lk S k nf J) : ∃ nf' J', InvN tr lk S (k + 1) nf' J' := by
  classical
  by_cases hex : ∃ s, tr s = k
  swap
  · have hlt : ∀ x : GA F Con Rol Ind, levA tr x < k + 1 → levA tr x < k := by
      intro x hx
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hx) with h | h
      · exact h
      · rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
        · exact absurd ⟨t, h⟩ hex
        · simp only [levA] at h
          rcases le_total (tr u) (tr v) with h' | h'
          · rw [max_eq_right h'] at h; exact absurd ⟨v, h⟩ hex
          · rw [max_eq_left h'] at h; exact absurd ⟨u, h⟩ hex
    refine ⟨nf, J, ⟨fun u hu => hinv.above u (by omega), hinv.idem, hinv.dec,
      fun c hc hlow' => hinv.sat c hc (fun y hy => ?_), fun x hx h1 h2 h3 => hinv.supp x hx (hlt x h1) h2 h3,
      fun w hw hr => hinv.prod w ?_ hr⟩⟩
    · rcases y with x | ⟨a, b⟩
      · exact hlt x (hlow' _ hy)
      · have := hlow' _ hy
        simp only [levK] at this
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 this) with h | h
        · exact h
        · exact absurd ⟨a, h⟩ hex
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw) with h | h
      · exact h
      · exact absurd ⟨w, h⟩ hex
  obtain ⟨s, hs⟩ := hex
  have hinj := hord.flat.tinj
  -- the flat clauses
  have hfor : EqFlat.Oriented tr (flatSetK tr S k nf J) := by
    intro c' hc' a ha
    obtain ⟨c, hc, -, rfl⟩ := mem_flatSetK.1 hc'
    rcases Finset.mem_union.1 ha with h | h
    · exact hor c hc a.1 a.2 (Finset.mem_union_left _ (mem_eqsK.1 h))
    · exact hor c hc a.1 a.2 (Finset.mem_union_right _ (mem_eqsK.1 h))
  have hIf : EqFlat.Inv (tr := tr) (flatSetK tr S k nf J) k nf := by
    refine ⟨hinv.above, hinv.idem, hinv.dec, fun c' hc' hlow' => ?_⟩
    obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetK.1 hc'
    have hsat := hinv.sat c hc (fun a ha => by
      cases a with
      | e x y =>
        rcases Finset.mem_union.1 ha with h | h
        · exact hlow' (x, y) (Finset.mem_union_left _ (mem_eqsK.2 h))
        · exact hlow' (x, y) (Finset.mem_union_right _ (mem_eqsK.2 h))
      | a x =>
        rcases Finset.mem_union.1 ha with h | h
        · exact absurd h (hnp c hc x)
        · exact (hpl x h).1)
    intro hneg
    obtain ⟨b, hb, hbt⟩ := hsat (fun b hb => by
      cases b with
      | e x y => exact hneg (x, y) (mem_eqsK.2 hb)
      | a x => exact absurd hb (hnp c hc x))
    cases b with
    | e x y => exact ⟨(x, y), mem_eqsK.2 hb, hbt⟩
    | a x => exact absurd hbt (hpl x hb).2
  have hclk : ∀ s', tr s' = k → EqFlat.ClosedAt tr (flrK lk) (flatSetK tr S k nf J) s' := by
    intro s' hs'
    refine ⟨fun c₀' hc₀' c' hc' t u hM₀ hM hne => ?_, fun c₀' hc₀' c' hc' t u hM₀ hM => ?_,
      fun c' hc' t t' hM ht' hne => ?_⟩
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetK.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetK.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supP c₀ hc₀ c hc s' t u
        (isMax_flatK hord (hok c₀ hc₀) (hnp c₀ hc₀) hpl₀ hs' hM₀)
        (isMax_flatK hord (hok c hc) (hnp c hc) hpl hs' hM) hne
      refine ⟨flatK d, mem_flatSetK.2 ⟨d, hd, predLow_ofK hpl₀ hpl (fun x hx => ?_), rfl⟩, ?_, ?_⟩
      · have := hdp hx
        simp only [supPK, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, oriK] at this
        rcases this with h | h | h
        · exact Or.inl h.2
        · exact absurd h (by simp)
        · exact Or.inr h.2
      · intro a ha
        have h := mem_eqsK.2 (hdn (mem_eqsK.1 ha))
        simp only [supPK, eqsK_union] at h
        simpa [flatK, EqFlat.supP] using h
      · intro a ha
        have h := mem_eqsK.2 (hdp (mem_eqsK.1 ha))
        simp only [supPK, oriK, eqsK_union, eqsK_erase_e, eqsK_insert_e] at h
        simpa [flatK, EqFlat.supP] using h
    · obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetK.1 hc₀'
      obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetK.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.supN c₀ hc₀ c hc s' t u
        (isMax_flatK hord (hok c₀ hc₀) (hnp c₀ hc₀) hpl₀ hs' hM₀)
        (isMax_flatK hord (hok c hc) (hnp c hc) hpl hs' hM)
      refine ⟨flatK d, mem_flatSetK.2 ⟨d, hd, predLow_ofK hpl₀ hpl (fun x hx => ?_), rfl⟩, ?_, ?_⟩
      · have := hdp hx
        simp only [supNK, Finset.mem_union, Finset.mem_erase] at this
        rcases this with h | h
        · exact Or.inl h.2
        · exact Or.inr h
      · intro a ha
        have h := mem_eqsK.2 (hdn (mem_eqsK.1 ha))
        simp only [supNK, oriK, eqsK_union] at h
        simp only [flatK, EqFlat.supN]
        split_ifs at h ⊢
        · simpa [eqsK_erase_e] using h
        · simpa [eqsK_erase_e, eqsK_insert_e] using h
      · intro a ha
        have h := mem_eqsK.2 (hdp (mem_eqsK.1 ha))
        simp only [supNK, eqsK_union, eqsK_erase_e] at h
        simpa [flatK, EqFlat.supN] using h
    · obtain ⟨c, hc, hpl, rfl⟩ := mem_flatSetK.1 hc'
      obtain ⟨d, hd, hdn, hdp⟩ := hcl.fact c hc s' t t'
        (isMax_flatK hord (hok c hc) (hnp c hc) hpl hs' hM) (mem_eqsK.1 ht') hne
      refine ⟨flatK d, mem_flatSetK.2 ⟨d, hd, predLow_ofK hpl hpl (fun x hx => ?_), rfl⟩, ?_, ?_⟩
      · exact Or.inl (Finset.mem_erase.1 (hdp hx)).2
      · intro a ha
        have h := mem_eqsK.2 (hdn (mem_eqsK.1 ha))
        simp only [factK, oriK, eqsK_insert_e] at h
        simpa [flatK, EqFlat.fact] using h
      · intro a ha
        have h := mem_eqsK.2 (hdp (mem_eqsK.1 ha))
        simp only [factK, eqsK_erase_e] at h
        simpa [flatK, EqFlat.fact] using h
  obtain ⟨nf', hI', hag, hprod⟩ := EqFlat.step hord.flat hfor hIf hclk
  have hag' : ∀ u, tr u < k → nf' u = nf u := fun u hu => hag u (by omega)
  have hnfs : ∀ u, tr u ≤ k → tr (nf' u) ≤ k := fun u hu => le_trans (hI'.dec u) hu
  -- the atoms over `s`
  obtain ⟨It, hIt⟩ : ∃ It : KA F Con Rol Ind → Prop,
      It = IcG (rkK lk) S (OvK s) (nrmK nf') (valK nf' J) := ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : GA F Con Rol Ind → Prop,
      J' = fun z => if OnS s z then It (.a z) else J z := ⟨_, rfl⟩
  have hJ'low : ∀ x, levA tr x < k → (J' x ↔ J x) := by
    intro x hx
    have : ¬ OnS s x := fun h => by have := onS_lev (tr := tr) h; omega
    simp [hJ', this]
  have V1 : ∀ y, LowK tr k y → (valK nf' J' y ↔ valK nf J y) :=
    fun y hy => valK_agree hinv.dec hag' hJ'low hy
  have hgaN : ∀ x : GA F Con Rol Ind, GAOK x → GAOK (nfA nf' x) := fun x hx =>
    gaok_below hlow hx (below_nfA hI'.dec x)
  -- an atom over `s` reads its candidate value
  have VO : ∀ x : GA F Con Rol Ind, GAOK x → OnS s x → (valK nf' J' (.a x) ↔ It (.a x)) := by
    intro x hx hon
    show J' (nfA nf' x) ↔ It (.a x)
    by_cases hn : nfA nf' x = x
    · rw [hn]; simp [hJ', hon]
    have hlt : rkK lk (nrmK nf' (.a x)) < rkK lk (.a x) :=
      hord.mono x (nfA nf' x) hx (hgaN x hx) (below_nfA hI'.dec x) hn
    rw [hIt, IcG_red _ _ _ _ _ ⟨⟨x, rfl, hon⟩, hlt⟩, ← hIt]
    show J' (nfA nf' x) ↔ It (.a (nfA nf' x))
    by_cases hon' : OnS s (nfA nf' x)
    · simp [hJ', hon']
    · have hO : ¬ OvK s (.a (nfA nf' x)) := by
        rintro ⟨x', hx', hon''⟩; cases hx'; exact hon' hon''
      rw [hIt, IcG_base _ _ _ _ _ hO]
      simp only [hJ', hon', if_false, valK, nfA_nfA hI'.idem]
  -- an atom not over `s` reads its old value
  have VB : ∀ y, ¬ OvK s y → LowK tr (k + 1) y → (It y ↔ valK nf' J' y) := by
    intro y hO hy
    rw [hIt, IcG_base _ _ _ _ _ hO]
    rcases y with x | ⟨a, b⟩
    · have hnon : ¬ OnS s x := fun h => hO ⟨x, rfl, h⟩
      have hx : levA tr x < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (show levA tr x < k + 1 from hy)) with h | h
        · exact h
        · exact absurd (onS_of_lev hinj (h.trans hs.symm)) hnon
      show J (nfA nf' x) ↔ J' (nfA nf' x)
      rw [hJ'low _ (lt_of_le_of_lt (levA_nfA hI'.dec x) hx)]
    · exact Iff.rfl
  have lowOf : ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1) → ∀ y ∈ c.neg ∪ c.pos,
      LowK tr (k + 1) y := by
    intro c hc hlev y hy
    rcases y with x | ⟨a, b⟩
    · exact hlev _ hy
    · have := hor c hc a b hy
      have h2 : tr a < k + 1 := hlev _ hy
      exact ⟨h2, by omega⟩
  have itv : ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1) → ∀ y ∈ c.neg ∪ c.pos,
      (It y ↔ valK nf' J' y) := by
    intro c hc hlev y hy
    by_cases hO : OvK s y
    · obtain ⟨x, rfl, hon⟩ := hO
      exact (VO x (hok c hc x hy) hon).symm
    · exact VB y hO (lowOf c hc hlev y hy)
  -- clauses without an atom over `s`
  have hA : ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1) → (∀ x, KA.a x ∈ c.pos → ¬ OnS s x) →
      c.sat (valK nf' J') := by
    intro c hc hlev hns hneg
    by_cases hpl : PredLowK tr k nf J c
    · obtain ⟨a, ha, hat⟩ := hI'.sat (flatK c) (mem_flatSetK.2 ⟨c, hc, hpl, rfl⟩)
        (fun a ha => by
          rcases Finset.mem_union.1 ha with h | h
          · exact hlev _ (Finset.mem_union_left _ (mem_eqsK.1 h))
          · exact hlev _ (Finset.mem_union_right _ (mem_eqsK.1 h)))
        (fun a ha => hneg _ (mem_eqsK.1 ha))
      exact ⟨_, mem_eqsK.1 ha, hat⟩
    · simp only [PredLowK, not_forall, not_and_or, not_not] at hpl
      obtain ⟨x, hx, hpl⟩ := hpl
      have hxk : levA tr x < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (hlev _ (Finset.mem_union_right _ hx))) with h | h
        · exact h
        · exact absurd (onS_of_lev hinj (h.trans hs.symm)) (hns x hx)
      rcases hpl with hpl | hpl
      · exact absurd hxk hpl
      · exact ⟨_, hx, (V1 (.a x) hxk).2 hpl⟩
  -- the maximal literal of a clause with an atom over `s`
  have hmaxS : ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1) → ∀ x₁, KA.a x₁ ∈ c.pos →
      OnS s x₁ → ∃ x, OnS s x ∧ MaxK lk c (true, .a x) ∧
        ∀ y ∈ c.neg ∪ c.pos, y ≠ .a x → rkK lk y < rkK lk (.a x) := by
    intro c hc hlev x₁ hx₁ hon₁
    have hok₁ := hok c hc x₁ (Finset.mem_union_right _ hx₁)
    have hl₁ : levA tr x₁ = k := by
      have := onS_lev (tr := tr) hon₁
      have := hlev _ (Finset.mem_union_right _ hx₁)
      simp only [levK] at this; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (c.neg ∪ c.pos) (rkK lk)
      ⟨_, Finset.mem_union_right _ hx₁⟩
    have hlev' : ∀ y ∈ c.neg ∪ c.pos, levK tr y ≤ k := fun y hy => Nat.lt_succ_iff.1 (hlev y hy)
    obtain ⟨x, rfl, hon⟩ : ∃ x, m = .a x ∧ OnS s x := by
      rcases m with z | ⟨a, c'⟩
      · refine ⟨z, rfl, ?_⟩
        have hz := hlev' _ hm
        simp only [levK] at hz
        rcases lt_or_eq_of_le hz with h | h
        · exact absurd (hmax _ (Finset.mem_union_right _ hx₁))
            (not_le.2 (hord.pp true true z x₁ (hok c hc z hm) hok₁ (by omega)))
        · exact onS_of_lev hinj (h.trans hs.symm)
      · have h1 : tr a ≤ levA tr x₁ := by have := hlev' _ hm; simp only [levK] at this; omega
        exact absurd (hmax _ (Finset.mem_union_right _ hx₁))
          (not_le.2 (hord.ep true true a c' x₁ hok₁ h1))
    have hmpos : KA.a x ∈ c.pos := by
      rcases Finset.mem_union.1 hm with h | h
      · exact absurd h (hnp c hc x)
      · exact h
    have hokS : ∀ y ∈ c.neg ∪ c.pos, ∀ x', y = .a x' → GAOK x' := by
      rintro y hy x' rfl; exact hok c hc x' hy
    have hstrict : ∀ y ∈ c.neg ∪ c.pos, y ≠ .a x → rkK lk y < rkK lk (.a x) := fun y hy hne =>
      lt_of_le_of_ne (hmax y hy) (fun h => hne (rkK_inj hord (hokS y hy) (hokS _ hm) h))
    refine ⟨x, hon, ⟨mem_mlitsK.2 (Or.inl ⟨rfl, hmpos⟩), fun l hl => ?_⟩, hstrict⟩
    rcases l with ⟨b, y⟩
    rcases mem_mlitsK.1 hl with ⟨hb, hy⟩ | ⟨hb, hy⟩ <;> simp only at hb hy <;> subst hb
    · exact hmax y (Finset.mem_union_right _ hy)
    · rcases y with z | ⟨a, a'⟩
      · exact absurd hy (hnp c hc z)
      · have h1 : tr a ≤ levA tr x := by
          have := hlev' _ (Finset.mem_union_left _ hy)
          have := onS_lev (tr := tr) hon
          simp only [levK] at *; omega
        exact le_of_lt (hord.ep false true a a' x (hok c hc x hm) h1)
  -- the productive equation of a reducible term at or below `s`
  have hPE : ∀ w, tr w ≤ k → nf' w ≠ w → ∃ c₀ ∈ S, ∃ t₀, MaxK lk c₀ (true, .e w t₀) ∧
      tr t₀ < tr w ∧ nf' t₀ = nf' w ∧ (∀ y ∈ c₀.neg, valK nf' J' y) ∧
      ∀ y ∈ c₀.pos, y ≠ .e w t₀ → ¬ valK nf' J' y := by
    intro w hw hred
    rcases lt_or_eq_of_le hw with hwk | hwk
    · have hred' : nf w ≠ w := by rw [← hag' w hwk]; exact hred
      obtain ⟨c₀, hc₀, t₀, hM₀, ht₀, hnf₀, hneg₀, hpos₀⟩ := hinv.prod w hwk hred'
      have hb := maxK_e_bounds hord (hok c₀ hc₀) hM₀
      have hlowc : ∀ y ∈ c₀.neg ∪ c₀.pos, LowK tr k y := by
        intro y hy
        rcases y with x | ⟨a, b⟩
        · exact lt_of_lt_of_le ((hb _ hy).1 x rfl) (le_of_lt hwk)
        · have h1 := (hb _ hy).2
          have h2 := hor c₀ hc₀ a b hy
          simp only [levK] at h1
          exact ⟨by omega, by omega⟩
      refine ⟨c₀, hc₀, t₀, hM₀, ht₀, ?_, fun y hy => (V1 y (hlowc y (Finset.mem_union_left _ hy))).2
        (hneg₀ y hy), fun y hy hne => ?_⟩
      · rw [hag' t₀ (by omega), hag' w hwk]; exact hnf₀
      · rw [V1 y (hlowc y (Finset.mem_union_right _ hy))]; exact hpos₀ y hy hne
    · obtain ⟨c₀', hc₀', t₀, hM₀', ht₀, -, hneg₀, hpos₀⟩ := hprod w hwk hred
      obtain ⟨c₀, hc₀, hpl₀, rfl⟩ := mem_flatSetK.1 hc₀'
      have hM₀ := isMax_flatK hord (hok c₀ hc₀) (hnp c₀ hc₀) hpl₀ hwk hM₀'
      have he₀ : KA.e w t₀ ∈ c₀.pos := ((mem_mlitsK.1 hM₀.1).resolve_right (by simp)).2
      refine ⟨c₀, hc₀, t₀, hM₀, hor c₀ hc₀ w t₀ (Finset.mem_union_right _ he₀), ht₀,
        fun y hy => ?_, fun y hy hne => ?_⟩
      · rcases y with x | ⟨a, b⟩
        · exact absurd hy (hnp c₀ hc₀ x)
        · exact hneg₀ (a, b) (mem_eqsK.2 hy)
      · rcases y with x | ⟨a, b⟩
        · have := hpl₀ x hy
          rw [V1 (.a x) this.1]; exact this.2
        · exact hpos₀ (a, b) (mem_eqsK.2 hy) (fun h => hne (by
            rw [show a = w from congrArg Prod.fst h, show b = t₀ from congrArg Prod.snd h]))
  -- every clause up to `s`: induction on the ranks of its atoms over `s`
  let mK : KC F Con Rol Ind → ℕ := fun c => ∑ y ∈ c.pos.filter (OvK s), (rkK lk y + 1)
  have hM : ∀ n, ∀ c ∈ S, (∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1) → mK c ≤ n →
      c.sat (valK nf' J') := by
    intro n
    induction n with
    | zero =>
      intro c hc hlev hm
      refine hA c hc hlev (fun x hx hon => ?_)
      have : 0 < mK c := Finset.sum_pos (fun _ _ => Nat.succ_pos _)
        ⟨_, Finset.mem_filter.2 ⟨hx, x, rfl, hon⟩⟩
      omega
    | succ n ih =>
      intro c hc hlev hm
      by_cases hex : ∃ x, KA.a x ∈ c.pos ∧ OnS s x
      swap
      · push Not at hex; exact hA c hc hlev hex
      obtain ⟨x₁, hx₁, hon₁⟩ := hex
      obtain ⟨x, hon, hMx, hstrict⟩ := hmaxS c hc hlev x₁ hx₁ hon₁
      have hxpos : KA.a x ∈ c.pos := ((mem_mlitsK.1 hMx.1).resolve_right (by simp)).2
      have hokx := hok c hc x (Finset.mem_union_right _ hxpos)
      intro hneg
      by_contra hpos
      push Not at hpos
      have hfalse := hpos _ hxpos
      by_cases hn : nfA nf' x = x
      · -- normal: `c` produces `x`
        apply hfalse
        rw [VO x hokx hon, hIt, IcG_prod _ _ _ _ _ ⟨x, rfl, hon⟩
          (by show ¬ rkK lk (.a (nfA nf' x)) < rkK lk (.a x); rw [hn]; exact lt_irrefl _), ← hIt]
        refine ⟨c, hc, ⟨hxpos, fun h => hnp c hc x h, fun y hy hne =>
          hstrict y (Finset.mem_union.2 (mem_lits.1 hy)) hne⟩, fun y hy => ?_, fun y hy hne => ?_⟩
        · exact (itv c hc hlev y (Finset.mem_union_left _ hy)).2 (hneg y hy)
        · rw [itv c hc hlev y (Finset.mem_union_right _ hy)]; exact hpos y hy
      · -- a reducible argument `w`: Eq of its productive equation
        obtain ⟨w, honw, hw⟩ := exists_red hn
        have hwk : tr w ≤ k := by
          have := onS_lev (tr := tr) honw
          have := hlev _ (Finset.mem_union_right _ hxpos)
          simp only [levK] at this; omega
        obtain ⟨c₀, hc₀, t₀, hM₀, ht₀, hnf₀, hneg₀, hpos₀⟩ := hPE w hwk hw
        have hb₀ := maxK_e_bounds hord (hok c₀ hc₀) hM₀
        obtain ⟨d, hd, hdn, hdp⟩ := hcl.supR c₀ hc₀ c hc w t₀ x hM₀ hMx honw
        have hdl : ∀ y ∈ d.neg ∪ d.pos, levK tr y < k + 1 := by
          intro y hy
          rcases Finset.mem_union.1 hy with h | h
          · rcases Finset.mem_union.1 (hdn h) with h' | h'
            · have := (hb₀ y (Finset.mem_union_left _ h')).2; omega
            · exact hlev y (Finset.mem_union_left _ h')
          · rcases Finset.mem_union.1 (hdp h) with h' | h'
            · have := (hb₀ y (Finset.mem_union_right _ (Finset.mem_erase.1 h').2)).2; omega
            · rcases Finset.mem_insert.1 h' with h'' | h''
              · subst h''
                have := levA_rwG ht₀ x
                have := hlev _ (Finset.mem_union_right _ hxpos)
                simp only [levK] at *; omega
              · exact hlev y (Finset.mem_union_right _ (Finset.mem_erase.1 h'').2)
        have hrk : rkK lk (.a (rwG w t₀ x)) < rkK lk (.a x) :=
          hord.mono x _ hokx (gaok_below hlow hokx (below_rwG ht₀ x)) (below_rwG ht₀ x)
            (rwG_ne (fun h => by rw [h] at ht₀; exact lt_irrefl _ ht₀) honw)
        have hdm : mK d ≤ n := by
          have hsub : d.pos.filter (OvK s) ⊆
              insert (.a (rwG w t₀ x)) ((c.pos.filter (OvK s)).erase (.a x)) := by
            intro y hy
            obtain ⟨hy, hO⟩ := Finset.mem_filter.1 hy
            rcases Finset.mem_union.1 (hdp hy) with h' | h'
            · exfalso
              obtain ⟨x', rfl, hon'⟩ := hO
              have h1 := (hb₀ _ (Finset.mem_union_right _ (Finset.mem_erase.1 h').2)).1 x' rfl
              have h2 := onS_lev (tr := tr) hon'
              omega
            · rcases Finset.mem_insert.1 h' with h'' | h''
              · exact Finset.mem_insert.2 (Or.inl h'')
              · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h''
                exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hmem, hO⟩⟩)
          have h1 : mK d ≤ ∑ y ∈ insert (.a (rwG w t₀ x)) ((c.pos.filter (OvK s)).erase (.a x)),
              (rkK lk y + 1) := Finset.sum_le_sum_of_subset hsub
          have h2 : ∑ y ∈ insert (.a (rwG w t₀ x)) ((c.pos.filter (OvK s)).erase (.a x)),
              (rkK lk y + 1) ≤ (rkK lk (.a (rwG w t₀ x)) + 1) +
                ∑ y ∈ (c.pos.filter (OvK s)).erase (.a x), (rkK lk y + 1) := by
            by_cases hmem : (.a (rwG w t₀ x) : KA F Con Rol Ind) ∈ (c.pos.filter (OvK s)).erase (.a x)
            · rw [Finset.insert_eq_of_mem hmem]; omega
            · rw [Finset.sum_insert hmem]
          have h3 := Finset.add_sum_erase (c.pos.filter (OvK s)) (fun y => rkK lk y + 1)
            (Finset.mem_filter.2 ⟨hxpos, x, rfl, hon⟩)
          simp only at h2 h3
          have h4 : mK c = rkK lk (.a x) + 1 +
              ∑ y ∈ (c.pos.filter (OvK s)).erase (.a x), (rkK lk y + 1) := h3.symm
          omega
        obtain ⟨y, hy, hyt⟩ := ih d hd hdl hdm (fun y hy => by
          rcases Finset.mem_union.1 (hdn hy) with h | h
          · exact hneg₀ y h
          · exact hneg y h)
        rcases Finset.mem_union.1 (hdp hy) with h | h
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
          exact hpos₀ y hmem hne hyt
        · rcases Finset.mem_insert.1 h with h' | h'
          · subst h'
            apply hfalse
            show J' (nfA nf' x)
            have : J' (nfA nf' (rwG w t₀ x)) := hyt
            rwa [nfA_rwG hnf₀] at this
          · exact hpos y (Finset.mem_erase.1 h').2 hyt
  refine ⟨nf', J', ⟨fun u hu => ?_, hI'.idem, hI'.dec, fun c hc hlev => hM _ c hc hlev le_rfl,
    fun x hx hx1 hx2 hx3 => ?_, fun w hw hred => ?_⟩⟩
  · rw [hag u (by omega)]; exact hinv.above u (by omega)
  · by_cases hon : OnS s x
    · have h4 : It (.a x) := by simpa [hJ', hon] using hx3
      rw [hIt, IcG_prod _ _ _ _ _ ⟨x, rfl, hon⟩
        (by show ¬ rkK lk (.a (nfA nf' x)) < rkK lk (.a x); rw [hx2]; exact lt_irrefl _), ← hIt] at h4
      obtain ⟨c, hc, hsm, hn, hp⟩ := h4
      have hle := smax_bounds hord (hok c hc) hx hsm
      have hlev : ∀ y ∈ c.neg ∪ c.pos, levK tr y < k + 1 := fun y hy => by
        have := hle y hy; omega
      refine ⟨c, hc, hsm, fun y hy => ?_, fun y hy hne => ?_⟩
      · exact (itv c hc hlev y (Finset.mem_union_left _ hy)).1 (hn y hy)
      · rw [← itv c hc hlev y (Finset.mem_union_right _ hy)]; exact hp y hy hne
    · have hxk : levA tr x < k := by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hx1) with h | h
        · exact h
        · exact absurd (onS_of_lev hinj (h.trans hs.symm)) hon
      have hnfx : nfA nf x = x := by rw [← nfA_agree hag' hxk]; exact hx2
      have hJx : J x := (hJ'low x hxk).1 hx3
      obtain ⟨c, hc, hsm, hn, hp⟩ := hinv.supp x hx hxk hnfx hJx
      have hle := smax_bounds hord (hok c hc) hx hsm
      have hlowc : ∀ y ∈ c.neg ∪ c.pos, LowK tr k y := by
        intro y hy
        have h1 := hle y hy
        rcases y with z | ⟨a, b⟩
        · exact lt_of_le_of_lt h1 hxk
        · have h2 := hor c hc a b hy
          simp only [levK] at h1
          exact ⟨by omega, by omega⟩
      refine ⟨c, hc, hsm, fun y hy => (V1 y (hlowc y (Finset.mem_union_left _ hy))).2 (hn y hy),
        fun y hy hne => ?_⟩
      rw [V1 y (hlowc y (Finset.mem_union_right _ hy))]; exact hp y hy hne
  · exact hPE w (Nat.lt_succ_iff.1 hw) hred

end Step

/-! ## The model -/

theorem invN_zero {S : Finset (KC F Con Rol Ind)} (hbot : PClause.bot ∉ S) (J₀ : GA F Con Rol Ind → Prop) :
    InvN tr lk S 0 id J₀ := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => le_rfl, fun c hc hlow => ?_,
    fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exfalso
  have hn : c.neg = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
    absurd (hlow a (Finset.mem_union_left _ ha)) (Nat.not_lt_zero _))
  have hp : c.pos = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha =>
    absurd (hlow a (Finset.mem_union_right _ ha)) (Nat.not_lt_zero _))
  have : c = PClause.bot := by cases c; simp_all [PClause.bot]
  exact hbot (this ▸ hc)

/-- **The ground context's candidate model with merged individuals.**  A set
of KM ground clauses closed under KM's Eq rules (Eq into equations,
inequations and atoms at either end, Factor) modulo subsumption, with
atoms of the ground context, no atom in a body, oriented equations and no
empty clause, has a normal-form map `nf` and a valuation `J` (on atoms over
normal forms) such that every clause holds, every true atom over normal
forms has a productive clause, and every reducible term has a productive
equation. -/
theorem model_n [Fintype F] [Fintype Ind] {S : Finset (KC F Con Rol Ind)} (hord : OrdK tr lk)
    (hlow : IndLow tr) (hok : ∀ c ∈ S, ∀ x, KA.a x ∈ c.neg ∪ c.pos → GAOK x)
    (hnp : ∀ c ∈ S, ∀ x, KA.a x ∉ c.neg)
    (hor : ∀ c ∈ S, ∀ a b, KA.e a b ∈ c.neg ∪ c.pos → tr b < tr a) (hcl : KClosedN tr lk S)
    (hbot : PClause.bot ∉ S) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ c ∈ S, c.sat (valK nf J)) ∧
      (∀ x, GAOK x → nfA nf x = x → J x → SuppN lk S nf J x) ∧
      (∀ w, nf w ≠ w → ProdE tr lk S nf J w) := by
  have key : ∀ n, ∃ nf J, InvN tr lk S n nf J := by
    intro n
    induction n with
    | zero => exact ⟨id, fun _ => False, invN_zero hbot _⟩
    | succ n ih =>
      obtain ⟨nf, J, h⟩ := ih
      exact stepN hord hlow hok hnp hor hcl h
  obtain ⟨nf, J, h⟩ := key (Finset.univ.sup tr + 1)
  have hbig : ∀ u, tr u < Finset.univ.sup tr + 1 := fun u => by
    have := Finset.le_sup (f := tr) (Finset.mem_univ u); omega
  refine ⟨nf, J, h.idem, h.dec, fun c hc => h.sat c hc (fun y _ => ?_),
    fun x hx h2 h3 => h.supp x hx ?_ h2 h3, fun w hw => h.prod w (hbig w) hw⟩
  · rcases y with x | ⟨a, _⟩
    · rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
      · exact hbig t
      · simp only [levK, levA]; have := hbig u; have := hbig v; omega
    · exact hbig a
  · rcases x with ⟨B, t⟩ | ⟨R, u, v⟩
    · exact hbig t
    · simp only [levA]; have := hbig u; have := hbig v; omega

end ContextCalculus.CBAlg.GroundEqN
