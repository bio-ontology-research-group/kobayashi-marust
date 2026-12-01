import ContextCalculus.CBAlg.GroundEqN
import ContextCalculus.CBAlg.GroundEqC

/-!
# H5 (d): KM's order and KM's ground state for the merged model

`GroundEqN.model_n` asks for a rank `lk` on KM's atoms with `OrdK`.  KM's
run (`GroundEqRun.KSetup`) ranks its atoms through the canonical encoding
(`GroundEqC.canonC`, `IsMaxKC`).  This file

* defines that rank, `lkC tr lr`, and shows **`ordK_lkC`**: it meets `OrdK`
  when `lr` meets `EqPred.OrdOK`, individuals lie below Skolem terms, and the
  symbols of role atoms are ordered by their individual at a fixed term
  (`SymMono`: replacing the individual inside a role symbol by a smaller
  one lowers the rank; this is the only new condition on the order);
* reads KM's closure as `KClosedN` (**`kclosedN_of`**, definitional);
* **`km_model_n`**: KM's closed ground state, with the shape of the ground
  context **without** the no-merge condition (`KShapeN`), has the candidate
  model of `model_n`.
-/

namespace ContextCalculus.CBAlg.GroundEqNK

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqC GroundEqN

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

variable (tr : GT F Ind → ℕ) (lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ)

/-- KM's rank on its atoms, read through the canonical encoding. -/
def lkC : Bool × KA F Con Rol Ind → ℕ := fun l => lr (l.1, canonC tr l.2)

/-- The symbols of role atoms over one term are ordered by their individual
(any kind, same role). -/
def SymMono : Prop :=
  ∀ (u : GT F Ind) (R : Rol) (o o' : Ind) (q q' : GP Con Rol Ind),
    (q = .out R o ∨ q = .inn R o) → (q' = .out R o' ∨ q' = .inn R o') →
    tr (.i o') < tr (.i o) → lr (true, .p q' u) < lr (true, .p q u)

/-- The shape of KM's ground state without the no-merge condition. -/
structure KShapeN (KS : Finset (KC F Con Rol Ind)) : Prop where
  ok : ∀ c ∈ KS, ∀ x, (KA.a x ∈ c.neg ∪ c.pos) → GAOK x
  nopred : ∀ c ∈ KS, ∀ x, KA.a x ∉ c.neg
  orient : ∀ c ∈ KS, ∀ s t, KA.e s t ∈ c.neg ∪ c.pos → tr t < tr s
  nobot : PClause.bot ∉ KS

variable {tr lr}

theorem KShape.toN {KS : Finset (KC F Con Rol Ind)} (h : KShape tr KS) : KShapeN tr KS :=
  ⟨h.ok, h.nopred, h.orient, h.nobot⟩

/-- The canonical encoding of an atom sits at its level. -/
theorem encC_term (hlow : IndLow tr) (x : GA F Con Rol Ind) (hx : GAOK x) :
    ∃ q u, encC tr x = .p q u ∧ tr u = levA tr x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · exact ⟨_, _, rfl, rfl⟩
  · rcases u with o | ⟨k, o⟩ <;> rcases v with o' | ⟨k', o'⟩
    · simp only [encC, encA, cnG, levA]
      split_ifs with h
      · exact ⟨_, _, rfl, by dsimp only; omega⟩
      · exact ⟨_, _, rfl, by dsimp only; omega⟩
    · have := hlow o k' o'
      simp only [encC, encA, cnG_skolem, levA]
      exact ⟨_, _, rfl, by omega⟩
    · have := hlow o' k o
      simp only [encC, encA, cnG_skolem, levA]
      exact ⟨_, _, rfl, by omega⟩
    · exact hx.elim

include lr in
theorem ind_le (hlow : IndLow tr) {o : Ind} {t : GT F Ind} (h : tr t ≤ tr (.i o)) :
    ∃ o', t = .i o' := ind_of_le hlow h

/-- **KM's order through the canonical encoding meets `OrdK`.** -/
theorem ordK_lkC (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr) :
    OrdK tr (lkC (Con := Con) (Rol := Rol) tr lr) := by
  have hinj := hord.flat.tinj
  refine ⟨hord.flat, fun b b' x y hx hy h => ?_, fun b b' a c x hx h => ?_,
    fun b b' a c x hx h => ?_, fun b b' x y hx hy h => ?_, fun x y hx hy hb hne => ?_⟩
  · have h' : canonC tr (.a x) = canonC tr (.a y) := by
      obtain ⟨q, u, hq, -⟩ := encC_term hlow x hx
      obtain ⟨q', u', hq', -⟩ := encC_term hlow y hy
      simp only [lkC, canonC, hq, hq'] at h ⊢
      obtain ⟨rfl, rfl⟩ := hord.pinj _ _ _ _ _ _ h
      rfl
    have := canonC_inj (x := .a x) (y := .a y) hx hy h'
    cases this; rfl
  · obtain ⟨q, u, hq, hu⟩ := encC_term hlow x hx
    simp only [lkC, canonC, hq]
    exact hord.ep _ _ _ _ _ _ (by omega)
  · obtain ⟨q, u, hq, hu⟩ := encC_term hlow x hx
    simp only [lkC, canonC, hq]
    exact hord.pe _ _ _ _ _ _ (by omega)
  · obtain ⟨q, u, hq, hu⟩ := encC_term hlow x hx
    obtain ⟨q', u', hq', hu'⟩ := encC_term hlow y hy
    simp only [lkC, canonC, hq, hq']
    exact hord.pp _ _ _ _ _ _ (by omega)
  · -- monotone
    have hle : levA tr y ≤ levA tr x := by
      rcases x with ⟨B, t⟩ | ⟨R, u, v⟩ <;> rcases y with ⟨B', t'⟩ | ⟨R', u', v'⟩
      · exact hb.2
      · exact hb.elim
      · exact hb.elim
      · obtain ⟨-, h1, h2⟩ := hb; simp only [levA]; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨q, u, hq, hu⟩ := encC_term hlow x hx
      obtain ⟨q', u', hq', hu'⟩ := encC_term hlow y hy
      simp only [lkC, canonC, hq, hq']
      exact hord.pp _ _ _ _ _ _ (by omega)
    rcases x with ⟨B, t⟩ | ⟨R, u, v⟩ <;> rcases y with ⟨B', t'⟩ | ⟨R', u', v'⟩
    · obtain ⟨rfl, -⟩ := hb
      simp only [levA] at heq
      exact absurd (by rw [hinj heq]) hne
    · exact hb.elim
    · exact hb.elim
    obtain ⟨rfl, h1, h2⟩ := hb
    simp only [levA] at heq
    rcases u with o₁ | ⟨k, o₁⟩ <;> rcases v with o₂ | ⟨k', o₂⟩
    · obtain ⟨a₁, rfl⟩ := ind_of_le hlow h1
      obtain ⟨a₂, rfl⟩ := ind_of_le hlow h2
      simp only [lkC, canonC, encC, encA, cnG]
      have hne' : a₁ ≠ o₁ ∨ a₂ ≠ o₂ := by
        by_contra hc; push Not at hc; obtain ⟨rfl, rfl⟩ := hc; exact hne rfl
      by_cases hx' : tr (GT.i o₂ : GT F Ind) < tr (GT.i o₁) <;>
        by_cases hy' : tr (GT.i a₂ : GT F Ind) < tr (GT.i a₁) <;>
        simp only [hx', hy', if_true, if_false]
      · have e1 : tr (.i a₁) = tr (GT.i o₁ : GT F Ind) := by omega
        obtain rfl : a₁ = o₁ := GT.i.inj (hinj e1)
        have : a₂ ≠ o₂ := hne'.resolve_left (fun h => h rfl)
        exact hsym _ _ _ _ _ _ (Or.inr rfl) (Or.inr rfl)
          (lt_of_le_of_ne h2 (fun h => this (GT.i.inj (hinj h))))
      · omega
      · have e1 : tr (.i a₁) = tr (GT.i o₂ : GT F Ind) := by omega
        have e2 : tr (GT.i o₁ : GT F Ind) = tr (GT.i o₂ : GT F Ind) := by omega
        obtain rfl : a₁ = o₂ := GT.i.inj (hinj e1)
        obtain rfl : o₁ = a₁ := GT.i.inj (hinj e2)
        exact hsym _ _ _ _ _ _ (Or.inl rfl) (Or.inr rfl) (by omega)
      · have e2 : tr (.i a₂) = tr (GT.i o₂ : GT F Ind) := by omega
        obtain rfl : a₂ = o₂ := GT.i.inj (hinj e2)
        have : a₁ ≠ o₁ := hne'.resolve_right (fun h => h rfl)
        exact hsym _ _ _ _ _ _ (Or.inl rfl) (Or.inl rfl)
          (lt_of_le_of_ne h1 (fun h => this (GT.i.inj (hinj h))))
    · obtain ⟨a₁, rfl⟩ := ind_of_le hlow h1
      have hl1 := hlow a₁ k' o₂
      have hl2 := hlow o₁ k' o₂
      have e : tr v' = tr (GT.f k' o₂ : GT F Ind) := by omega
      obtain rfl := hinj e
      have : a₁ ≠ o₁ := fun h => hne (by rw [h])
      simp only [lkC, canonC, encC, encA, cnG_skolem]
      exact hsym _ _ _ _ _ _ (Or.inl rfl) (Or.inl rfl)
        (lt_of_le_of_ne h1 (fun h => this (GT.i.inj (hinj h))))
    · obtain ⟨a₂, rfl⟩ := ind_of_le hlow h2
      have hl1 := hlow a₂ k o₁
      have hl2 := hlow o₂ k o₁
      have e : tr u' = tr (GT.f k o₁ : GT F Ind) := by omega
      obtain rfl := hinj e
      have : a₂ ≠ o₂ := fun h => hne (by rw [h])
      simp only [lkC, canonC, encC, encA, cnG_skolem]
      exact hsym _ _ _ _ _ _ (Or.inr rfl) (Or.inr rfl)
        (lt_of_le_of_ne h2 (fun h => this (GT.i.inj (hinj h))))
    · exact hx.elim

/-- KM's closure is `KClosedN` for `lkC` (the same statement). -/
theorem kclosedN_of {KS : Finset (KC F Con Rol Ind)} (h : KClosedC tr lr KS) :
    KClosedN tr (lkC tr lr) KS :=
  ⟨h.supP, h.supN, h.fact, h.supR⟩

/-- **KM's closed ground state has the candidate model with merged
individuals**: no hypothesis on merges between individuals. -/
theorem km_model_n [Fintype F] [Fintype Ind] {KS : Finset (KC F Con Rol Ind)}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hK : KClosedC tr lr KS) (hsh : KShapeN tr KS) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ c ∈ KS, c.sat (valK nf J)) ∧
      (∀ x, GAOK x → nfA nf x = x → J x → SuppN (lkC tr lr) KS nf J x) ∧
      (∀ w, nf w ≠ w → ProdE tr (lkC tr lr) KS nf J w) :=
  model_n (ordK_lkC hord hlow hsym) hlow hsh.ok hsh.nopred hsh.orient (kclosedN_of hK) hsh.nobot

end ContextCalculus.CBAlg.GroundEqNK
