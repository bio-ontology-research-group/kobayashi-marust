import ContextCalculus.CBAlg.Procedure

/-!
# The CB algorithm with equality: atoms, semantics, rule soundness, termination

Step 2 of `docs/CB-ALGORITHM-PROOF.md`.  KM's engine handles number
restrictions and functional roles with equality literals (calc.rs `Lit::Eq`,
`Lit::Ineq`) and the rules Eq (paramodulation, engine.rs `eq_from_pred`,
`eq_from_equation`, `build_eq`), Factor (`factor_with_evidence`) and Ineq
(`filter_head`: a head literal `t ≉ t` is dropped).

In the Self-free, nominal-free fragment an equality literal of a context
clause relates two *neighbour* terms (`y` and the `f_i(x)`): the ontology
clauses of `≤ n R.C` have heads `z_j ≈ z_k` over neighbour variables, those of
`≥ n R.C` heads `f_i(x) ≉ f_j(x)`, and a neighbour variable is never
instantiated with `x` (no atom `R(x,x)`).  So equality atoms here are pairs of
neighbour terms (`EA.e`).  A context clause is a `PClause (EA …)`: its
negative part holds the body (predicate atoms) and the head inequalities, its
positive part the head predicates and equalities.

This file proves

* `holdsE_rwA`: rewriting with a true equation preserves the truth of every atom;
* soundness of Eq into positive and negative literals (`supPos_sat`,
  `supNeg_sat`), Factor (`factor_sat`), Ineq (`ineq_sat`) and Hyper with
  equality heads (`hyperE_valid`), lifted to validity (`supPos_valid`, …);
* `iterate_fixed`: an inflationary round on finitely many contexts and a
  finite clause space reaches a fixed point within
  (contexts) × (clauses) rounds, which gives termination of any saturation
  with these rules (`EA` is finite when the signature is).

Completeness with equality is *not* proved here; section 4.10 of the proof
document explains why the published argument does not apply to the engine's
literal order.
-/

namespace ContextCalculus.CBAlg

open ContextCalculus.PropRes

variable {F Con Rol : Type}

/-- Atoms of context clauses with equality: predicate atoms and equalities
between neighbour terms. -/
inductive EA (F Con Rol : Type) where
  | p : LA F Con Rol → EA F Con Rol
  | e : NT F → NT F → EA F Con Rol
deriving DecidableEq

instance [Fintype F] [Fintype Con] [Fintype Rol] : Fintype (EA F Con Rol) := by
  classical
  exact Fintype.ofEquiv (LA F Con Rol ⊕ (NT F × NT F))
    { toFun := fun x => match x with
        | .inl a => .p a
        | .inr (s, t) => .e s t
      invFun := fun x => match x with
        | .p a => .inl a
        | .e s t => .inr (s, t)
      left_inv := fun x => by rcases x with a | ⟨s, t⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

section Sem

variable {D : Type} (I : Interp F Con Rol D)

/-- Value of an atom with equality when `y` denotes `p` and `x` denotes `d`. -/
def holdsE (p d : D) : EA F Con Rol → Prop
  | .p a => holdsL I p d a
  | .e s t => evalN I p d s = evalN I p d t

end Sem

variable [DecidableEq F]

/-! ## Rewriting -/

/-- Replace the neighbour term `s` by `t`. -/
def rwT (s t : NT F) (n : NT F) : NT F := if n = s then t else n

/-- Replace `s` by `t` in an atom (calc.rs `Lit::rewrite`; atoms over
neighbour terms have one rewrite position, and in an equation the engine
rewrites the larger side, which is the only one that can equal `s`). -/
def rwA (s t : NT F) : EA F Con Rol → EA F Con Rol
  | .p (.cx B) => .p (.cx B)
  | .p (.cn B n) => .p (.cn B (rwT s t n))
  | .p (.out R n) => .p (.out R (rwT s t n))
  | .p (.inn R n) => .p (.inn R (rwT s t n))
  | .e a b => .e (rwT s t a) (rwT s t b)

section Sem

variable {D : Type} (I : Interp F Con Rol D)

theorem evalN_rwT {p d : D} {s t : NT F} (h : evalN I p d s = evalN I p d t) (n : NT F) :
    evalN I p d (rwT s t n) = evalN I p d n := by
  unfold rwT
  split_ifs with hn
  · rw [hn, h]
  · rfl

/-- Rewriting with a true equation preserves truth. -/
theorem holdsE_rwA {p d : D} {s t : NT F} (h : evalN I p d s = evalN I p d t)
    (a : EA F Con Rol) : holdsE I p d (rwA s t a) ↔ holdsE I p d a := by
  rcases a with (B | ⟨B, n⟩ | ⟨R, n⟩ | ⟨R, n⟩) | ⟨a, b⟩
  · exact Iff.rfl
  · simp only [rwA, holdsE, holdsL, evalN_rwT I h]
  · simp only [rwA, holdsE, holdsL, evalN_rwT I h]
  · simp only [rwA, holdsE, holdsL, evalN_rwT I h]
  · simp only [rwA, holdsE, evalN_rwT I h]

end Sem

/-! ## The equality rules -/

variable [DecidableEq Con] [DecidableEq Rol]

/-- Eq into a head literal: `c₁` has the head equation `s ≈ t`, `c₂` the head
literal `L` (engine.rs `build_eq` with a predicate or equation target). -/
def supPos (s t : NT F) (c₁ c₂ : PClause (EA F Con Rol)) (L : EA F Con Rol) :
    PClause (EA F Con Rol) :=
  ⟨c₁.neg ∪ c₂.neg, c₁.pos.erase (.e s t) ∪ insert (rwA s t L) (c₂.pos.erase L)⟩

/-- Eq into a head inequality `L` of `c₂` (stored in the negative part). -/
def supNeg (s t : NT F) (c₁ c₂ : PClause (EA F Con Rol)) (L : EA F Con Rol) :
    PClause (EA F Con Rol) :=
  ⟨c₁.neg ∪ insert (rwA s t L) (c₂.neg.erase L), c₁.pos.erase (.e s t) ∪ c₂.pos⟩

/-- Factor: from `Γ → Δ ∨ s ≈ t ∨ s ≈ t'` derive `Γ → Δ ∨ t ≉ t' ∨ s ≈ t'`
(engine.rs `factor_with_evidence`). -/
def factorC (s t t' : NT F) (c : PClause (EA F Con Rol)) : PClause (EA F Con Rol) :=
  ⟨insert (.e t t') c.neg, c.pos.erase (.e s t)⟩

/-- Ineq: drop a head inequality `t ≉ t` (engine.rs `filter_head`). -/
def ineqC (t : NT F) (c : PClause (EA F Con Rol)) : PClause (EA F Con Rol) :=
  ⟨c.neg.erase (.e t t), c.pos⟩

section Sem

variable {D : Type} (I : Interp F Con Rol D)

theorem supPos_sat {p d : D} {s t : NT F} {c₁ c₂ : PClause (EA F Con Rol)} {L : EA F Con Rol}
    (hL : L ∈ c₂.pos) (h₁ : c₁.sat (holdsE I p d)) (h₂ : c₂.sat (holdsE I p d)) :
    (supPos s t c₁ c₂ L).sat (holdsE I p d) := by
  classical
  intro hneg
  obtain ⟨a, ha, hat⟩ := h₁ (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hae : a = .e s t
  · subst hae
    obtain ⟨b, hb, hbt⟩ := h₂ (fun b hb => hneg b (Finset.mem_union_right _ hb))
    by_cases hbL : b = L
    · subst hbL
      exact ⟨rwA s t b, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        (holdsE_rwA I hat b).2 hbt⟩
    · exact ⟨b, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbL, hb⟩)),
        hbt⟩
  · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hae, ha⟩), hat⟩

theorem supNeg_sat {p d : D} {s t : NT F} {c₁ c₂ : PClause (EA F Con Rol)} {L : EA F Con Rol}
    (hL : L ∈ c₂.neg) (h₁ : c₁.sat (holdsE I p d)) (h₂ : c₂.sat (holdsE I p d)) :
    (supNeg s t c₁ c₂ L).sat (holdsE I p d) := by
  classical
  intro hneg
  obtain ⟨a, ha, hat⟩ := h₁ (fun b hb => hneg b (Finset.mem_union_left _ hb))
  by_cases hae : a = .e s t
  · subst hae
    obtain ⟨b, hb, hbt⟩ := h₂ (fun b hb => by
      by_cases hbL : b = L
      · subst hbL
        exact (holdsE_rwA I hat b).1
          (hneg _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      · exact hneg b (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbL, hb⟩))))
    exact ⟨b, Finset.mem_union_right _ hb, hbt⟩
  · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hae, ha⟩), hat⟩

theorem factor_sat {p d : D} {s t t' : NT F} {c : PClause (EA F Con Rol)}
    (ht' : EA.e s t' ∈ c.pos) (hne : t ≠ t')
    (h : c.sat (holdsE I p d)) : (factorC s t t' c).sat (holdsE I p d) := by
  classical
  intro hneg
  obtain ⟨a, ha, hat⟩ := h (fun b hb => hneg b (Finset.mem_insert_of_mem hb))
  have htt : evalN I p d t = evalN I p d t' := hneg _ (Finset.mem_insert_self _ _)
  by_cases hae : a = .e s t
  · subst hae
    refine ⟨.e s t', Finset.mem_erase.2 ⟨fun h => hne (by cases h; rfl), ht'⟩, ?_⟩
    show evalN I p d s = evalN I p d t'
    exact (show evalN I p d s = evalN I p d t from hat).trans htt
  · exact ⟨a, Finset.mem_erase.2 ⟨hae, ha⟩, hat⟩

theorem ineq_sat {p d : D} {t : NT F} {c : PClause (EA F Con Rol)}
    (h : c.sat (holdsE I p d)) : (ineqC t c).sat (holdsE I p d) := by
  classical
  intro hneg
  apply h
  intro b hb
  by_cases hbt : b = .e t t
  · subst hbt; show evalN I p d t = evalN I p d t; rfl
  · exact hneg b (Finset.mem_erase.2 ⟨hbt, hb⟩)

end Sem

/-! ## Ontology clauses with equality and Hyper -/

/-- A normalised ontology clause with equality: body atoms, head atoms, head
equations and head inequations between non-central terms (neighbour
variables and Skolem terms).  `≤ n R.C` gives head equations over neighbour
variables, `≥ n R.C` head inequations over Skolem terms, functionality
`R(x,z₁) ∧ R(x,z₂) → z₁ ≈ z₂`. -/
structure OClauseE (F Con Rol : Type) where
  body : List (OA F Con Rol)
  head : List (OA F Con Rol)
  heq : List (OT F × OT F)
  hne : List (OT F × OT F)

section Sem

variable {D : Type} (I : Interp F Con Rol D)

/-- `I` is a model of the clause list `O` (equality is identity in `D`). -/
def ModelE (O : List (OClauseE F Con Rol)) : Prop :=
  ∀ oc ∈ O, ∀ (d : D) (e : ℕ → D), (∀ a ∈ oc.body, holdsO I d e a) →
    (∃ a ∈ oc.head, holdsO I d e a) ∨ (∃ q ∈ oc.heq, evalO I d e q.1 = evalO I d e q.2) ∨
      (∃ q ∈ oc.hne, evalO I d e q.1 ≠ evalO I d e q.2)

end Sem

/-- A context clause with equality is valid for the core `K`. -/
def ValidE (O : List (OClauseE F Con Rol)) (K : Finset (LA F Con Rol))
    (c : PClause (EA F Con Rol)) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), ModelE I O →
    ∀ p d : D, (∀ a ∈ K, holdsL I p d a) → c.sat (holdsE I p d)

/-- Instantiated equality literal. -/
def instE (σ : ℕ → NT F) (q : OT F × OT F) : EA F Con Rol := .e (instT σ q.1) (instT σ q.2)

/-- Hyper with an equality ontology clause: premises resolve the instantiated
body atoms; head inequations enter the negative part. -/
def hyperResE (σ : ℕ → NT F) (oc : OClauseE F Con Rol)
    (prem : LA F Con Rol → PClause (EA F Con Rol)) : PClause (EA F Con Rol) :=
  ⟨(oc.body.map (inst σ)).toFinset.biUnion (fun a => (prem a).neg) ∪
      (oc.hne.map (instE σ)).toFinset,
    (oc.body.map (inst σ)).toFinset.biUnion (fun a => (prem a).pos.erase (.p a)) ∪
      (oc.head.map (fun a => EA.p (inst σ a))).toFinset ∪ (oc.heq.map (instE σ)).toFinset⟩

section Sem

variable {D : Type} (I : Interp F Con Rol D)

omit [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] in
theorem evalO_inst (p d : D) (σ : ℕ → NT F) (t : OT F) :
    evalO I d (fun j => evalN I p d (σ j)) t = evalN I p d (instT σ t) := by
  cases t <;> rfl

omit [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] in
theorem holdsO_instE (p d : D) (σ : ℕ → NT F) (a : OA F Con Rol) :
    holdsO I d (fun j => evalN I p d (σ j)) a ↔ holdsL I p d (inst σ a) := by
  cases a with
  | cx _ => exact Iff.rfl
  | cn B t => cases t <;> rfl
  | out R t => cases t <;> rfl
  | inn R t => cases t <;> rfl

end Sem

variable {O : List (OClauseE F Con Rol)}

theorem hyperE_valid {K : Finset (LA F Con Rol)} {oc : OClauseE F Con Rol} (hoc : oc ∈ O)
    (σ : ℕ → NT F) (prem : LA F Con Rol → PClause (EA F Con Rol))
    (hprem : ∀ a ∈ (oc.body.map (inst σ)).toFinset, ValidE O K (prem a)) :
    ValidE O K (hyperResE σ oc prem) := by
  classical
  intro D I hm p d hK hbody
  by_cases hex : ∃ a ∈ (oc.body.map (inst σ)).toFinset, ∃ x ∈ (prem a).pos,
      x ≠ .p a ∧ holdsE I p d x
  · obtain ⟨a, ha, x, hx, hxa, hxt⟩ := hex
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨hxa, hx⟩⟩)), hxt⟩
  · push Not at hex
    have htrue : ∀ a ∈ (oc.body.map (inst σ)).toFinset, holdsL I p d a := by
      intro a ha
      obtain ⟨x, hx, hxt⟩ := hprem a ha D I hm p d hK (fun b hb =>
        hbody b (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, ha, hb⟩)))
      by_contra hna
      exact hex a ha x hx (by rintro rfl; exact hna hxt) hxt
    rcases hm oc hoc d (fun j => evalN I p d (σ j)) (fun b hb => by
      rw [holdsO_instE]
      exact htrue _ (by
        simp only [List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩)) with
      ⟨b, hb, hbt⟩ | ⟨q, hq, hqt⟩ | ⟨q, hq, hqt⟩
    · refine ⟨.p (inst σ b), Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
        (holdsO_instE I p d σ b).1 hbt⟩
      simp only [List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩
    · refine ⟨instE σ q, Finset.mem_union_right _ ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_map]; exact ⟨q, hq, rfl⟩
      · show evalN I p d (instT σ q.1) = evalN I p d (instT σ q.2)
        rw [← evalO_inst, ← evalO_inst]; exact hqt
    · exfalso
      apply hqt
      have := hbody (instE σ q) (Finset.mem_union_right _ (by
        simp only [List.mem_toFinset, List.mem_map]; exact ⟨q, hq, rfl⟩))
      change evalN I p d (instT σ q.1) = evalN I p d (instT σ q.2) at this
      rw [evalO_inst, evalO_inst]; exact this

/-! ## Validity of the equality rules -/

theorem supPos_valid {K : Finset (LA F Con Rol)} {s t : NT F} {c₁ c₂ : PClause (EA F Con Rol)}
    {L : EA F Con Rol} (hL : L ∈ c₂.pos) (h₁ : ValidE O K c₁) (h₂ : ValidE O K c₂) :
    ValidE O K (supPos s t c₁ c₂ L) := fun D I hm p d hK =>
  supPos_sat I hL (h₁ D I hm p d hK) (h₂ D I hm p d hK)

theorem supNeg_valid {K : Finset (LA F Con Rol)} {s t : NT F} {c₁ c₂ : PClause (EA F Con Rol)}
    {L : EA F Con Rol} (hL : L ∈ c₂.neg) (h₁ : ValidE O K c₁) (h₂ : ValidE O K c₂) :
    ValidE O K (supNeg s t c₁ c₂ L) := fun D I hm p d hK =>
  supNeg_sat I hL (h₁ D I hm p d hK) (h₂ D I hm p d hK)

theorem factor_valid {K : Finset (LA F Con Rol)} {s t t' : NT F} {c : PClause (EA F Con Rol)}
    (ht' : EA.e s t' ∈ c.pos) (hne : t ≠ t') (h : ValidE O K c) :
    ValidE O K (factorC s t t' c) := fun D I hm p d hK =>
  factor_sat I ht' hne (h D I hm p d hK)

theorem ineq_valid {K : Finset (LA F Con Rol)} {t : NT F} {c : PClause (EA F Con Rol)}
    (h : ValidE O K c) : ValidE O K (ineqC t c) := fun D I hm p d hK =>
  ineq_sat I (h D I hm p d hK)

/-! ## Termination of saturation over a finite clause space -/

section Term

variable {Ctx X : Type} [Fintype Ctx] [Fintype X] [DecidableEq X]

/-- Iterating an inflationary round on `Ctx → Finset X` from the empty state
reaches a fixed point within `card Ctx * card X` rounds. -/
theorem iterate_fixed (round : (Ctx → Finset X) → (Ctx → Finset X))
    (hinf : ∀ S v, S v ⊆ round S v) :
    round (round^[Fintype.card Ctx * Fintype.card X] (fun _ => ∅)) =
      round^[Fintype.card Ctx * Fintype.card X] (fun _ => ∅) := by
  classical
  let tot : (Ctx → Finset X) → ℕ := fun S => ∑ v, (S v).card
  have hle : ∀ S, tot S ≤ Fintype.card Ctx * Fintype.card X := by
    intro S
    calc tot S ≤ ∑ _v : Ctx, Fintype.card X :=
          Finset.sum_le_sum (fun v _ => Finset.card_le_univ _)
      _ = _ := by simp
  have hlt : ∀ S, round S ≠ S → tot S < tot (round S) := by
    intro S hne
    obtain ⟨v, hv⟩ : ∃ v, round S v ≠ S v := by
      by_contra h; push Not at h; exact hne (funext h)
    apply Finset.sum_lt_sum (fun w _ => Finset.card_le_card (hinf S w))
    exact ⟨v, Finset.mem_univ _, Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨hinf S v, fun h => hv h.symm⟩)⟩
  have hmono : ∀ n, n ≤ tot (round^[n] (fun _ => ∅)) ∨
      ∃ k ≤ n, round (round^[k] (fun _ => ∅)) = round^[k] (fun _ => ∅) := by
    intro n
    induction n with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ n ih =>
      rcases ih with h | ⟨k, hk, hfix⟩
      · by_cases hfix : round (round^[n] (fun _ => ∅)) = round^[n] (fun _ => ∅)
        · exact Or.inr ⟨n, Nat.le_succ n, hfix⟩
        · left
          rw [Function.iterate_succ_apply']
          exact lt_of_le_of_lt h (hlt _ hfix)
      · exact Or.inr ⟨k, Nat.le_succ_of_le hk, hfix⟩
  have hstable : ∀ k m, round (round^[k] (fun _ => ∅)) = round^[k] (fun _ => ∅) →
      round^[k + m] (fun _ => ∅) = round^[k] (fun _ => ∅) := by
    intro k m hfix
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  set N := Fintype.card Ctx * Fintype.card X
  by_contra hne
  rcases hmono N with h | ⟨k, hk, hfix⟩
  · have := hlt _ hne
    have := hle (round (round^[N] (fun _ => ∅)))
    omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    exact hne (by rw [hm, hstable k m hfix]; exact hfix)

end Term

end ContextCalculus.CBAlg
