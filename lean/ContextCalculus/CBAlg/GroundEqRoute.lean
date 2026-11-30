import ContextCalculus.CBAlg.ComposedXSC
import ContextCalculus.CBAlg.GroundEqRole

/-!
# H5 on the router: number restrictions with individuals

`GroundEqRun` proves KM's run with equality (`KSetup`, `ksat`) right at the
procedure level.  This file links it to a source ontology and to the router.

* Clause level (generic): `sumI_modelE` (the disjoint union of two models of
  guarded clauses with equality is a model), `entailsAE_sep` (with an ABox,
  `B ⊑ C` iff the clauses and facts are inconsistent or the clauses alone
  entail it), `consistentAE_map` (interning the symbols of clauses with
  equality and facts), `entailsE_of_fixed` (the query-context readout of
  `EqProc` on any fixed point of its round, not only on `saturateE`).
* Ranks: `gtrN`, `glrN` (a term-major rank on the ground terms and literals,
  individuals below Skolem terms), `glrN_ord` (`OrdOK`), `gtrN_inj`,
  `gtrN_low`: KM's ground order is realisable for every finite signature.
* The source's KM setup (`kmK`): the clauses `trQA` and facts `trAQ` with
  their symbols interned, the successor contexts run by `rustSetupE`, the
  successor of `(o, k)` chosen by the central strategy (`eStrat`).
  `kmK_wf`; **`eq_route_consistent_iff`**, **`eq_route_entails_iff`**: an
  ALCHI ontology with number restrictions (at-most included) and an ABox,
  without RBox, has the consistency and the subsumptions read off KM's
  saturated state (ground context for consistency; ground context or the
  query context of `A` for `A ⊑ B`).  Without role assertions there is no
  hypothesis on the run; with role assertions only that KM's final ground
  state merges no two individuals (`GroundEqRole.NoIndK`).
* The router (`routeXE`): every source of that fragment with a number
  restriction other than an at-least restriction (`EqOK`), which `ComposedI`
  sends to the ground run, goes to the new route `.eq`; every other source
  where `routeXSC` sends it.  **`km_composedXE_entails`**,
  **`km_composedXE_consistent`**.
-/

namespace ContextCalculus.CBAlg.GroundEqRoute

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal Ground

set_option linter.unusedSectionVars false

/-! ## The disjoint union of two models with equality -/

section Sum

variable {F Con Rol : Type} {D₁ D₂ : Type} (I₁ : Interp F Con Rol D₁) (I₂ : Interp F Con Rol D₂)

theorem evalO_sum_inl (x : D₁) (e : ℕ → D₁ ⊕ D₂) (e₁ : ℕ → D₁) (t : OT F)
    (ht : ∀ j, t = .z j → e j = .inl (e₁ j)) :
    evalO (sumI I₁ I₂) (.inl x) e t = .inl (evalO I₁ x e₁ t) := by
  cases t with
  | z j => exact ht j rfl
  | f i => rfl

theorem evalO_sum_inr (x : D₂) (e : ℕ → D₁ ⊕ D₂) (e₂ : ℕ → D₂) (t : OT F)
    (ht : ∀ j, t = .z j → e j = .inr (e₂ j)) :
    evalO (sumI I₁ I₂) (.inr x) e t = .inr (evalO I₂ x e₂ t) := by
  cases t with
  | z j => exact ht j rfl
  | f i => rfl

theorem holdsO_sum_inl (x : D₁) (e : ℕ → D₁ ⊕ D₂) (e₁ : ℕ → D₁) (a : OA F Con Rol)
    (ha : ∀ j, a.term? = some (.z j) → e j = .inl (e₁ j)) :
    holdsO (sumI I₁ I₂) (.inl x) e a ↔ holdsO I₁ x e₁ a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Iff.rfl
  · show (sumI I₁ I₂).conc B (evalO _ _ _ t) ↔ _
    rw [evalO_sum_inl I₁ I₂ x e e₁ t (fun j hj => ha j (by subst hj; rfl))]; rfl
  · show (sumI I₁ I₂).role R (.inl x) (evalO _ _ _ t) ↔ _
    rw [evalO_sum_inl I₁ I₂ x e e₁ t (fun j hj => ha j (by subst hj; rfl))]; rfl
  · show (sumI I₁ I₂).role R (evalO _ _ _ t) (.inl x) ↔ _
    rw [evalO_sum_inl I₁ I₂ x e e₁ t (fun j hj => ha j (by subst hj; rfl))]; rfl

theorem holdsO_sum_inr (x : D₂) (e : ℕ → D₁ ⊕ D₂) (e₂ : ℕ → D₂) (a : OA F Con Rol)
    (ha : ∀ j, a.term? = some (.z j) → e j = .inr (e₂ j)) :
    holdsO (sumI I₁ I₂) (.inr x) e a ↔ holdsO I₂ x e₂ a := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Iff.rfl
  · show (sumI I₁ I₂).conc B (evalO _ _ _ t) ↔ _
    rw [evalO_sum_inr I₁ I₂ x e e₂ t (fun j hj => ha j (by subst hj; rfl))]; rfl
  · show (sumI I₁ I₂).role R (.inr x) (evalO _ _ _ t) ↔ _
    rw [evalO_sum_inr I₁ I₂ x e e₂ t (fun j hj => ha j (by subst hj; rfl))]; rfl
  · show (sumI I₁ I₂).role R (evalO _ _ _ t) (.inr x) ↔ _
    rw [evalO_sum_inr I₁ I₂ x e e₂ t (fun j hj => ha j (by subst hj; rfl))]; rfl

variable {I₁ I₂}

/-- **Guarded clauses with equality hold in the disjoint union of two
models.** -/
theorem sumI_modelE {O : List (OClauseE F Con Rol)} (hg : ∀ oc ∈ O, GuardedE oc)
    (h₁ : ModelE I₁ O) (h₂ : ModelE I₂ O) : ModelE (sumI I₁ I₂) O := by
  classical
  intro oc hoc d e hbody
  obtain ⟨-, hgA, hgQ⟩ := hg oc hoc
  have side : ∀ j, (∃ g ∈ oc.body, g.guards j) →
      (∃ x y, d = .inl x ∧ e j = .inl y) ∨ (∃ x y, d = .inr x ∧ e j = .inr y) := by
    rintro j ⟨g, hgb, hgj⟩
    have hh := hbody g hgb
    rcases g with _ | _ | ⟨R, t⟩ | ⟨R, t⟩
    · exact hgj.elim
    · exact hgj.elim
    · cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        revert hh
        rcases d with x | x <;> rcases h : e k with y | y <;>
          simp [holdsO, evalO, sumI, h]
    · cases t with
      | f _ => exact hgj.elim
      | z k =>
        have hk : k = j := hgj
        subst hk
        revert hh
        rcases d with x | x <;> rcases h : e k with y | y <;>
          simp [holdsO, evalO, sumI, h]
  rcases d with x | x
  · let e₁ : ℕ → D₁ := fun j => match e j with
      | .inl y => y
      | .inr _ => x
    have hv : ∀ j, (∃ g ∈ oc.body, g.guards j) → e j = .inl (e₁ j) := by
      intro j hj
      rcases side j hj with ⟨x', y, -, hy⟩ | ⟨x', y, hx, -⟩
      · simp [e₁, hy]
      · cases hx
    have hrel : ∀ a ∈ oc.body ++ oc.head, (holdsO (sumI I₁ I₂) (.inl x) e a ↔ holdsO I₁ x e₁ a) :=
      fun a ha => holdsO_sum_inl I₁ I₂ x e e₁ a (fun j hj => hv j (hgA a ha j hj))
    have hq : ∀ p ∈ oc.heq ++ oc.hne, evalO (sumI I₁ I₂) (.inl x) e p.1 = .inl (evalO I₁ x e₁ p.1) ∧
        evalO (sumI I₁ I₂) (.inl x) e p.2 = .inl (evalO I₁ x e₁ p.2) := fun p hp =>
      ⟨evalO_sum_inl I₁ I₂ x e e₁ _ (fun j hj => hv j (hgQ p hp j (Or.inl hj))),
        evalO_sum_inl I₁ I₂ x e e₁ _ (fun j hj => hv j (hgQ p hp j (Or.inr hj)))⟩
    rcases h₁ oc hoc x e₁ (fun a ha => (hrel a (List.mem_append_left _ ha)).1 (hbody a ha)) with
      ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
    · exact Or.inl ⟨a, ha, (hrel a (List.mem_append_right _ ha)).2 hh⟩
    · obtain ⟨h1, h2⟩ := hq p (List.mem_append_left _ hp)
      exact Or.inr (Or.inl ⟨p, hp, by rw [h1, h2, hh]⟩)
    · obtain ⟨h1, h2⟩ := hq p (List.mem_append_right _ hp)
      exact Or.inr (Or.inr ⟨p, hp, by rw [h1, h2]; exact fun h => hh (Sum.inl_injective h)⟩)
  · let e₂ : ℕ → D₂ := fun j => match e j with
      | .inr y => y
      | .inl _ => x
    have hv : ∀ j, (∃ g ∈ oc.body, g.guards j) → e j = .inr (e₂ j) := by
      intro j hj
      rcases side j hj with ⟨x', y, hx, -⟩ | ⟨x', y, -, hy⟩
      · cases hx
      · simp [e₂, hy]
    have hrel : ∀ a ∈ oc.body ++ oc.head, (holdsO (sumI I₁ I₂) (.inr x) e a ↔ holdsO I₂ x e₂ a) :=
      fun a ha => holdsO_sum_inr I₁ I₂ x e e₂ a (fun j hj => hv j (hgA a ha j hj))
    have hq : ∀ p ∈ oc.heq ++ oc.hne, evalO (sumI I₁ I₂) (.inr x) e p.1 = .inr (evalO I₂ x e₂ p.1) ∧
        evalO (sumI I₁ I₂) (.inr x) e p.2 = .inr (evalO I₂ x e₂ p.2) := fun p hp =>
      ⟨evalO_sum_inr I₁ I₂ x e e₂ _ (fun j hj => hv j (hgQ p hp j (Or.inl hj))),
        evalO_sum_inr I₁ I₂ x e e₂ _ (fun j hj => hv j (hgQ p hp j (Or.inr hj)))⟩
    rcases h₂ oc hoc x e₂ (fun a ha => (hrel a (List.mem_append_left _ ha)).1 (hbody a ha)) with
      ⟨a, ha, hh⟩ | ⟨p, hp, hh⟩ | ⟨p, hp, hh⟩
    · exact Or.inl ⟨a, ha, (hrel a (List.mem_append_right _ ha)).2 hh⟩
    · obtain ⟨h1, h2⟩ := hq p (List.mem_append_left _ hp)
      exact Or.inr (Or.inl ⟨p, hp, by rw [h1, h2, hh]⟩)
    · obtain ⟨h1, h2⟩ := hq p (List.mem_append_right _ hp)
      exact Or.inr (Or.inr ⟨p, hp, by rw [h1, h2]; exact fun h => hh (Sum.inr_injective h)⟩)

end Sum

/-! ## Separation and interning with an ABox -/

section Sep

open AtLeastGround

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]

/-- **Separation for clauses with equality and facts.**  For guarded clauses,
`B ⊑ C` holds with the facts iff the clauses and facts are inconsistent or the
clauses alone entail `B ⊑ C`. -/
theorem entailsAE_sep {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)}
    (hg : ∀ oc ∈ O, GuardedE oc) (B C : Con) :
    EntailsAE O A B C ↔ ¬ ConsistentAE O A ∨ EntailsE O B C := by
  classical
  constructor
  · intro h
    by_cases hc : ConsistentAE O A
    · right
      obtain ⟨D₁, I₁, ind, hM⟩ := hc
      intro D₂ I₂ hM₂ d hB
      exact h _ (sumI I₁ I₂) (fun o => .inl (ind o))
        ⟨sumI_modelE hg hM.1 hM₂, fun a ha => (holdsG_sumI I₁ I₂ ind a).2 (hM.2 a ha)⟩
        (.inr d) hB
    · exact Or.inl hc
  · rintro (h | h) D I ind hM d hB
    · exact absurd ⟨D, I, ind, hM⟩ h
    · exact h D I hM.1 d hB

theorem consistentK_iff_AE (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind)) :
    GroundEqSound.ConsistentK O A ↔ ConsistentAE O A := Iff.rfl

variable {F' Con' Rol' : Type} {φF : F → F'} {φC : Con → Con'} {φR : Rol → Rol'}
  {PF : F → Prop} {PC : Con → Prop} {PR : Rol → Prop}

/-- Interning the symbols of clauses with equality and of facts between
individuals does not change consistency. -/
theorem consistentAE_map (hF : Set.InjOn φF {f | PF f}) (hC : Set.InjOn φC {c | PC c})
    (hR : Set.InjOn φR {r | PR r}) {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)}
    (hO : ∀ oc ∈ O, SymOKE PF PC PR oc) (hA : ∀ a ∈ A, IndAtom a ∧ GSymOK PC PR a) :
    ConsistentAE (O.map (mapOCE φF φC φR)) (A.map (mapGA φF φC φR)) ↔ ConsistentAE O A := by
  constructor
  · rintro ⟨D, J, ind, hJ⟩
    refine ⟨D, pushI φF φC φR J, ind, modelE_push φF φC φR hJ.1, fun a ha => ?_⟩
    exact (holdsG_push φF φC φR J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · rintro ⟨D, J, ind, hJ⟩
    refine ⟨D, _, ind, modelE_pull hF hC hR hO hJ.1, fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact (holdsG_pull hC hR J ind (hA a ha).1 (hA a ha).2).2 (hJ.2 a ha)

theorem symOK_mono {PF PF' : F → Prop} {PC PC' : Con → Prop} {PR PR' : Rol → Prop}
    (hf : ∀ f, PF f → PF' f) (hc : ∀ c, PC c → PC' c) (hr : ∀ r, PR r → PR' r)
    {a : OA F Con Rol} (h : SymOK PF PC PR a) : SymOK PF' PC' PR' a := by
  cases a with
  | cx B => exact hc B h
  | cn B t => exact ⟨hc B h.1, fun i hi => hf i (h.2 i hi)⟩
  | out R t => exact ⟨hr R h.1, fun i hi => hf i (h.2 i hi)⟩
  | inn R t => exact ⟨hr R h.1, fun i hi => hf i (h.2 i hi)⟩

theorem symOKE_mono {PF PF' : F → Prop} {PC PC' : Con → Prop} {PR PR' : Rol → Prop}
    (hf : ∀ f, PF f → PF' f) (hc : ∀ c, PC c → PC' c) (hr : ∀ r, PR r → PR' r)
    {oc : OClauseE F Con Rol} (h : SymOKE PF PC PR oc) : SymOKE PF' PC' PR' oc :=
  ⟨fun a ha => symOK_mono hf hc hr (h.1 a ha),
    fun p hp => ⟨fun i hi => hf i ((h.2 p hp).1 i hi), fun i hi => hf i ((h.2 p hp).2 i hi)⟩⟩

end Sep

/-! ## The query-context readout on any fixed point -/

section Fixed

open EqProc

variable {F Con Rol Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [Fintype F]
  [Fintype Con] [Fintype Rol] [Fintype Ctx] {P : SetupE F Con Rol Ctx}

/-- `kmE_unsat_iff` on any fixed point of the round whose clauses are sound. -/
theorem unsatE_of_fixed (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hfix : roundE P S = S)
    (hS : ShInv P S) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    (hord : ∀ v, EqPred.OrdOK (trk P.fr) (lr v)) (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q)
    (hV : ∀ c ∈ S q, ValidG P.O (P.core q) c) {A : Con} (hcore : P.core q = {.p (.c A) none}) :
    UnsatE P.O A ↔ PClause.bot ∈ S q :=
  unsatE_iff (st := stateE P S) (closedE_of_fixed hwf hc hfix)
    (fun hb => shapeE_of hwf hS hq hb hord) hwf.guarded hineq hcore hV

/-- **`kmE_entails_iff` on any fixed point of the round whose clauses are
sound** (the successor contexts of KM's run with an ABox also receive
hypotheses from the ground context; their saturation is such a fixed point). -/
theorem entailsE_of_fixed (hwf : P.WF) {S : Ctx → Finset (GC F Con Rol)} (hfix : roundE P S = S)
    (hS : ShInv P S) {lr : Ctx → Bool × GA F Con Rol → ℕ} (hc : Compat P lr)
    (hord : ∀ v, EqPred.OrdOK (trk P.fr) (lr v)) (hineq : IneqOK P.O) {q : Ctx} (hq : P.isRoot q)
    (hV : ∀ c ∈ S q, ValidG P.O (P.core q) c) {A B : Con} (hcore : P.core q = {.p (.c A) none})
    (hB : ∀ C, C ≠ B → lr q (true, .p (.c B) none) < lr q (true, .p (.c C) none)) :
    EntailsE P.O A B ↔ PClause.bot ∈ S q ∨ unitG (.p (.c B) none) ∈ S q := by
  by_cases hb : PClause.bot ∈ S q
  · refine iff_of_true (fun D I hm d hA => ?_) (Or.inl hb)
    exact absurd hA ((unsatE_of_fixed hwf hfix hS hc hord hineq hq hV hcore).2 hb D I hm d)
  have hsh := shapeE_of hwf hS hq hb hord
  rw [entailsE_iff (st := stateE P S) (closedE_of_fixed hwf hc hfix) hsh
    hwf.guarded hineq hcore hV]
  · simp only [hb, false_or]; rfl
  · intro c hc a ha hne
    have hat := (hS q c hc).2 a ha
    simp only [EqPred.rk]
    rcases a with ⟨s, t⟩ | ⟨q', t⟩
    · obtain ⟨hs, -, -, hsy⟩ := atOK_e hat
      have hlt : trk P.fr none < trk P.fr s := by
        rcases s with _ | _ | j
        · exact absurd rfl hs
        · exact absurd rfl (hsy hq).1
        · simp [trk]
      exact (hord q).pe true true s t (.c B) none hlt
    · rcases t with _ | _ | j
      · cases q' with
        | c C => exact hB C (fun h => hne (by rw [h]))
        | o R => exact absurd (by simp [SelfP]) (hat.2.2 _ _ rfl)
        | i R => exact absurd (by simp [SelfP]) (hat.2.2 _ _ rfl)
      · exact absurd (by simp [MentionsY]) (hat.1 hq)
      · exact (hord q).pp true true (.c B) q' none (some (.f j)) (by simp [trk])

end Fixed

/-! ## KM's ground order is realisable: a term-major rank -/

section Ranks

open EqPred GroundEq EqRust

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

instance GP.instFintype : Fintype (GP Con Rol Ind) :=
  Fintype.ofEquiv (Con ⊕ (Rol × Ind) ⊕ (Rol × Ind) ⊕ Unit)
    { toFun := fun x => match x with
        | .inl B => .c B
        | .inr (.inl (R, o)) => .out R o
        | .inr (.inr (.inl (R, o))) => .inn R o
        | .inr (.inr (.inr _)) => .junk
      invFun := fun q => match q with
        | .c B => .inl B
        | .out R o => .inr (.inl (R, o))
        | .inn R o => .inr (.inr (.inl (R, o)))
        | .junk => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with B | ⟨R, o⟩ | ⟨R, o⟩ | u <;> rfl
      right_inv := fun q => by cases q <;> rfl }

variable (F Ind) in
/-- The number of individuals. -/
noncomputable def nI : ℕ := Fintype.card Ind

/-- The level of a ground term: `0` for an individual, `k + 1` for `f_k(o)`. -/
noncomputable def tagN : GT F Ind → ℕ
  | .i _ => 0
  | .f k _ => (Fintype.equivFin F k).val + 1

noncomputable def idxN : GT F Ind → ℕ
  | .i o => (Fintype.equivFin Ind o).val
  | .f _ o => (Fintype.equivFin Ind o).val

/-- **A term rank**: individuals first, then the Skolem terms level by level. -/
noncomputable def gtrN (t : GT F Ind) : ℕ := Fintype.card Ind * tagN t + idxN t

variable (F Ind) in
noncomputable def MN : ℕ := Fintype.card Ind * (Fintype.card F + 1)

theorem idxN_lt (t : GT F Ind) : idxN t < Fintype.card Ind := by
  cases t <;> exact Fin.isLt _

theorem gtrN_lt (t : GT F Ind) : gtrN t < MN F Ind := by
  have h1 : tagN t < Fintype.card F + 1 := by
    cases t with
    | i _ => simp [tagN]
    | f k _ => have := (Fintype.equivFin F k).isLt; simp only [tagN]; omega
  have := lexW (r' := 0) (idxN_lt t) h1
  simpa [gtrN, MN] using this

theorem gtrN_inj : Function.Injective (gtrN : GT F Ind → ℕ) := by
  intro a b h
  obtain ⟨h1, h2⟩ := lexW_inj (idxN_lt a) (idxN_lt b) h
  rcases a with o | ⟨k, o⟩ <;> rcases b with o' | ⟨k', o'⟩ <;> simp only [tagN, idxN] at h1 h2
  · rw [(Fintype.equivFin Ind).injective (Fin.ext h2)]
  · omega
  · omega
  · have hk : k = k' := (Fintype.equivFin F).injective (Fin.ext (by omega))
    rw [hk, (Fintype.equivFin Ind).injective (Fin.ext h2)]

theorem gtrN_low : IndLow (gtrN : GT F Ind → ℕ) := by
  intro o k o'
  have := lexW (W := Fintype.card Ind) (r' := idxN (GT.f k o' : GT F Ind)) (idxN_lt (GT.i o : GT F Ind))
    (show tagN (GT.i o : GT F Ind) < tagN (GT.f k o') by simp [tagN])
  simpa [gtrN] using this

variable (F Con Rol Ind) in
noncomputable def WN : ℕ := 2 * MN F Ind + Fintype.card (GP Con Rol Ind) + 1

/-- **A literal rank**: term-major on the rewritable term; equations
below predicate atoms over the same term, positive below negative. -/
noncomputable def glrN : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  | (b, .e a c) => WN F Con Rol Ind * gtrN a + ((if b then 0 else MN F Ind) + gtrN c)
  | (_, .p q u) => WN F Con Rol Ind * gtrN u + (2 * MN F Ind + (Fintype.equivFin _ q).val)

theorem remE_lt (b : Bool) (c : GT F Ind) :
    (if b then 0 else MN F Ind) + gtrN c < WN F Con Rol Ind := by
  have := gtrN_lt c
  simp only [WN]; split_ifs <;> omega

theorem remP_lt (q : GP Con Rol Ind) :
    2 * MN F Ind + (Fintype.equivFin _ q).val < WN F Con Rol Ind := by
  have := (Fintype.equivFin _ q).isLt
  simp only [WN]; omega

/-- **The rank meets `OrdOK`.** -/
theorem glrN_ord : OrdOK (gtrN : GT F Ind → ℕ) (glrN (Con := Con) (Rol := Rol)) := by
  refine ⟨⟨gtrN_inj, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, a, c⟩ ⟨b', a', c'⟩ h
    simp only [flr, glrN] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remE_lt b c) (remE_lt b' c') h
    have hc := gtrN_lt c
    have hc' := gtrN_lt c'
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at h2 <;> first | rfl | omega
    subst hb
    have h3 : gtrN c = gtrN c' := by cases b <;> simp at h2 <;> omega
    rw [gtrN_inj h1, gtrN_inj h3]
  · rintro σ τ ⟨a, c⟩ ⟨a', c'⟩ h
    exact lexW (remE_lt σ c) h
  · intro s t u
    have := gtrN_lt t
    simp only [flr, glrN, if_true, Bool.false_eq_true, if_false]
    omega
  · intro b b' q q' u u' h
    simp only [glrN] at h
    obtain ⟨h1, h2⟩ := lexW_inj (remP_lt q) (remP_lt q') h
    exact ⟨(Fintype.equivFin _).injective (Fin.ext (by omega)), gtrN_inj h1⟩
  · intro b b' a c q u h
    simp only [glrN]
    rcases lt_or_eq_of_le h with h | h
    · exact lexW (remE_lt b c) h
    · rw [h]
      have := gtrN_lt c
      have : (if b = true then 0 else MN F Ind) + gtrN c < 2 * MN F Ind + (Fintype.equivFin _ q).val := by
        split_ifs <;> omega
      omega
  · intro b b' a c q u h
    simp only [glrN]
    exact lexW (remP_lt q) h
  · intro b b' q q' u u' h
    simp only [glrN]
    exact lexW (remP_lt q) h

end Ranks

/-! ## Interning clauses with equality and facts -/

section Intern

open AtLeastGround GroundSRI

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  (L : List (OClauseE F Con Rol)) (Af : List (GA F Con Rol Ind)) (extra : Finset Con)

/-- Concept symbols: those of the clauses, of the facts, and `extra`. -/
def eSC : Finset Con := symsCE L ∪ (Af.filterMap conSymG).toFinset ∪ extra
/-- Role symbols: those of the clauses and of the facts. -/
def eSR : Finset Rol := symsRE L ∪ (Af.filterMap rolSymG).toFinset

/-- The interned clauses. -/
def eO : List (OClauseE (FinOf (symsFE L)) (FinOf (eSC L Af extra)) (FinOf (eSR L Af))) :=
  L.map (mapOCE (pull _) (pull _) (pull _))

/-- The interned facts. -/
def eA : List (GA (FinOf (symsFE L)) (FinOf (eSC L Af extra)) (FinOf (eSR L Af)) Ind) :=
  Af.map (mapGA (pull _) (pull _) (pull _))

variable {L Af extra}

theorem eO_symOK : ∀ oc ∈ L, SymOKE (fun f => f ∈ symsFE L) (fun c => c ∈ eSC L Af extra)
    (fun r => r ∈ eSR L Af) oc := fun oc hoc =>
  symOKE_mono (fun _ h => h) (fun _ h => h) (fun _ h => Finset.mem_union_left _ h)
    (symOKE_of_mem (eSC L Af extra)
      (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)) oc hoc)

theorem eA_symOK (hi : ∀ a ∈ Af, IndAtom a) : ∀ a ∈ Af, IndAtom a ∧
    GSymOK (fun c => c ∈ eSC L Af extra) (fun r => r ∈ eSR L Af) a := by
  intro a ha
  refine ⟨hi a ha, ?_⟩
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩)))
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩))

theorem consistent_eO_iff (hi : ∀ a ∈ Af, IndAtom a) :
    ConsistentAE (eO L Af extra) (eA L Af extra) ↔ ConsistentAE L Af :=
  consistentAE_map (pull_injOn _) (pull_injOn _) (pull_injOn _) eO_symOK (eA_symOK hi)

theorem entails_eO_iff {B C : Con} (hB : B ∈ eSC L Af extra) (hC : C ∈ eSC L Af extra) :
    EntailsE (eO L Af extra) (pull _ B) (pull _ C) ↔ EntailsE L B C :=
  entailsE_map (pull_injOn _) (pull_injOn _) (pull_injOn _) eO_symOK hB hC

theorem eA_indFact (hi : ∀ a ∈ Af, IndAtom a) : ∀ a ∈ eA L Af extra, GroundEqModel.IndFact a := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  have := hi a0 h0
  rcases a0 with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o | ⟨k, o⟩
    · trivial
    · exact this.elim
  · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
    · trivial
    all_goals exact this.elim

theorem eA_conc (hc : ∀ a ∈ Af, ∃ B o, a = .c B (.i o)) :
    ∀ a ∈ eA L Af extra, ∃ B o, a = .c B (.i o) := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  obtain ⟨B, o, rfl⟩ := hc a0 h0
  exact ⟨_, o, rfl⟩

theorem eO_guarded (hg : ∀ oc ∈ L, GuardedE oc) : ∀ oc ∈ eO L Af extra, GuardedE oc := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guardedE_map _ _ _ (hg oc0 h0)

theorem eO_ineq (h : IneqOK L) : IneqOK (eO L Af extra) := ineqOK_map _ _ _ h

end Intern

/-! ## KM's run with equality on interned clauses -/

section Run

open EqProc EqRust GroundEqRun GroundEqSound GroundEq GroundEqModel GroundEqKM EqPred


variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

/-- The engine's choices on the H5 route: term ids, iri ids, KM's ground
term and literal ranks. -/
structure TuneE (F Con Rol Ind : Type) where
  fr : F → ℕ
  rid : Rol → ℕ
  tr : GT F Ind → ℕ
  lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ

/-- What the order side of the run needs: injective ids, individuals below
Skolem terms, a term-major literal rank (`glrN_ord`: such ranks exist). -/
structure TuneOK (t : TuneE F Con Rol Ind) : Prop where
  frInj : Function.Injective t.fr
  ridInj : Function.Injective t.rid
  trInj : Function.Injective t.tr
  low : IndLow t.tr
  ord : EqPred.OrdOK t.tr t.lr

/-- **KM's run on clauses with equality and facts**: the successor contexts
run by the engine's order and central strategy (`rustSetupE`), the successor
of `(o, k)` chosen by the same strategy from the facts and triggers over
`f_k(o)`. -/
noncomputable def kmK (O : List (OClauseE F Con Rol)) (A : List (GA F Con Rol Ind))
    (t : TuneE F Con Rol Ind) : KSetup F Con Rol Ind (ECtx F Con Rol) :=
  ⟨rustSetupE O t.fr t.rid, A, t.tr, t.lr, fun _ k Kf T => eStrat (.inl none) k Kf T⟩

variable {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {t : TuneE F Con Rol Ind}

theorem kmK_wf (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a) (ht : TuneOK t) :
    (kmK O A t).WF := by
  classical
  refine ⟨rustSetupE_wf hg ht.frInj t.rid, fun _ _ _ _ => by simp [kmK, rustSetupE, eStrat],
    ht.trInj, ht.low, hA, fun o k Kf T a ha => ?_⟩
  simp only [kmK, rustSetupE, eStrat, eCore] at ha
  exact (Finset.mem_filter.1 ha).1

/-- **Consistency off KM's run.** Without role facts no hypothesis on the
run; with role facts that the final state merges no two individuals
(`GroundEqRole.km_eq_run_noind_consistent_iff`). -/
theorem kmK_consistent_iff (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOK t) (hineq : IneqOK O)
    (hrun : ¬ (∀ a ∈ A, ∃ B o, a = .c B (.i o)) → GroundEqRole.NoIndK (ksat (kmK O A t)).1) :
    ConsistentK O A ↔ PClause.bot ∉ (ksat (kmK O A t)).1 := by
  have hwf := kmK_wf hg hA ht
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid none) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl none
  by_cases hc0 : ∀ a ∈ A, ∃ B o, a = .c B (.i o)
  · exact km_eq_run_conc_consistent_iff hwf hc0 ht.ord hc
      (fun _ => rlr_ordOK ht.frInj ht.ridInj none) hineq
  · exact GroundEqRole.km_eq_run_noind_consistent_iff hwf ht.ord hc
      (fun _ => rlr_ordOK ht.frInj ht.ridInj none) hineq (hrun hc0)

/-- **Subsumption between concept symbols off KM's run**: the query context
of `B` in the same saturation (it also holds what the ground context pushed
into shared successor contexts). -/
theorem kmK_entails_iff (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOK t) (hineq : IneqOK O) (B C : Con) :
    EntailsE O B C ↔ PClause.bot ∈ (ksat (kmK O A t)).2 (.inl (some B)) ∨
      unitG (.p (.c C) none) ∈ (ksat (kmK O A t)).2 (.inl (some B)) := by
  have hwf := kmK_wf hg hA ht
  have hfix := ksat_fixed (kmK O A t)
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid (some C)) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl (some C)
  exact entailsE_of_fixed hwf.P (roundE_fix hfix) (shInv_runK hwf _) hc
    (fun _ => rlr_ordOK ht.frInj ht.ridInj _) hineq (q := .inl (some B)) rfl
    ((vinv_runK hwf _).2 _) rfl (fun C' hC' => rlr_least _ C' hC' true true)

end Run

/-! ## The source: ALCHI with number restrictions and an ABox, no RBox -/

section Source

open Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep AtLeastGround GroundSRI EqRust GroundEqRun
  GroundEqSound GroundEqModel GroundEqKM

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind]

theorem trQA_ineq {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
    {X : List (CAxG CN RN)} {Ab : ABox CN RN Ind} : IneqOK (trQA intro O rs X Ab) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · have hc := trQG_ineq (intro := intro) (O := O) (rs := rs) (X := X) oc h p hp
    exact ⟨creates_mono (fun c hc => List.mem_append_left _ hc) hc.1,
      creates_mono (fun c hc => List.mem_append_left _ hc) hc.2⟩
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    simp [embedC] at hp

theorem trAQ_conc {Ab : ABox CN RN Ind} (h : Ab.ras = []) :
    ∀ a ∈ trAQ (CN := CN) (RN := RN) Ab, ∃ B o, a = .c B (.i o) := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  simp only [trA, h, List.map_nil, List.append_nil, List.mem_map] at h0
  obtain ⟨p, -, rfl⟩ := h0
  exact ⟨_, p.2, rfl⟩

variable (intro : Concept CN RN → Bool) (rs : List RN) (O : List (Axiom CN RN))
  (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)

/-- The interned symbol types of the route. -/
abbrev QEF := FinOf (symsFE (trQA intro O rs X Ab))
abbrev QEC := FinOf (eSC (trQA intro O rs X Ab) (trAQ Ab) (namesE CN RN))
abbrev QER := FinOf (eSR (trQA intro O rs X Ab) (trAQ Ab))

/-- KM's run on the source: the interned clauses `trQA` and facts `trAQ`. -/
noncomputable abbrev kmQ (t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind) :=
  kmK (eO (trQA intro O rs X Ab) (trAQ Ab) (namesE CN RN))
    (eA (trQA intro O rs X Ab) (trAQ Ab) (namesE CN RN)) t

/-- The interned name of a class. -/
def qname (A : CN) : QEC intro rs O X Ab := pull _ (.inl A)

variable {intro rs O X Ab}

theorem mem_eSC (A : CN) : (Sum.inl A : CSym CN RN) ∈ eSC (trQA intro O rs X Ab) (trAQ Ab) (namesE CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem kmQ_consistentK (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOK t)
    (hrun : Ab.ras ≠ [] → GroundEqRole.NoIndK (ksat (kmQ intro rs O X Ab t)).1) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔ PClause.bot ∉ (ksat (kmQ intro rs O X Ab t)).1 := by
  rw [atl_consistent_iff hcov hneg hcg hng hab,
    ← consistent_eO_iff (extra := namesE CN RN) (trAQ_ind Ab), ← consistentK_iff_AE]
  have h1 := eO_guarded (Af := trAQ Ab) (extra := namesE CN RN) (trQA_guarded (intro := intro) O rs X Ab)
  have h2 := eA_indFact (L := trQA intro O rs X Ab) (extra := namesE CN RN) (trAQ_ind (CN := CN) (RN := RN) Ab)
  have h3 := eO_ineq (Af := trAQ Ab) (extra := namesE CN RN) (trQA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab))
  have h4 := kmK_consistent_iff h1 h2 ht h3
  convert h4 ?_ using 4
  intro h
  have := hrun (fun hr => h (eA_conc (trAQ_conc hr)))
  convert this using 4

/-- **H5 from the source, consistency.**  An ALCHI ontology with number
restrictions (at-least, at-most, on the left, functionality; complex fillers,
inverse roles) and an ABox of class and role assertions, without RBox, is
consistent iff KM's saturated ground state has no empty clause.  Without
role assertions no hypothesis on the run. -/
theorem eq_route_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOK t)
    (hrun : Ab.ras ≠ [] → GroundEqRole.NoIndK (ksat (kmQ intro rs O X Ab t)).1) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔ PClause.bot ∉ (ksat (kmQ intro rs O X Ab t)).1 :=
  kmQ_consistentK hcov hneg hcg hng hab ht hrun

/-- **H5 from the source, subsumption.**  `A ⊑ B` holds with the ABox iff
KM's saturated ground state has the empty clause, or the query context of
`A` in the same saturation has the empty clause or `→ B(x)`. -/
theorem eq_route_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOK t)
    (hrun : Ab.ras ≠ [] → GroundEqRole.NoIndK (ksat (kmQ intro rs O X Ab t)).1) (A B : CN) :
    SGEntailsA O X ⟨[], []⟩ Ab [] A B ↔
      (PClause.bot ∈ (ksat (kmQ intro rs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmQ intro rs O X Ab t)).2 (.inl (some (qname intro rs O X Ab A))) ∨
        unitG (.p (.c (qname intro rs O X Ab B)) none) ∈
          (ksat (kmQ intro rs O X Ab t)).2 (.inl (some (qname intro rs O X Ab A)))) := by
  have hC := kmQ_consistentK hcov hneg hcg hng hab ht hrun
  rw [atl_consistent_iff hcov hneg hcg hng hab] at hC
  have hE := kmK_entails_iff (eO_guarded (trQA_guarded O rs X Ab)) (eA_indFact (trAQ_ind Ab)) ht
    (eO_ineq trQA_ineq) (qname intro rs O X Ab A) (qname intro rs O X Ab B)
  rw [atl_entails_iff hcov hneg hcg hng hab, entailsAE_sep (trQA_guarded O rs X Ab), hC, not_not,
    ← hE]
  unfold qname
  rw [entails_eO_iff (mem_eSC A) (mem_eSC B)]

end Source

/-! ## The router -/

section Router

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  AtLeastSRI ComposedXS AtLeastSRIC ComposedXSC GroundEqRun GroundEqModel GroundEqKM

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

/-- Sources of the new route: number restrictions that are not all at-least
restrictions (an at-most restriction, an at-least restriction on the left,
or functionality), an ABox, no RBox, no Self, nominals, negative role
assertions or identity assertions. -/
def EqOK (s : SrcX CN RN Ind) : Prop :=
  s.selfs = [] ∧ s.src.base.X ≠ [] ∧ ¬ AtLeastOnly s.src.base.X ∧ s.src.base.Rb = ⟨[], []⟩ ∧
    s.src.base.S = [] ∧ s.src.base.negs = [] ∧ s.src.base.diffs = [] ∧ s.src.sames = []

def EqRoute (s : SrcX CN RN Ind) : Prop := routeI s.src = .ground ∧ EqOK s

inductive RouteXE | xsc : RouteXSC → RouteXE | eq

open Classical in
/-- **The router with equality between individuals' successors (H5)**: the
new route first, then `routeXSC`. -/
noncomputable def routeXE (s : SrcX CN RN Ind) : RouteXE :=
  if EqRoute s then .eq else .xsc (routeXSC s)

variable (nom : Ind → CN)

theorem fmodelX_eq {s : SrcX CN RN Ind} (h : EqOK s) {D : Type} (I : DInterp CN RN D)
    (ind : Ind → D) :
    FModelX nom I ind s ↔ SModelGA I ind s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] := by
  obtain ⟨hx, -, -, hR, hS, hn, hd, hsa⟩ := h
  constructor
  · rintro ⟨⟨⟨hm, -, -, -⟩, -⟩, -⟩
    rw [hR] at hm
    exact hm
  · intro hm
    refine ⟨⟨⟨by rw [hR]; exact hm, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [NomNeg.NomOK, hS]; intro _ h; cases h
    · rw [hn]; intro _ h; cases h
    · rw [hd]; intro _ h; cases h
    · rw [hsa]; intro _ h; cases h
    · rw [hx]; intro _ h; cases h

theorem fentailsX_eq {s : SrcX CN RN Ind} (h : EqOK s) (A B : CN) :
    FEntailsX nom s A B ↔ SGEntailsA s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] A B := by
  constructor
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eq nom h I ind).2 hm) d hA
  · intro hE D I ind hm d hA; exact hE D I ind ((fmodelX_eq nom h I ind).1 hm) d hA

theorem ind_of_eq {s : SrcX CN RN Ind} (h : EqRoute s) : Nonempty Ind := by
  obtain ⟨hg, -, -, -, -, hS, hn, hd, hsa⟩ := h
  have hT : ¬ TBoxOnly s.src.base := by
    intro hT; unfold routeI at hg; rw [if_pos ⟨hT, hsa⟩] at hg; cases hg
  by_cases hc : s.src.base.Ab.cas = []
  · by_cases hr : s.src.base.Ab.ras = []
    · exact absurd ⟨hc, hr, hS, hn, hd⟩ hT
    · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hr; exact ⟨p.2.1⟩
  · obtain ⟨p, -⟩ := List.exists_mem_of_ne_nil _ hc; exact ⟨p.2⟩

theorem fconsistentX_eq {s : SrcX CN RN Ind} (h : EqRoute s) :
    FConsistentX nom s ↔ SGConsistentA s.src.base.O s.src.base.X ⟨[], []⟩ s.src.base.Ab [] := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩; exact ⟨D, I, ind, (fmodelX_eq nom h.2 I ind).1 hm⟩
  · rintro ⟨D, I, ind, hm⟩
    obtain ⟨o⟩ := ind_of_eq h
    exact ⟨D, I, ind, ⟨ind o⟩, (fmodelX_eq nom h.2 I ind).2 hm⟩

section EndToEnd

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The engine's choices on the new route. -/
abbrev TuneXE (intro : Concept CN RN → Bool) (rs : List RN) (s : SrcX CN RN Ind) :=
  TuneE (QEF intro rs s.src.base.O s.src.base.X s.src.base.Ab)
    (QEC intro rs s.src.base.O s.src.base.X s.src.base.Ab)
    (QER intro rs s.src.base.O s.src.base.X s.src.base.Ab) Ind

noncomputable abbrev runXE (s : SrcX CN RN Ind) (te : TuneXE intro rs s) :=
  ksat (kmQ intro rs s.src.base.O s.src.base.X s.src.base.Ab te)

/-- The hypotheses of the new route. -/
structure EqHyp (s : SrcX CN RN Ind) (te : TuneXE intro rs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  ab : ABoxOK rs s.src.base.Ab
  tune : TuneOK te
  run : s.src.base.Ab.ras ≠ [] → GroundEqRole.NoIndK (runXE s te).1

variable {nom}

/-- What is published for `A ⊑ B`. -/
def kmEntailsXE (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) (A B : CN) : Prop :=
  match routeXE s with
  | .eq =>
    PClause.bot ∈ (runXE s te).1 ∨
      PClause.bot ∈ (runXE s te).2
        (.inl (some (qname intro rs s.src.base.O s.src.base.X s.src.base.Ab A))) ∨
      unitG (.p (.c (qname intro rs s.src.base.O s.src.base.X s.src.base.Ab B)) none) ∈
        (runXE s te).2 (.inl (some (qname intro rs s.src.base.O s.src.base.X s.src.base.Ab A)))
  | .xsc _ => kmEntailsXSC s ρ t P tq ta tr tn ts tc A B

/-- What is published for consistency. -/
def kmConsistentXE (s : SrcX CN RN Ind) (ρ : Ind → Ind) (t : Tune nom intro rs encs (renS ρ s.src.base))
    (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s) (ta : TuneA intro rs s)
    (tr : TuneR intro rs encs s) (tn : TuneN intro rs s) (ts : TuneS intro rs encs s)
    (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) : Prop :=
  match routeXE s with
  | .eq => PClause.bot ∉ (runXE s te).1
  | .xsc _ => kmConsistentXSC s ρ t P tq ta tr tn ts tc

theorem routeXE_xsc {s : SrcX CN RN Ind} (h : ¬ EqRoute s) : routeXE s = .xsc (routeXSC s) := by
  unfold routeXE; rw [if_neg h]

theorem routeXE_eq {s : SrcX CN RN Ind} (h : EqRoute s) : routeXE s = .eq := by
  unfold routeXE; rw [if_pos h]

/-- **All CB routes with number restrictions and individuals (H5 included),
subsumption.**  The hypotheses of the other routes are needed only for
sources that do not take the new route (`¬ EqRoute s`, and below it
`¬ AtlSCRoute s`, `¬ AtlSRoute s`, `¬ AtlRoute s`), so the statement is not
vacuous on the new routes' sources (the inherited `hG` asks for
`GroundHyp`, whose `noX` fails there). -/
theorem km_composedXE_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) {A B : CN}
    (hD : routeXE s ≠ .xsc (.xs (.xn (.xr (.xa (.x .decline))))))
    (hS : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te)
    (hA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A)
    (hB : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXE s ρ t P tq ta tr tn ts tc te A B := by
  unfold kmEntailsXE
  by_cases hr : EqRoute s
  · have H := hXE (routeXE_eq hr)
    rw [routeXE_eq hr, fentailsX_eq nom hr.2]
    convert eq_route_entails_iff H.cov H.neg H.cg H.ng H.ab H.tune ?_ A B using 4
    intro h; convert H.run h using 4
  · rw [routeXE_xsc hr]
    exact km_composedXSC_entails s ρ hq t P tq ta tr tn ts tc
      (fun h => hD (by rw [routeXE_xsc hr, h])) (hS hr) (hT hr) (hG hr) (hP hr) (hPQ hr)
      (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr) (hXC hr) (hA hr) (hB hr)

/-- **All CB routes with number restrictions and individuals (H5 included),
consistency.**  As for subsumption, the other routes' hypotheses only off
their new routes. -/
theorem km_composedXE_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (hD : routeXE s ≠ .xsc (.xs (.xn (.xr (.xa (.x .decline))))))
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHyp s te) :
    FConsistentX nom s ↔ kmConsistentXE s ρ t P tq ta tr tn ts tc te := by
  unfold kmConsistentXE
  by_cases hr : EqRoute s
  · have H := hXE (routeXE_eq hr)
    rw [routeXE_eq hr, fconsistentX_eq nom hr]
    convert eq_route_consistent_iff H.cov H.neg H.cg H.ng H.ab H.tune ?_ using 4
    intro h; convert H.run h using 4
  · rw [routeXE_xsc hr]
    exact km_composedXSC_consistent s ρ hq t P tq ta tr tn ts tc
      (fun h => hD (by rw [routeXE_xsc hr, h])) (hT hr) (hG hr) (hP hr) (hPs hr) (hPc hr)
      (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr) (hXC hr)

end EndToEnd

end Router

end ContextCalculus.CBAlg.GroundEqRoute
