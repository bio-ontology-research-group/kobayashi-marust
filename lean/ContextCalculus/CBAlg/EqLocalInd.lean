import ContextCalculus.CBAlg.RedirectEq
import ContextCalculus.CBAlg.EqGlobal

/-!
# The local step with individuals: `RealEOK0.loc` from one context's closure

Item 47 (1) of docs/CB-ALGORITHM-PROOF.md section 6 (fifty-fifth session,
section 4.75).  `RedirectEq.redirectE_model` takes the obligation
`RealEOK0.loc`: at every element `e`, every instance of an ontology clause
whose guarded neighbours go to admissible targets (the predecessor `y`, a
representative successor `f_j(x)`, or an individual `o`) and whose body is
true in `e`'s valuation has a true head atom, a head equation whose two sides
denote one element, or a head inequation whose sides denote two.  This file
derives it from the closure of the context of `e` alone.

**The context's language** (KM's nominal calculus, docs/NOMINALS-CB.md
section 2).  Terms `x` (`none`), `y`, `f_j(x)` and the individuals `o`
(`IT`); predicate atoms with one rewritable term (`B(t)`, `R(x, t)`,
`R(t, x)`, so the ground atoms `B(o)`, `R(x, o)`, `R(o, x)` are predicate
atoms over the term `o`) and equations between terms: `EqPred.MA` over
`IT` and `EqGlobal.PS`.  `encX` reads the realisation's atoms (`XA`) in it.

**Hyper with ground body atoms kept** (`HyperClI`): as in the positive route
(`GroundRules.HyperCl` with `IsGB` free, `GroundReal.LocClB`), a body atom
over an individual is not resolved by Hyper but copied into the
conclusion's body (KM resolves it later by Join or answers it through r-Succ
and r-Pred); every other body atom is resolved with a premise in which it is
the maximal head literal.  Head equations and the nontrivial head
inequations of the ontology clause enter as in `EqGlobal.hyperG`.

* **`hyper_localI`**: `EqGlobal.hyper_local` over these terms, with free
  ground body atoms.
* **`loc_of_local`**: if `e`'s valuation and the normal forms of its Skolem
  terms are read from one candidate model `(nf, J)` of the context (`hV`,
  `hnx`), that model satisfies the context's clauses, the context is closed
  under `HyperClI`, the true atoms over `x`, `y` and representative
  successors have productive clauses, `nf` fixes `y` and every individual,
  and distinct targets of a head inequation denote distinct elements
  (`hdne`, a property of the tree), then `RealEOK0.loc` holds at `e`.
* **`local_model`**: `EqPred.pred_model_red` gives such an `(nf, J)` for a
  context closed under Eq and Factor whose interface (atoms over the
  individuals, and over `x` and `y` below a child's root) is fixed by `J₀`,
  with productive clauses for every true atom above the interface;
  **`loc_of_closed`** composes the two.

Non-vacuity (`NV`): a context with a functional role whose two successors
are merged (`f₁ ≈ f₀`), a successor caught by a nominal (`f₂ ≈ o`, so
`S(x, o)` is a ground role atom), and a clause read with the individual as
neighbour (`S(x, z) ∧ B(z) → D(x)` with `B(o)` from the ground model): every
hypothesis of `loc_of_local` holds, and `loc` at the individual target gives
`D(x)`.

What this does *not* give (docs section 4.75): the other fields of
`RealEOK0` (`gnd`, `ifc`, `rep`, `parOK`, `yOK`, `inv`, the root fields), the
supports of the interface atoms and `hdne`, which need the tree of such
contexts under the ground context (item 47 (2)), and the run invariant of
`NomCount2.km_noNN2_model` (item 47 (3)).
-/

namespace ContextCalculus.CBAlg.EqLocalInd

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg
  ContextCalculus.CBAlg.EqPred ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect
  ContextCalculus.CBAlg.RedirectEq

set_option linter.unusedSectionVars false

deriving instance DecidableEq for ContextCalculus.CBAlg.Redirect.NX

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-! ## The language of a context with individuals -/

/-- Terms of a context: `x` is `none`; `y`, `f_j(x)`, `o`. -/
abbrev IT (F Ind : Type) := Option (NX F Ind)

abbrev PS (Con Rol : Type) := EqGlobal.PS Con Rol

abbrev IA (F Con Rol Ind : Type) := MA (IT F Ind) (PS Con Rol)
abbrev IC (F Con Rol Ind : Type) := MC (IT F Ind) (PS Con Rol)

/-- An ontology term at a neighbour map: neighbour variables by `σ`, Skolem
terms as themselves. -/
def tgtI (σ : ℕ → NX F Ind) : OT F → NX F Ind
  | .z j => σ j
  | .f i => .f i

/-- Instance of an ontology atom (`x ↦ x`). -/
def instI (σ : ℕ → NX F Ind) : OA F Con Rol → IA F Con Rol Ind
  | .cx B => .p (.c B) none
  | .cn B t => .p (.c B) (some (tgtI σ t))
  | .out R t => .p (.o R) (some (tgtI σ t))
  | .inn R t => .p (.i R) (some (tgtI σ t))

/-- Instance of an ontology equation, oriented larger side first. -/
def instQI (tr : IT F Ind → ℕ) (σ : ℕ → NX F Ind) (q : OT F × OT F) : IA F Con Rol Ind :=
  .e (EqFlat.ori tr (some (tgtI σ q.1)) (some (tgtI σ q.2))).1
    (EqFlat.ori tr (some (tgtI σ q.1)) (some (tgtI σ q.2))).2

/-- A trivial instance `t ≈ t`. -/
def TrivI (σ : ℕ → NX F Ind) (q : OT F × OT F) : Prop := tgtI σ q.1 = tgtI σ q.2

instance (σ : ℕ → NX F Ind) (q : OT F × OT F) : Decidable (TrivI σ q) :=
  inferInstanceAs (Decidable (tgtI σ q.1 = tgtI σ q.2))

/-- Ground atoms: predicate atoms over an individual. -/
def FreeI : IA F Con Rol Ind → Prop
  | .p _ (some (.o _)) => True
  | _ => False

instance : DecidablePred (FreeI (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)) := fun a => by
  rcases a with _ | ⟨_, _ | _ | _ | _⟩ <;> simp only [FreeI] <;> infer_instance

def bodyI (σ : ℕ → NX F Ind) (oc : OClauseE F Con Rol) : Finset (IA F Con Rol Ind) :=
  (oc.body.map (instI σ)).toFinset

/-- `a` is a maximal head atom of `c` (as `EqGlobal.PMax`). -/
def PMaxI (lr : Bool × IA F Con Rol Ind → ℕ) (c : IC F Con Rol Ind) (a : IA F Con Rol Ind) :
    Prop :=
  a ∈ c.pos ∧ (∀ b ∈ c.pos, b ≠ a → rk lr b < rk lr a) ∧
    ∀ s t, MA.e s t ∈ c.neg → lr (false, .e s t) < lr (true, a)

/-- Hyper with an ontology clause with equality; ground body atoms stay in
the body. -/
def hyperI (tr : IT F Ind → ℕ) (σ : ℕ → NX F Ind) (oc : OClauseE F Con Rol)
    (prem : IA F Con Rol Ind → IC F Con Rol Ind) : IC F Con Rol Ind :=
  ⟨((bodyI σ oc).filter (fun a => ¬ FreeI a)).biUnion (fun a => (prem a).neg) ∪
      (bodyI σ oc).filter FreeI ∪
      ((oc.hne.filter (fun p => ¬ TrivI σ p)).map (instQI tr σ)).toFinset,
    ((bodyI σ oc).filter (fun a => ¬ FreeI a)).biUnion (fun a => (prem a).pos.erase a) ∪
      (oc.head.map (instI σ)).toFinset ∪ (oc.heq.map (instQI tr σ)).toFinset⟩

/-- Closure of one context under Hyper with the ontology clauses, for every
neighbour map into `y`, the successors and the individuals. -/
def HyperClI (O : List (OClauseE F Con Rol)) (tr : IT F Ind → ℕ)
    (lr : Bool × IA F Con Rol Ind → ℕ) (S : Finset (IC F Con Rol Ind)) : Prop :=
  ∀ oc ∈ O, ∀ (σ : ℕ → NX F Ind) (prem : IA F Con Rol Ind → IC F Con Rol Ind),
    (∀ a ∈ bodyI σ oc, ¬ FreeI a → prem a ∈ S ∧ PMaxI lr (prem a) a) →
    Set.InjOn prem ↑((bodyI σ oc).filter (fun a => ¬ FreeI a)) → (∀ p ∈ oc.heq, ¬ TrivI σ p) →
    EqPred.Subsumed (hyperI tr σ oc prem) S

/-- A productive clause for a true atom. -/
def SuppPI (lr : Bool × IA F Con Rol Ind → ℕ) (S : Finset (IC F Con Rol Ind))
    (V : IA F Con Rol Ind → Prop) (a : IA F Con Rol Ind) : Prop :=
  ∃ c ∈ S, PMaxI lr c a ∧ (∀ b ∈ c.neg, V b) ∧ ∀ b ∈ c.pos, b ≠ a → ¬ V b

/-! ## The local Hyper lemma -/

theorem instQI_triv (tr : IT F Ind → ℕ) {σ : ℕ → NX F Ind} {q : OT F × OT F} (h : TrivI σ q) :
    instQI (Con := Con) (Rol := Rol) tr σ q = .e (some (tgtI σ q.1)) (some (tgtI σ q.1)) := by
  simp only [instQI, EqFlat.ori, TrivI] at *
  rw [h]; split_ifs <;> rfl

/-- **Hyper in one context with individual terms.** -/
theorem hyper_localI {O : List (OClauseE F Con Rol)} {lr : Bool × IA F Con Rol Ind → ℕ}
    {tr : IT F Ind → ℕ} {S : Finset (IC F Con Rol Ind)} {V : IA F Con Rol Ind → Prop}
    (hhyper : HyperClI O tr lr S) (hrefl : ∀ a, V (.e a a)) (hsat : ∀ c ∈ S, c.sat V)
    {oc : OClauseE F Con Rol} (hoc : oc ∈ O) (σ : ℕ → NX F Ind)
    (hsupp : ∀ a ∈ bodyI σ oc, ¬ FreeI a → SuppPI lr S V a) (hbody : ∀ a ∈ bodyI σ oc, V a) :
    (∃ a ∈ oc.head, V (instI σ a)) ∨ (∃ p ∈ oc.heq, V (instQI tr σ p)) ∨
      (∃ p ∈ oc.hne, ¬ V (instQI tr σ p)) := by
  classical
  by_cases htr : ∃ p ∈ oc.heq, TrivI σ p
  · obtain ⟨p, hp, ht⟩ := htr
    exact Or.inr (Or.inl ⟨p, hp, by rw [instQI_triv tr ht]; exact hrefl _⟩)
  push Not at htr
  let prem : IA F Con Rol Ind → IC F Con Rol Ind := fun a =>
    if h : SuppPI lr S V a then Classical.choose h else PClause.bot
  have hprem : ∀ a, (h : SuppPI lr S V a) → prem a ∈ S ∧ PMaxI lr (prem a) a ∧
      (∀ b ∈ (prem a).neg, V b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ V b := by
    intro a h
    have := Classical.choose_spec h
    simp only [prem, dif_pos h]
    exact this
  have hinj : Set.InjOn prem ↑((bodyI σ oc).filter (fun a => ¬ FreeI a)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    by_contra hne
    have h1 := hprem a (hsupp a ha.1 ha.2)
    have h2 := hprem b (hsupp b hb.1 hb.2)
    rw [hab] at h1
    exact h2.2.2.2 a h1.2.1.1 hne (hbody a ha.1)
  obtain ⟨d, hd, hdn, hdp⟩ := hhyper oc hoc σ prem
    (fun a ha hf => ⟨(hprem a (hsupp a ha hf)).1, (hprem a (hsupp a ha hf)).2.1⟩) hinj htr
  by_cases hne : ∃ p ∈ oc.hne, ¬ V (instQI tr σ p)
  · exact Or.inr (Or.inr hne)
  push Not at hne
  obtain ⟨x, hx, hVx⟩ := hsat d hd (by
    intro b hb
    rcases Finset.mem_union.1 (hdn hb) with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
        rw [Finset.mem_filter] at ha
        exact (hprem a (hsupp a ha.1 ha.2)).2.2.1 b hba
      · exact hbody b (Finset.mem_filter.1 h).1
    · simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
      exact hne p hp)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_erase] at hxa
      exact absurd hVx ((hprem a (hsupp a ha.1 ha.2)).2.2.2 x hxa.2 hxa.1)
    · simp only [List.mem_toFinset, List.mem_map] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact Or.inl ⟨a, ha, hVx⟩
  · simp only [List.mem_toFinset, List.mem_map] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact Or.inr (Or.inl ⟨p, hp, hVx⟩)

/-! ## Reading the realisation in the context's language -/

/-- Local terms of `LA` as context terms. -/
def ofNT : NT F → NX F Ind
  | .y => .y
  | .f i => .f i

/-- The realisation's atoms in the context's language. -/
def encX : XA F Con Rol Ind → IA F Con Rol Ind
  | .l (.cx B) => .p (.c B) none
  | .l (.cn B t) => .p (.c B) (some (ofNT t))
  | .l (.out R t) => .p (.o R) (some (ofNT t))
  | .l (.inn R t) => .p (.i R) (some (ofNT t))
  | .g B o => .p (.c B) (some (.o o))
  | .ro R o => .p (.o R) (some (.o o))
  | .ri R o => .p (.i R) (some (.o o))
  | .e i o => .e (some (.f i)) (some (.o o))

theorem encX_atC (B : Con) (t : NX F Ind) :
    encX (Rol := Rol) (atC B t) = .p (.c B) (some t) := by
  cases t <;> rfl

theorem encX_atO (R : Rol) (t : NX F Ind) :
    encX (Con := Con) (atO R t) = .p (.o R) (some t) := by
  cases t <;> rfl

theorem encX_atI (R : Rol) (t : NX F Ind) :
    encX (Con := Con) (atI R t) = .p (.i R) (some t) := by
  cases t <;> rfl

section Loc

variable {E : Type} {r : RealE F Con Rol Ind E} {e : E} {nf : IT F Ind → IT F Ind}
  {J : PS Con Rol → IT F Ind → Prop}

/-- The predicate symbol and term of an instance. -/
theorem instI_eq (σ : ℕ → NX F Ind) (a : OA F Con Rol) :
    (∃ B, a = .cx B ∧ instI σ a = .p (.c B) none) ∨
      ∃ q t, instI σ a = .p q (some (tgtI σ t)) ∧ a.term? = some t := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact Or.inl ⟨B, rfl, rfl⟩
  all_goals exact Or.inr ⟨_, t, rfl, rfl⟩

/-- The realisation's instance at `e` and the context's instance have the
same value, Skolem terms read through their normal forms. -/
theorem val_inst (hV : ∀ a, r.V e a ↔ val nf J (encX a))
    (hnx : ∀ i, nf (some (.f i)) = some (r.nx e i)) (hidem : ∀ u, nf (nf u) = nf u)
    (σ : ℕ → NX F Ind) (a : OA F Con Rol) :
    r.V e (r.inst e σ a) ↔ val nf J (instI σ a) := by
  have ht : ∀ t : OT F, nf (some (r.tgt e σ t)) = nf (some (tgtI σ t)) := by
    intro t
    rcases t with j | i
    · rfl
    · simp only [RealE.tgt, tgtI]
      rw [← hnx i, hidem]
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact hV _
  · rw [hV]; simp only [RealE.inst, instI, encX_atC, val]; rw [ht]
  · rw [hV]; simp only [RealE.inst, instI, encX_atO, val]; rw [ht]
  · rw [hV]; simp only [RealE.inst, instI, encX_atI, val]; rw [ht]

/-- An admissible target is a normal form. -/
theorem nf_adm (hnx : ∀ i, nf (some (.f i)) = some (r.nx e i)) (hy : nf (some .y) = some .y)
    (ho : ∀ o, nf (some (.o o)) = some (.o o)) {t : NX F Ind} (ht : r.Adm e t) :
    nf (some t) = some t := by
  rcases t with _ | j | o
  · exact hy
  · rw [hnx j, ht.1]
  · exact ho o

/-- The normal form of a guarded ontology term is its target at `e`. -/
theorem nf_tgt (hnx : ∀ i, nf (some (.f i)) = some (r.nx e i)) (hy : nf (some .y) = some .y)
    (ho : ∀ o, nf (some (.o o)) = some (.o o)) {σ : ℕ → NX F Ind} {t : OT F}
    (hadm : ∀ j, t = .z j → r.Adm e (σ j)) :
    nf (some (tgtI σ t)) = some (r.tgt e σ t) := by
  rcases t with j | i
  · exact nf_adm hnx hy ho (hadm j rfl)
  · exact hnx i

theorem val_instQI {tr : IT F Ind → ℕ} {σ : ℕ → NX F Ind} {q : OT F × OT F} :
    val nf J (instQI (Con := Con) (Rol := Rol) tr σ q) ↔
      nf (some (tgtI σ q.1)) = nf (some (tgtI σ q.2)) := by
  simp only [instQI, EqFlat.ori, val]
  split_ifs
  · exact Iff.rfl
  · exact eq_comm

/-- **`RealEOK0.loc` at `e` from the closure of `e`'s context.** -/
theorem loc_of_local {O : List (OClauseE F Con Rol)} {tr : IT F Ind → ℕ}
    {lr : Bool × IA F Con Rol Ind → ℕ} {S : Finset (IC F Con Rol Ind)}
    (hO : ∀ oc ∈ O, EShape oc)
    (hV : ∀ a, r.V e a ↔ val nf J (encX a))
    (hnx : ∀ i, nf (some (.f i)) = some (r.nx e i)) (hidem : ∀ u, nf (nf u) = nf u)
    (hx : nf none = none) (hy : nf (some .y) = some .y) (ho : ∀ o, nf (some (.o o)) = some (.o o))
    (hsat : ∀ c ∈ S, c.sat (val nf J)) (hcl : HyperClI O tr lr S)
    (hsupp : ∀ q t, nf t = t → ¬ FreeI (.p q t) → J q t → SuppPI lr S (val nf J) (.p q t))
    (hdne : ∀ oc ∈ O, ∀ p ∈ oc.hne, ∀ σ : ℕ → NX F Ind,
      (∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm e (σ j)) →
      r.tgt e σ p.1 ≠ r.tgt e σ p.2 → r.den e (r.tgt e σ p.1) ≠ r.den e (r.tgt e σ p.2)) :
    ∀ oc ∈ O, ∀ σ : ℕ → NX F Ind,
      (∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm e (σ j)) →
      (∀ a ∈ oc.body, r.V e (r.inst e σ a)) →
        (∃ a ∈ oc.head, r.V e (r.inst e σ a)) ∨
        (∃ q ∈ oc.heq, r.den e (r.tgt e σ q.1) = r.den e (r.tgt e σ q.2)) ∨
        (∃ q ∈ oc.hne, r.den e (r.tgt e σ q.1) ≠ r.den e (r.tgt e σ q.2)) := by
  intro oc hoc σ hadm hb
  have hsh := hO oc hoc
  -- the targets of guarded variables are admissible
  have hadmA : ∀ a ∈ oc.body ++ oc.head, ∀ j, a.term? = some (.z j) → r.Adm e (σ j) :=
    fun a ha j hj => hadm j (hsh.grd a ha j hj)
  have hadmQ : ∀ q ∈ oc.heq ++ oc.hne, ∀ t, (t = q.1 ∨ t = q.2) → ∀ j, t = .z j →
      r.Adm e (σ j) := by
    intro q hq t ht j hj
    subst hj
    exact hadm j (hsh.grdq q hq j (ht.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))
  have hbody : ∀ a ∈ bodyI σ oc, val nf J a := by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact (val_inst hV hnx hidem σ b).1 (hb b hb')
  have hsp : ∀ a ∈ bodyI σ oc, ¬ FreeI a → SuppPI lr S (val nf J) a := by
    intro a ha hf
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    have hv := hbody _ ha
    rcases instI_eq σ b with ⟨B, rfl, he⟩ | ⟨q, t, he, hterm⟩
    · rw [he] at hf hv ⊢
      simp only [val, hx] at hv
      exact hsupp _ _ hx hf hv
    · rw [he] at hf hv ⊢
      simp only [val] at hv
      have hnoF := hsh.noFb b hb'
      rcases t with j | i
      · have hn := nf_adm hnx hy ho (hadmA b (List.mem_append_left _ hb') j hterm)
        simp only [tgtI] at hn hv hf ⊢
        rw [hn] at hv
        exact hsupp _ _ hn hf hv
      · simp [OA.hasF, hterm] at hnoF
  rcases hyper_localI hcl (fun a => by simp [val]) hsat hoc σ hsp hbody with
    ⟨a, ha, hva⟩ | ⟨p, hp, hvp⟩ | ⟨p, hp, hvp⟩
  · exact Or.inl ⟨a, ha, (val_inst hV hnx hidem σ a).2 hva⟩
  · refine Or.inr (Or.inl ⟨p, hp, ?_⟩)
    rw [val_instQI] at hvp
    have h1 := nf_tgt hnx hy ho (t := p.1) (fun j hj =>
      hadmQ p (List.mem_append_left _ hp) _ (Or.inl rfl) j hj)
    have h2 := nf_tgt hnx hy ho (t := p.2) (fun j hj =>
      hadmQ p (List.mem_append_left _ hp) _ (Or.inr rfl) j hj)
    rw [h1, h2] at hvp
    rw [Option.some.inj hvp]
  · refine Or.inr (Or.inr ⟨p, hp, ?_⟩)
    rw [val_instQI] at hvp
    have h1 := nf_tgt hnx hy ho (t := p.1) (fun j hj =>
      hadmQ p (List.mem_append_right _ hp) _ (Or.inl rfl) j hj)
    have h2 := nf_tgt hnx hy ho (t := p.2) (fun j hj =>
      hadmQ p (List.mem_append_right _ hp) _ (Or.inr rfl) j hj)
    rw [h1, h2] at hvp
    exact hdne oc hoc p hp σ hadm (fun h => hvp (by rw [h]))

end Loc

/-! ## The candidate model of the context -/

/-- A productive clause in `EqPred`'s sense is one in `PMaxI`'s sense. -/
theorem suppPI_of_supp {tr : IT F Ind → ℕ} {lr : Bool × IA F Con Rol Ind → ℕ}
    (hord : OrdOK tr lr) {S : Finset (IC F Con Rol Ind)} {nf : IT F Ind → IT F Ind}
    {J : PS Con Rol → IT F Ind → Prop} {q : PS Con Rol} {u : IT F Ind}
    (h : EqPred.Supp lr S nf J q u) : SuppPI lr S (val nf J) (.p q u) := by
  obtain ⟨c, hc, hsm, hneg, hpos⟩ := h
  refine ⟨c, hc, ⟨hsm.1, fun b hb hne => hsm.2.2 b (mem_lits.2 (Or.inr hb)) hne,
    fun s t hst => ?_⟩, hneg, hpos⟩
  have := lev_le_of_smax hord hsm (.e s t) (Finset.mem_union_left _ hst)
  exact hord.ep false true s t q u this

/-- **The candidate model of a context with individuals** (`pred_model_red`):
a context closed under Eq and Factor, with negative predicate atoms only over
interface terms (rank below `k₀`: the individuals, and `x`, `y` below a child's
root) and interface values `J₀` satisfying the interface clauses, has a
normal-form map fixing the interface and a valuation satisfying every clause,
with a productive clause for every true atom over an irreducible term above
the interface. -/
theorem local_model [Fintype (IT F Ind)] {tr : IT F Ind → ℕ}
    {lr : Bool × IA F Con Rol Ind → ℕ} {S : Finset (IC F Con Rol Ind)} (hord : OrdOK tr lr)
    (hor : ∀ c ∈ S, ∀ a b, MA.e a b ∈ c.neg ∪ c.pos → tr b < tr a) {k₀ : ℕ}
    (hnegp : ∀ c ∈ S, ∀ q u, MA.p q u ∈ c.neg → tr u < k₀) (hcl : EqPred.Closed tr lr S)
    {J₀ : PS Con Rol → IT F Ind → Prop}
    (hint : ∀ c ∈ S, (∀ a ∈ c.neg ∪ c.pos, lev tr a < k₀) → c.sat (val id J₀)) :
    ∃ (nf : IT F Ind → IT F Ind) (J : PS Con Rol → IT F Ind → Prop), (∀ u, nf (nf u) = nf u) ∧
      (∀ u, tr u < k₀ → nf u = u) ∧ (∀ q u, tr u < k₀ → (J q u ↔ J₀ q u)) ∧
      (∀ c ∈ S, c.sat (val nf J)) ∧
      (∀ q u, k₀ ≤ tr u → nf u = u → J q u → SuppPI lr S (val nf J) (.p q u)) := by
  obtain ⟨nf, J, hid, -, hlow, hj, hsat, hsupp, -⟩ := pred_model_red hord hor hnegp hcl hint
  exact ⟨nf, J, hid, hlow, hj, hsat, fun q u h1 h2 h3 => suppPI_of_supp hord (hsupp q u h1 h2 h3)⟩

/-- **`loc` from a closed context.**  If the realisation reads `e`'s
valuation and normal forms off the candidate model of `local_model` (here:
any `(nf, J)` with its properties), the individuals lie in the interface and
the interface atoms over `x` and `y` have productive clauses, then `loc`
holds at `e`. -/
theorem loc_of_closed {E : Type} {r : RealE F Con Rol Ind E} {e : E}
    {O : List (OClauseE F Con Rol)} {tr : IT F Ind → ℕ} {lr : Bool × IA F Con Rol Ind → ℕ}
    {S : Finset (IC F Con Rol Ind)} {k₀ : ℕ} {nf : IT F Ind → IT F Ind}
    {J : PS Con Rol → IT F Ind → Prop} (hO : ∀ oc ∈ O, EShape oc)
    (hid : ∀ u, nf (nf u) = nf u) (hlow : ∀ u, tr u < k₀ → nf u = u)
    (hsat : ∀ c ∈ S, c.sat (val nf J))
    (hsuppH : ∀ q u, k₀ ≤ tr u → nf u = u → J q u → SuppPI lr S (val nf J) (.p q u))
    (hko : ∀ o, tr (some (.o o)) < k₀) (hx : nf none = none) (hy : nf (some .y) = some .y)
    (hsuppL : ∀ q u, tr u < k₀ → ¬ FreeI (.p q u) → J q u → SuppPI lr S (val nf J) (.p q u))
    (hcl : HyperClI O tr lr S)
    (hV : ∀ a, r.V e a ↔ val nf J (encX a)) (hnx : ∀ i, nf (some (.f i)) = some (r.nx e i))
    (hdne : ∀ oc ∈ O, ∀ p ∈ oc.hne, ∀ σ : ℕ → NX F Ind,
      (∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm e (σ j)) →
      r.tgt e σ p.1 ≠ r.tgt e σ p.2 → r.den e (r.tgt e σ p.1) ≠ r.den e (r.tgt e σ p.2)) :
    ∀ oc ∈ O, ∀ σ : ℕ → NX F Ind,
      (∀ j, (∃ g ∈ oc.body, g.guards j) → r.Adm e (σ j)) →
      (∀ a ∈ oc.body, r.V e (r.inst e σ a)) →
        (∃ a ∈ oc.head, r.V e (r.inst e σ a)) ∨
        (∃ q ∈ oc.heq, r.den e (r.tgt e σ q.1) = r.den e (r.tgt e σ q.2)) ∨
        (∃ q ∈ oc.hne, r.den e (r.tgt e σ q.1) ≠ r.den e (r.tgt e σ q.2)) := by
  refine loc_of_local hO hV hnx hid hx hy (fun o => hlow _ (hko o)) hsat hcl
    (fun q u hn hf hj => ?_) hdne
  rcases lt_or_ge (tr u) k₀ with h | h
  · exact hsuppL q u h hf hj
  · exact hsuppH q u h hn hj

/-! ## Non-vacuity -/

namespace NV

inductive C5 | a | b | d
  deriving DecidableEq
inductive R5 | r | s
  deriving DecidableEq

abbrev T5 := IT (Fin 3) Unit
abbrev A5 := IA (Fin 3) C5 R5 Unit

def tf (i : Fin 3) : T5 := some (.f i)
def tO : T5 := some (.o ())

/-- `Functional(r)`: `r(x, z₀) ∧ r(x, z₁) → z₁ ≈ z₀`. -/
def oc1 : OClauseE (Fin 3) C5 R5 := ⟨[.out .r (.z 0), .out .r (.z 1)], [], [(.z 1, .z 0)], []⟩
/-- `∃s.B ⊑ D`: `s(x, z₀) ∧ B(z₀) → D(x)`. -/
def oc2 : OClauseE (Fin 3) C5 R5 := ⟨[.out .s (.z 0), .cn .b (.z 0)], [.cx .d], [], []⟩
def O5 : List (OClauseE (Fin 3) C5 R5) := [oc1, oc2]

/-- Term ranks: the individual, `y`, `x`, then `f₀ < f₁ < f₂`. -/
def trk5 : T5 → ℕ
  | some (.o _) => 0
  | some .y => 1
  | none => 2
  | some (.f i) => 3 + i.val

def lr5 : Bool × A5 → ℕ := fun _ => 0

def aA : A5 := .p (.c .a) none
def aD : A5 := .p (.c .d) none
def aR0 : A5 := .p (.o .r) (tf 0)
def aSo : A5 := .p (.o .s) tO
def aBo : A5 := .p (.c .b) tO
def aRo : A5 := .p (.o .r) tO
def e10 : A5 := .e (tf 1) (tf 0)
def e2o : A5 := .e (tf 2) tO
def e0o : A5 := .e (tf 0) tO

def c1 : IC (Fin 3) C5 R5 Unit := ⟨∅, {aA}⟩
def c2 : IC (Fin 3) C5 R5 Unit := ⟨{aA}, {aR0}⟩
def c3 : IC (Fin 3) C5 R5 Unit := ⟨{aA}, {e10}⟩
def c4 : IC (Fin 3) C5 R5 Unit := ⟨{aA}, {aSo}⟩
def c5 : IC (Fin 3) C5 R5 Unit := ⟨{aSo, aBo}, {aD}⟩
def c6 : IC (Fin 3) C5 R5 Unit := ⟨{aA}, {e2o}⟩
def c7 : IC (Fin 3) C5 R5 Unit := ⟨{aA, aRo}, {e0o}⟩

/-- The context of an `A`-element after Hyper and Eq: two `r`-successors
merged by the functionality (`f₁ ≈ f₀`, `r(x, f₁)` rewritten away), the
successor `f₂` caught by the nominal (`f₂ ≈ o`, its `s`-edge rewritten to the
ground role atom `s(x, o)`), Hyper with `∃s.B ⊑ D` at the individual with the
ground body atoms kept (`c5`), and Hyper with the functionality at `(o, f₀)`
(`c7`). -/
def S5 : Finset (IC (Fin 3) C5 R5 Unit) := {c1, c2, c3, c4, c5, c6, c7}

def nf5 (t : T5) : T5 := if t = tf 1 then tf 0 else if t = tf 2 then tO else t

def J5 (q : PS C5 R5) (t : T5) : Prop :=
  (q = .c .a ∧ t = none) ∨ (q = .o .r ∧ t = tf 0) ∨ (q = .o .s ∧ t = tO) ∨
    (q = .c .b ∧ t = tO) ∨ (q = .c .d ∧ t = none)

def nx5 (i : Fin 3) : NX (Fin 3) Unit := if i = 1 then .f 0 else if i = 2 then .o () else .f i

/-- The realisation read off the context (one element). -/
def r5 : RealE (Fin 3) C5 R5 Unit Unit where
  V _ a := val nf5 J5 (encX a)
  nx _ i := nx5 i
  next _ _ := ()
  par _ := ()
  ind _ := ()
  gc B _ := B = .b
  gr _ _ _ := False

theorem eshape5 : ∀ oc ∈ O5, EShape oc := by
  intro oc hoc
  simp only [O5, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha; simp only [oc1, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> rfl
    · intro a ha j hj
      simp only [oc1, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> simp only [OA.term?, Option.some.injEq, OT.z.injEq] at hj <;>
        subst hj
      · exact ⟨.out .r (.z 0), by simp [oc1], rfl⟩
      · exact ⟨.out .r (.z 1), by simp [oc1], rfl⟩
    · intro q hq j hj
      simp only [oc1, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      simp only [OT.z.injEq] at hj
      rcases hj with rfl | rfl
      · exact ⟨.out .r (.z 1), by simp [oc1], rfl⟩
      · exact ⟨.out .r (.z 0), by simp [oc1], rfl⟩
    · intro a ha b hb j hja hjb
      simp only [oc1, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [OA.guards] at hja hjb <;>
        first | rfl | omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha; simp only [oc2, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> rfl
    · intro a ha j hj
      simp only [oc2, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp only [OA.term?, Option.some.injEq, OT.z.injEq,
        reduceCtorEq] at hj
      all_goals subst hj; exact ⟨.out .s (.z 0), by simp [oc2], rfl⟩
    · intro q hq; simp [oc2] at hq
    · intro a ha b hb j hja hjb
      simp only [oc2, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [OA.guards] at hja hjb <;>
        rfl

theorem nf5_f (i : Fin 3) : nf5 (some (.f i)) = some (r5.nx () i) := by
  fin_cases i <;> decide

theorem nf5_idem (u : T5) : nf5 (nf5 u) = nf5 u := by
  unfold nf5
  by_cases h1 : u = tf 1
  · subst h1; decide
  by_cases h2 : u = tf 2
  · subst h2; decide
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

theorem nf5_o (o : Unit) : nf5 (some (.o o)) = some (.o o) := by
  cases o; decide

theorem sat5 : ∀ c ∈ S5, c.sat (val nf5 J5) := by
  intro c hc
  simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro hb
  · exact ⟨aA, by simp [c1], Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨aR0, by simp [c2], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨e10, by simp [c3], rfl⟩
  · exact ⟨aSo, by simp [c4], Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨aD, by simp [c5], Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · exact ⟨e2o, by simp [c6], rfl⟩
  · exact absurd (hb aRo (by simp [c7])) (by
      simp [val, aRo, J5, nf5, tO, tf])

/-- A non-free head atom of a clause of `S5` is `A(x)`, `r(x, f₀)` or `D(x)`
(or an equation). -/
theorem pos5 {c : IC (Fin 3) C5 R5 Unit} (hc : c ∈ S5) {q : PS C5 R5} {t : T5}
    (h : MA.p q t ∈ c.pos) : (q = .c .a ∧ t = none ∧ c = c1) ∨ (q = .o .r ∧ t = tf 0 ∧ c = c2) ∨
      (q = .o .s ∧ t = tO) ∨ (q = .c .d ∧ t = none) := by
  simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [c1, c2, c3, c4, c5, c6, c7, aA, aR0, e10, aSo, aD, e2o, e0o] at h
  · exact Or.inl ⟨h.1, h.2, rfl⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem hcl5 : HyperClI O5 trk5 lr5 S5 := by
  intro oc hoc σ prem hprem hinj htr
  simp only [O5, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl
  · -- the functionality: each neighbour is the individual or `f₀`
    have key : ∀ j, j = 0 ∨ j = 1 →
        σ j = .o () ∨ (σ j = .f 0 ∧ prem (.p (.o .r) (some (.f 0))) = c2) := by
      intro j hj
      have hmem : (MA.p (.o .r) (some (σ j)) : A5) ∈ bodyI σ oc1 := by
        rcases hj with rfl | rfl <;> simp [bodyI, oc1, instI, tgtI]
      rcases hσ : σ j with _ | k | u
      · exfalso
        obtain ⟨hS, hM⟩ := hprem _ hmem (by rw [hσ]; simp [FreeI])
        rw [hσ] at hS hM
        rcases pos5 hS hM.1 with h | h | h | h <;> simp [tf, tO] at h
      · obtain ⟨hS, hM⟩ := hprem _ hmem (by rw [hσ]; simp [FreeI])
        rw [hσ] at hS hM
        rcases pos5 hS hM.1 with h | h | h | h <;> simp [tf, tO] at h
        obtain ⟨rfl, h2⟩ := h
        exact Or.inr ⟨rfl, h2⟩
      · exact Or.inl (by cases u; rfl)
    have hne := htr (.z 1, .z 0) (by simp [oc1])
    simp only [TrivI, tgtI] at hne
    rcases key 0 (Or.inl rfl) with h0 | ⟨h0, hp⟩ <;> rcases key 1 (Or.inr rfl) with h1 | ⟨h1, hp'⟩
    · exact absurd (h1.trans h0.symm) hne
    · have hmB : (MA.p (.o .r) (some (.f 0)) : A5) ∈ bodyI σ oc1 := by
        simp [bodyI, oc1, instI, tgtI, h1]
      have hmO : (MA.p (.o .r) (some (.o ())) : A5) ∈ bodyI σ oc1 := by
        simp [bodyI, oc1, instI, tgtI, h0]
      refine ⟨c7, by simp [S5], ?_, ?_⟩
      · intro b hb
        simp only [c7, aA, aRo, tO, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
            ⟨_, Finset.mem_filter.2 ⟨hmB, id⟩, by rw [hp']; simp [c2, aA]⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmO, trivial⟩))
      · intro b hb
        simp only [c7, e0o, Finset.mem_singleton] at hb
        subst hb
        exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨(.z 1, .z 0),
          by simp [oc1], by simp [instQI, tgtI, h0, h1, EqFlat.ori, trk5, tf, tO]⟩))
    · have hmB : (MA.p (.o .r) (some (.f 0)) : A5) ∈ bodyI σ oc1 := by
        simp [bodyI, oc1, instI, tgtI, h0]
      have hmO : (MA.p (.o .r) (some (.o ())) : A5) ∈ bodyI σ oc1 := by
        simp [bodyI, oc1, instI, tgtI, h1]
      refine ⟨c7, by simp [S5], ?_, ?_⟩
      · intro b hb
        simp only [c7, aA, aRo, tO, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
            ⟨_, Finset.mem_filter.2 ⟨hmB, id⟩, by rw [hp]; simp [c2, aA]⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmO, trivial⟩))
      · intro b hb
        simp only [c7, e0o, Finset.mem_singleton] at hb
        subst hb
        exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨(.z 1, .z 0),
          by simp [oc1], by simp [instQI, tgtI, h0, h1, EqFlat.ori, trk5, tf, tO]⟩))
    · exact absurd (h1.trans h0.symm) hne
  · -- `∃s.B ⊑ D`: the neighbour is the individual
    have hmem : (MA.p (.o .s) (some (σ 0)) : A5) ∈ bodyI σ oc2 := by simp [bodyI, oc2, instI, tgtI]
    have h0 : σ 0 = .o () := by
      rcases hσ : σ 0 with _ | k | u
      · obtain ⟨hS, hM⟩ := hprem _ hmem (by rw [hσ]; simp [FreeI])
        rw [hσ] at hS hM
        rcases pos5 hS hM.1 with h | h | h | h <;> simp [tf, tO] at h
      · obtain ⟨hS, hM⟩ := hprem _ hmem (by rw [hσ]; simp [FreeI])
        rw [hσ] at hS hM
        rcases pos5 hS hM.1 with h | h | h | h <;> simp [tf, tO] at h
      · cases u; rfl
    have hmS : (MA.p (.o .s) (some (.o ())) : A5) ∈ bodyI σ oc2 := by
      simp [bodyI, oc2, instI, tgtI, h0]
    have hmB : (MA.p (.c .b) (some (.o ())) : A5) ∈ bodyI σ oc2 := by
      simp [bodyI, oc2, instI, tgtI, h0]
    refine ⟨c5, by simp [S5], ?_, ?_⟩
    · intro b hb
      simp only [c5, aSo, aBo, tO, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmS, trivial⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hmB, trivial⟩))
    · intro b hb
      simp only [c5, aD, Finset.mem_singleton] at hb
      subst hb
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [oc2, instI]))

theorem supp5 : ∀ q t, nf5 t = t → ¬ FreeI (.p q t) → J5 q t →
    SuppPI lr5 S5 (val nf5 J5) (.p q t) := by
  intro q t _ hf hj
  have hA : val nf5 J5 aA := Or.inl ⟨rfl, rfl⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c1, by simp [S5], ⟨by simp [c1, aA], fun b hb hne => by simp [c1] at hb; exact absurd hb hne,
      fun s t h => by simp [c1] at h⟩, fun b hb => by simp [c1] at hb, fun b hb hne => by
        simp [c1] at hb; exact absurd hb hne⟩
  · exact ⟨c2, by simp [S5], ⟨by simp [c2, aR0], fun b hb hne => by simp [c2] at hb; exact absurd hb hne,
      fun s t h => by simp [c2, aA] at h⟩, fun b hb => by simp [c2] at hb; subst hb; exact hA,
      fun b hb hne => by simp [c2] at hb; exact absurd hb hne⟩
  · exact absurd trivial hf
  · exact absurd trivial hf
  · refine ⟨c5, by simp [S5], ⟨by simp [c5, aD], fun b hb hne => by simp [c5] at hb; exact absurd hb hne,
      fun s t h => by simp [c5, aSo, aBo] at h⟩, fun b hb => ?_, fun b hb hne => by
        simp [c5] at hb; exact absurd hb hne⟩
    simp only [c5, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))

/-- **Non-vacuity of `loc_of_local`**: every hypothesis holds on the context
`S5` (a merge `f₁ ≈ f₀`, a successor caught by the nominal, a ground role
atom), and `loc` at the individual as neighbour gives `D(x)`. -/
theorem nv_loc_ind : r5.V () (.l (.cx .d)) ∧ r5.nx () 1 = .f 0 ∧ r5.nx () 2 = .o () ∧
    r5.V () (.ro .s ()) ∧ r5.V () (.g .b ()) := by
  have hbody : ∀ a ∈ oc2.body, r5.V () (r5.inst () (fun _ => .o ()) a) := by
    intro a ha
    simp only [oc2, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
  have hloc := loc_of_local eshape5 (r := r5) (e := ()) (tr := trk5) (lr := lr5) (S := S5)
    (fun a => Iff.rfl) nf5_f nf5_idem (by decide) (by decide) nf5_o sat5 hcl5 supp5
    (fun oc hoc p hp => by
      simp only [O5, List.mem_cons, List.mem_nil_iff, or_false] at hoc
      rcases hoc with rfl | rfl <;> simp [oc1, oc2] at hp)
  rcases hloc oc2 (by simp [O5]) (fun _ => .o ()) (fun _ _ => trivial) hbody with
    ⟨a, ha, hv⟩ | ⟨q, hq, _⟩ | ⟨q, hq, _⟩
  · simp only [oc2, List.mem_cons, List.mem_nil_iff, or_false] at ha
    subst ha
    exact ⟨hv, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))⟩
  · simp [oc2] at hq
  · simp [oc2] at hq

/-! ### `local_model` on a context with a caught successor -/

deriving instance Fintype for ContextCalculus.CBAlg.Redirect.NX

abbrev T6 := IT (Fin 1) Unit
abbrev A6 := IA (Fin 1) Unit Empty Unit

/-- Ranks: the individual, `y`, `x`, `f₀`. -/
def tr6 : T6 → ℕ
  | some (.o _) => 0
  | some .y => 1
  | none => 2
  | some (.f _) => 3

def lr6 : Bool × A6 → ℕ
  | (b, .e a c) => 100 * tr6 a + (if b then 0 else 50) + tr6 c
  | (_, .p _ u) => 100 * tr6 u + 70

def f6 : T6 := some (.f 0)
def o6 : T6 := some (.o ())

/-- `→ f₀ ≈ o` (the successor caught by the nominal), `→ B(f₀)` and its
rewrite `→ B(o)`. -/
def S6 : Finset (IC (Fin 1) Unit Empty Unit) :=
  {⟨∅, {.e f6 o6}⟩, ⟨∅, {.p (.c ()) f6}⟩, ⟨∅, {.p (.c ()) o6}⟩}

theorem tr6_inj : Function.Injective tr6 := by
  intro a b h
  rcases a with _ | _ | i | u <;> rcases b with _ | _ | j | v <;> simp [tr6] at h ⊢ <;>
    exact Subsingleton.elim _ _

theorem ord6 : OrdOK tr6 lr6 := by
  refine ⟨⟨tr6_inj, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold EqPred.flr) <;> unfold lr6 <;> decide

theorem S6_neg {c : IC (Fin 1) Unit Empty Unit} (hc : c ∈ S6) : c.neg = ∅ := by
  simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

theorem S6_e {c : IC (Fin 1) Unit Empty Unit} (hc : c ∈ S6) {a b : T6}
    (h : MA.e a b ∈ c.pos) : a = f6 ∧ b = o6 ∧ c = ⟨∅, {.e f6 o6}⟩ := by
  simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp at h
  exact ⟨h.1, h.2, rfl⟩

theorem S6_p {c : IC (Fin 1) Unit Empty Unit} (hc : c ∈ S6) {q : PS Unit Empty}
    (h : MA.p q f6 ∈ c.pos) : c = ⟨∅, {.p (.c ()) f6}⟩ := by
  simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp [f6, o6] at h
  rfl

theorem S6_closed : EqPred.Closed tr6 lr6 S6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    have e₀ := S6_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have e := S6_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    exact absurd (e.2.1.trans e₀.2.1.symm) hne
  · intro c₀ h₀ c h s t u hM₀ hM
    have hn := ((EqPred.mem_mlits.1 hM.1).resolve_left (by simp)).2
    rw [S6_neg h] at hn; simp at hn
  · intro c h s t t' hM ht' hne
    have e := S6_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    have e' := S6_e h ht'
    exact absurd (e'.2.1.trans e.2.1.symm) hne
  · intro c₀ h₀ c h s t q hM₀ hM
    obtain ⟨rfl, rfl, rfl⟩ := S6_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    obtain rfl := S6_p h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    have hq : q = .c () := by
      have := ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
      simpa [f6] using this
    subst hq
    exact Or.inl ⟨⟨∅, {.p (.c ()) o6}⟩, by simp [S6], by simp, by simp [EqPred.supR]⟩

/-- **Non-vacuity of `local_model`**: on the context `S6` (individual below
the interface bound `k₀ = 1`) the candidate model sends the caught successor
`f₀` to the individual and makes `B(o)` true. -/
theorem nv_local_model : ∃ (nf : T6 → T6) (J : PS Unit Empty → T6 → Prop),
    nf f6 = o6 ∧ J (.c ()) o6 := by
  obtain ⟨nf, J, -, hlow, hj, hsat, -⟩ := local_model (k₀ := 1) (J₀ := fun _ _ => True) ord6
    (fun c hc a b hab => by
      rw [S6_neg hc, Finset.empty_union] at hab
      obtain ⟨rfl, rfl, -⟩ := S6_e hc hab; decide)
    (fun c hc q u h => by rw [S6_neg hc] at h; simp at h)
    S6_closed
    (fun c hc hlev => by
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact absurd (hlev (.e f6 o6) (by simp)) (by decide)
      · exact absurd (hlev (.p (.c ()) f6) (by simp)) (by decide)
      · intro _; exact ⟨.p (.c ()) o6, by simp, trivial⟩)
  have ho : nf o6 = o6 := hlow o6 (by decide)
  obtain ⟨a, ha, hat⟩ := hsat ⟨∅, {.e f6 o6}⟩ (by simp [S6]) (by simp)
  simp only [Finset.mem_singleton] at ha
  subst ha
  simp only [val] at hat
  exact ⟨nf, J, hat.trans ho, (hj _ o6 (by decide)).2 trivial⟩

/-- **Non-vacuity of `loc_of_closed`** on the context `S5` with the
individual as the interface (`k₀ = 1`). -/
theorem nv_loc_closed : ∀ oc ∈ O5, ∀ σ : ℕ → NX (Fin 3) Unit,
    (∀ j, (∃ g ∈ oc.body, g.guards j) → r5.Adm () (σ j)) →
    (∀ a ∈ oc.body, r5.V () (r5.inst () σ a)) →
      (∃ a ∈ oc.head, r5.V () (r5.inst () σ a)) ∨
      (∃ q ∈ oc.heq, r5.den () (r5.tgt () σ q.1) = r5.den () (r5.tgt () σ q.2)) ∨
      (∃ q ∈ oc.hne, r5.den () (r5.tgt () σ q.1) ≠ r5.den () (r5.tgt () σ q.2)) :=
  loc_of_closed (k₀ := 1) (tr := trk5) (lr := lr5) (S := S5) eshape5 nf5_idem
    (fun u hu => by
      rcases u with _ | _ | _ | u <;> simp [trk5] at hu
      exact nf5_o u)
    sat5 (fun q u hk hn hj => supp5 q u hn (by
      rcases u with _ | _ | _ | u <;> simp [FreeI, trk5] at hk ⊢) hj)
    (fun _ => by simp [trk5]) (by decide) (by decide)
    (fun q u hu hf _ => by
      rcases u with _ | _ | _ | u <;> simp [trk5] at hu
      exact absurd trivial hf)
    hcl5 (fun _ => Iff.rfl) nf5_f
    (fun oc hoc p hp => by
      simp only [O5, List.mem_cons, List.mem_nil_iff, or_false] at hoc
      rcases hoc with rfl | rfl <;> simp [oc1, oc2] at hp)

end NV

end ContextCalculus.CBAlg.EqLocalInd
