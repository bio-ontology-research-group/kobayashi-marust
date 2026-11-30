import ContextCalculus.CBAlg.GroundEqNHyp
import ContextCalculus.CBAlg.GroundEqNOwner

/-!
# H5 (d): ground clauses with hypotheses from other contexts

KM's ground context is also the *target* of edges from successor contexts:
a successor context of `f_k(o)` offers an atom `B(y)` about its predecessor
to the ground context, which adds the hypothesis clause `B(o) → B(o)` and
derives consequences under it (`B(o) → Q(o)`), to be returned by r-Pred.
In 65 of 991 single-thread merge runs (docs/CB-ALGORITHM-PROOF.md section
4.56, forty-fourth session, run `rnd2/g265`) the ground state holds such
clauses; `GroundEqNK.KShapeN.nopred` ("no atom in a body") excludes them.

The candidate model does not need them.  Every rule of the ground context
(Eq into equations, inequations and atoms, Factor, Hyper, Pred) keeps every
body atom of its premises, so a clause without body atoms is derived from
premises without body atoms, and a subsumer of a clause without body atoms
has none either.  Hence the **body-free part** `noBody KS` of a closed state
is closed again, and the merged candidate model is built on it:

* `kclosedC_noBody`, `khyp_noBody`, `kforest_noBody`, `jinv_noBody`: the
  closure conditions (Eq, Hyper, the exchange with successor contexts) and
  the justification invariant pass from `KS` to `noBody KS`;
  `kshapeN_noBody`: the shape `KShapeH` (`KShapeN` without `nopred`) of `KS`
  gives `KShapeN` of `noBody KS`;
* **`km_model_nH`**, **`km_geq_hyperNH`**, **`owner_repH`**: `km_model_n`,
  `km_geq_hyperN` and `owner_rep` for a state **with** hypothesis clauses:
  every clause without body atoms is true, productive clauses and
  productive equations come from the body-free part, every ontology clause
  with a Skolem-free body holds at every individual element, and Skolem
  terms of a representative keep their owner.  The hypothesis clauses need
  not be true in this model (their consequences are the business of the
  context that offered the hypothesis).

The closure hypotheses are asked of `noBody KS` (weaker than of `KS`: the
engine need not close the hypothesis clauses for this model).
-/

namespace ContextCalculus.CBAlg.GroundEqNBody

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground GroundEq
  GroundEqKM GroundEqC GroundEqN GroundEqNK GroundEqNHyp GroundEqMerge GroundEqJust
  GroundEqNOwner GroundEqForest

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- No ground atom in the body (equations may occur there). -/
def NoBody (c : KC F Con Rol Ind) : Prop := ∀ x, KA.a x ∉ c.neg

open Classical in
/-- The body-free part of a ground state. -/
noncomputable def noBody (KS : Finset (KC F Con Rol Ind)) : Finset (KC F Con Rol Ind) :=
  KS.filter NoBody

theorem mem_noBody {KS : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind} :
    c ∈ noBody KS ↔ c ∈ KS ∧ NoBody c := by
  classical
  unfold noBody; exact Finset.mem_filter

theorem noBody_sub (KS : Finset (KC F Con Rol Ind)) : noBody KS ⊆ KS :=
  fun _ h => (mem_noBody.1 h).1

theorem noBody_of_sub {c d : KC F Con Rol Ind} (h : d.neg ⊆ c.neg) (hc : NoBody c) : NoBody d :=
  fun x hx => hc x (h hx)

/-- A subsumer of a body-free clause is body-free. -/
theorem subsumed_noBody {KS : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind}
    (h : SubsumedK c KS) (hc : NoBody c) : SubsumedK c (noBody KS) := by
  obtain ⟨d, hd, hn, hp⟩ := h
  exact ⟨d, mem_noBody.2 ⟨hd, noBody_of_sub hn hc⟩, hn, hp⟩

theorem subsumedK_mono {KS KS' : Finset (KC F Con Rol Ind)} {c : KC F Con Rol Ind}
    (hK : KS ⊆ KS') (h : SubsumedK c KS) : SubsumedK c KS' := by
  obtain ⟨d, hd, hn, hp⟩ := h
  exact ⟨d, hK hd, hn, hp⟩

/-! ## The rules keep body atoms -/

section Rules

variable {tr : GT F Ind → ℕ}

theorem oriK_ne_a (s t : GT F Ind) (x : GA F Con Rol Ind) : KA.a x ≠ oriK tr s t := by
  simp [oriK]

theorem noBody_supPK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t u : GT F Ind) :
    NoBody (supPK tr c₀ c s t u) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · exact h x h'

theorem noBody_supNK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t u : GT F Ind) :
    NoBody (supNK tr c₀ c s t u) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · split_ifs at h' with hut
    · exact h x (Finset.mem_of_mem_erase h')
    · rcases Finset.mem_insert.1 h' with h'' | h''
      · exact oriK_ne_a _ _ x h''
      · exact h x (Finset.mem_of_mem_erase h'')

theorem noBody_factK {c : KC F Con Rol Ind} (h : NoBody c) (s t t' : GT F Ind) :
    NoBody (factK tr c s t t') := by
  intro x hx
  rcases Finset.mem_insert.1 hx with h' | h'
  · exact oriK_ne_a _ _ x h'
  · exact h x h'

theorem noBody_supRK {c₀ c : KC F Con Rol Ind} (h₀ : NoBody c₀) (h : NoBody c) (s t : GT F Ind)
    (y : GA F Con Rol Ind) : NoBody (supRK c₀ c s t y) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · exact h₀ x h'
  · exact h x h'

theorem noBody_hypResK {o : Ind} {σ : ℕ → GT F Ind} {oc : OClauseE F Con Rol}
    {prem : OA F Con Rol → KC F Con Rol Ind} (h : ∀ a ∈ oc.body, NoBody (prem a)) :
    NoBody (hypResK tr o σ oc prem) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h' | h'
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h'
    exact h a (List.mem_toFinset.1 ha) x hxa
  · obtain ⟨q, -, hq⟩ := List.mem_map.1 (List.mem_toFinset.1 h')
    exact oriK_ne_a _ _ x hq.symm

theorem noBody_predK {o : Ind} {k : F} {c : EqGlobal.GC F Con Rol} {K : Finset (GroundEqForest.LA F Con Rol)}
    {prem : GroundEqForest.LA F Con Rol → KC F Con Rol Ind} (h : ∀ a ∈ c.neg ∪ K, NoBody (prem a)) :
    NoBody (predK o k c K prem) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
  exact h a ha x hxa

end Rules

/-! ## The closure conditions pass to the body-free part -/

section Closure

variable {tr : GT F Ind → ℕ} {lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ}
  {KS : Finset (KC F Con Rol Ind)}

/-- **KM's Eq rules keep the body-free part closed.** -/
theorem kclosedC_noBody (h : KClosedC tr lr KS) : KClosedC tr lr (noBody KS) := by
  refine ⟨fun c₀ h₀ c hc s t u m₀ m hne => ?_, fun c₀ h₀ c hc s t u m₀ m => ?_,
    fun c hc s t t' m hm hne => ?_, fun c₀ h₀ c hc s t x m₀ m hon => ?_⟩
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supP c₀ h₀.1 c hc.1 s t u m₀ m hne) (noBody_supPK h₀.2 hc.2 s t u)
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supN c₀ h₀.1 c hc.1 s t u m₀ m) (noBody_supNK h₀.2 hc.2 s t u)
  · rw [mem_noBody] at hc
    exact subsumed_noBody (h.fact c hc.1 s t t' m hm hne) (noBody_factK hc.2 s t t')
  · rw [mem_noBody] at h₀ hc
    exact subsumed_noBody (h.supR c₀ h₀.1 c hc.1 s t x m₀ m hon) (noBody_supRK h₀.2 hc.2 s t x)

/-- **Hyper keeps the body-free part closed.** -/
theorem khyp_noBody {O : List (OClauseE F Con Rol)} (h : KHypClosed tr lr O KS) :
    KHypClosed tr lr O (noBody KS) := by
  intro o oc hoc σ prem hprem hne
  have hp : ∀ a ∈ oc.body, prem a ∈ KS ∧ NoBody (prem a) := fun a ha => mem_noBody.1 (hprem a ha).1
  exact subsumed_noBody (h o oc hoc σ prem (fun a ha => ⟨(hp a ha).1, (hprem a ha).2⟩) hne)
    (noBody_hypResK fun a ha => (hp a ha).2)

/-- **The exchange with the successor contexts keeps the body-free part
closed.** -/
theorem kforest_noBody {Ctx : Type} {st : EqGlobal.CS F Con Rol Ctx} {gsucc : Ind → F → Option Ctx}
    (h : KForestClosed tr lr st gsucc KS) : KForestClosed tr lr st gsucc (noBody KS) := by
  refine ⟨fun c hc o k x m hx => h.succ c (noBody_sub KS hc) o k x m hx,
    fun c hc o B m k v hv => h.offer c (noBody_sub KS hc) o B m k v hv,
    fun o k v hv c hc hI prem hprem hinj => ?_, fun o k v hv a ha => ?_⟩
  · have hp : ∀ a ∈ c.neg ∪ st.core v, prem a ∈ KS ∧ NoBody (prem a) :=
      fun a ha => mem_noBody.1 (hprem a ha).1
    exact subsumed_noBody (h.pred o k v hv c hc hI prem (fun a ha => ⟨(hp a ha).1, (hprem a ha).2⟩) hinj)
      (noBody_predK fun a ha => (hp a ha).2)
  · exact subsumed_noBody (h.core o k v hv a ha) (fun x hx => Finset.notMem_empty _ hx)

/-- Justified merges inside a body-free clause use body-free clauses only. -/
theorem jm_noBody {r : KC F Con Rol Ind} (hr : NoBody r) {a b : Ind} (h : JM tr KS r a b) :
    JM tr (noBody KS) r a b := by
  induction h with
  | rel x y hxy =>
    obtain ⟨d, hd, he, hil, hn, hp⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨d, mem_noBody.2 ⟨hd, noBody_of_sub hn hr⟩, he, hil, hn, hp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **The justification invariant passes to the body-free part.** -/
theorem jinv_noBody (h : JInv tr KS) : JInv tr (noBody KS) := by
  intro c hc z hz
  rw [mem_noBody] at hc
  exact locK3_mono (fun a b hab => jm_noBody (r := rest c z) hc.2 hab) (h c hc.1 z hz)

end Closure

/-! ## The shape with hypothesis clauses -/

/-- The shape of KM's ground state **with** hypothesis clauses: `KShapeN`
without `nopred`. -/
structure KShapeH (tr : GT F Ind → ℕ) (KS : Finset (KC F Con Rol Ind)) : Prop where
  ok : ∀ c ∈ KS, ∀ x, (KA.a x ∈ c.neg ∪ c.pos) → GAOK x
  orient : ∀ c ∈ KS, ∀ s t, KA.e s t ∈ c.neg ∪ c.pos → tr t < tr s
  nobot : PClause.bot ∉ KS

theorem KShapeN.toH {tr : GT F Ind → ℕ} {KS : Finset (KC F Con Rol Ind)} (h : KShapeN tr KS) :
    KShapeH tr KS :=
  ⟨h.ok, h.orient, h.nobot⟩

theorem kshapeN_noBody {tr : GT F Ind → ℕ} {KS : Finset (KC F Con Rol Ind)} (h : KShapeH tr KS) :
    KShapeN tr (noBody KS) :=
  ⟨fun c hc => h.ok c (noBody_sub KS hc), fun _ hc x => (mem_noBody.1 hc).2 x,
    fun c hc => h.orient c (noBody_sub KS hc), fun hb => h.nobot (noBody_sub KS hb)⟩

/-! ## The candidate model with hypothesis clauses -/

section Model

variable {tr : GT F Ind → ℕ} {lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ}
  {KS : Finset (KC F Con Rol Ind)}

/-- **KM's closed ground state with hypothesis clauses has the merged
candidate model**: every clause without body atoms holds, every true atom
over normal forms has a productive body-free clause, every reducible term a
productive body-free equation. -/
theorem km_model_nH [Fintype F] [Fintype Ind]
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hK : KClosedC tr lr (noBody KS)) (hsh : KShapeH tr KS) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop),
      (∀ u, nf (nf u) = nf u) ∧ (∀ u, tr (nf u) ≤ tr u) ∧
      (∀ c ∈ KS, NoBody c → c.sat (valK nf J)) ∧
      (∀ x, GAOK x → nfA nf x = x → J x → SuppN (lkC tr lr) (noBody KS) nf J x) ∧
      (∀ w, nf w ≠ w → ProdE tr (lkC tr lr) (noBody KS) nf J w) := by
  obtain ⟨nf, J, h1, h2, hsat, hsupp, hprod⟩ := km_model_n hord hlow hsym hK (kshapeN_noBody hsh)
  exact ⟨nf, J, h1, h2, fun c hc hb => hsat c (mem_noBody.2 ⟨hc, hb⟩), hsupp, hprod⟩

/-- **Hyper at the individuals with hypothesis clauses**: the model of the
body-free part satisfies every ontology clause whose body has no Skolem term
at every individual element. -/
theorem km_geq_hyperNH [Fintype F] [Fintype Ind] {O : List (OClauseE F Con Rol)}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hK : KClosedC tr lr (noBody KS)) (hH : KHypClosed tr lr O (noBody KS)) (hsh : KShapeH tr KS)
    (hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false) :
    ∃ (nf : GT F Ind → GT F Ind) (J : GA F Con Rol Ind → Prop) (hid : ∀ u, nf (nf u) = nf u),
      (∀ c ∈ KS, NoBody c → c.sat (valK nf J)) ∧
      (∀ o, ∃ b, (gindN hid o).1 = .i b ∧ nf (.i b) = .i b) ∧
      ∀ b, nf (.i b) = .i b → ∀ oc ∈ O, ∀ e : ℕ → NF nf,
        (∀ a ∈ oc.body, holdsO (gIN J hid) (gindN hid b) e a) →
        (∃ a ∈ oc.head, holdsO (gIN J hid) (gindN hid b) e a) ∨
        (∃ q ∈ oc.heq, evalO (gIN J hid) (gindN hid b) e q.1 = evalO (gIN J hid) (gindN hid b) e q.2) ∨
        (∃ q ∈ oc.hne, evalO (gIN J hid) (gindN hid b) e q.1 ≠ evalO (gIN J hid) (gindN hid b) e q.2) := by
  obtain ⟨nf, J, hid, hsat, hrep, hO⟩ := km_geq_hyperN hord hlow hsym hK hH (kshapeN_noBody hsh) hbf
  exact ⟨nf, J, hid, fun c hc hb => hsat c (mem_noBody.2 ⟨hc, hb⟩), hrep, hO⟩

/-- **Skolem terms of a representative keep their owner**, for a state with
hypothesis clauses (the model of `km_model_nH`). -/
theorem owner_repH {lk : Bool × KA F Con Rol Ind → ℕ} {nf : GT F Ind → GT F Ind}
    {J : GA F Con Rol Ind → Prop} (hJ : JInv tr KS) (hsat : ∀ c ∈ KS, NoBody c → c.sat (valK nf J))
    (hlow : IndLow tr) (hinj : Function.Injective tr) (hom : OwnerMajor tr)
    (hdec : ∀ u, tr (nf u) ≤ tr u) (hprod : ∀ w, nf w ≠ w → ProdE tr lk (noBody KS) nf J w)
    {b : Ind} (hb : nf (.i b) = .i b) {k j : F} {o : Ind} (h : nf (.f k b) = .f j o) : o = b :=
  owner_rep (jinv_noBody hJ) (fun c hc => hsat c (noBody_sub KS hc) (mem_noBody.1 hc).2) hlow hinj
    hom hdec hprod hb h

end Model

end ContextCalculus.CBAlg.GroundEqNBody
