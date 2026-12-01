import ContextCalculus.CBAlg.GroundEqNHyp
import ContextCalculus.CBAlg.GroundEqNOwner
import ContextCalculus.CBAlg.GroundEqBody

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

section Closure

variable {tr : GT F Ind → ℕ} {lr : Bool × EqPred.MA (GT F Ind) (GP Con Rol Ind) → ℕ}
  {KS : Finset (KC F Con Rol Ind)}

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
