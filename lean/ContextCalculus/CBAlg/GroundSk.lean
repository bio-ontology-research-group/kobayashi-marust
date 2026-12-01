import ContextCalculus.CBAlg.GroundRoot

/-!
# Ground agreement over KM's interface: Skolem–individual role atoms

Section 4.31 of docs/CB-ALGORITHM-PROOF.md found that the interface `IfcX` of
`GroundAgree` (function-free local atoms and ground concept atoms) is **not**
a lower set of KM's context order: calc.rs orders atoms term-major with
`y < x < individuals < Skolem terms`, so `r(x, o)` lies below `B(o')` when
`o < o'`, and a successor clause `→ r(x, o) ∨ B(o')` has an interface atom
maximal above a non-interface one.  KM's Pred pool takes every clause with a
function-free head (engine.rs `pred_pool_eligible`), so `r(x, o)` and
`r(o, x)` are interface atoms of a successor, with the parent's view
`r(f_i(x), o)`, `r(o, f_i(x))`.

This module adds those parent-side atoms and redoes ground agreement over
them.

* Generic versions over any atom type (`GoodG`, `PredGClG`, `ifc_of_predG`,
  `ground_stepG`, `ground_forestG`, `rootG_good`): the Pred substitution, the
  interface and the ground atoms are parameters.
* `XB`: the atoms `XA` plus `so R i o` (`R(f_i(x), o)`) and `si R i o`
  (`R(o, f_i(x))`).  `upB i` (Pred substitution: `R(x, o) ↦ R(f_i(x), o)`,
  `R(o, x) ↦ R(o, f_i(x))`), `IfcB` (function-free local atoms, `B(o)`,
  `R(x, o)`, `R(o, x)`), `SkB` (the largest term is a Skolem term).
* **`ifcB_lower`**: `IfcB` is a lower set of every rank that puts atoms whose
  largest term is a Skolem term above all others (`TermMajor`; calc.rs
  `lteq` compares terms first and `FTERM_BASE` lies above every individual).
  `lvB`, `termMajor_of_lv`: the term level of calc.rs as a function, and
  every rank that is strictly monotone in it is `TermMajor`.
  **`ifcX_not_lower`**: the old interface is not a lower set of any such rank
  once two individuals exist.
* **`ground_forestB`**, **`root_forestB`**: ground agreement down a tree over
  `XB` (every element satisfies its clauses with supports, reads the ground
  model `G`, and agrees with its parent on the whole interface, including
  `R(x, o) ↔ R(f_i(x), o)` in the parent).
* **`real_gnd_ifc`**: for a realisation (`Redirect.Real`) whose valuations
  are such a forest read on `XA`, the fields `gnd` and `ifc` of `RealOK`.

Not covered: the supports of a child's true interface atoms (`hifcSupp`, the
`deliver` step).  For `R(x, o)` the engine has no Succ rule (calc.rs
`is_succ_trigger` excludes `R(f(x), o)`); the support must come from the
child's own clauses, e.g. after Join with the ground context (see the
non-vacuity module `NVGroundSk`).
-/

namespace ContextCalculus.CBAlg.GroundSk

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRoot

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- A valuation satisfies the clauses and supports its true non-ground atoms
(any atom type, ground atoms given by `isG`). -/
def GoodG (isG : α → Prop) (lt : α → α → Prop) (S : Finset (PClause α)) (V : α → Prop) :
    Prop :=
  (∀ c ∈ S, c.sat V) ∧ (∀ a, V a → ¬ isG a → SuppA lt S V a)

/-- Pred with ground atoms, any atom type: the Pred substitution `upf`, the
child's interface `Ifc`, ground body atoms copied verbatim. -/
def PredGClG (isG : α → Prop) [DecidablePred isG] (upf : α → α) (Ifc : α → Prop)
    (lt : α → α → Prop) (core : Finset α) (SEc SEp : Finset (PClause α)) : Prop :=
  ∀ c ∈ SEc, (∀ a ∈ lits c, Ifc a) → ∀ prem : α → PClause α,
    (∀ a ∈ (c.neg ∪ core).image upf, ¬ isG a → prem a ∈ SEp ∧ MaxA lt (prem a) a) →
    SubX' (resA isG ((c.neg ∪ core).image upf) (c.pos.image upf) prem) SEp

theorem ifc_of_predG {isG : α → Prop} [DecidablePred isG] {upf : α → α} {Ifc : α → Prop}
    {lt : α → α → Prop} {core : Finset α} {SEc SEp : Finset (PClause α)} {Vp : α → Prop}
    (hcl : PredGClG isG upf Ifc lt core SEc SEp) (hp : GoodG isG lt SEp Vp)
    (hcore : ∀ a ∈ core, Vp (upf a)) :
    ∀ c ∈ SEc, (∀ a ∈ lits c, Ifc a) → c.sat (fun a => Vp (upf a)) := by
  intro c hc hall hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen isG hp.1 hp.2 (hcl c hc hall) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
    rcases Finset.mem_union.1 hb' with h | h
    · exact hb b h
    · exact hcore b h)
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
  exact ⟨b, hb', hVa⟩

/-- **One step down**, any atom type. -/
theorem ground_stepG {isG : α → Prop} [DecidablePred isG] {upf : α → α} {Ifc : α → Prop}
    {lt ltp : α → α → Prop} (hirr : ∀ a, ¬ lt a a) {rk : α → ℕ} {core : Finset α}
    {SEc SEp : Finset (PClause α)} {Vp : α → Prop}
    (hinj : Function.Injective rk) (hlow : LowerSet rk Ifc)
    (hord : ∀ c ∈ SEc, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt a b → rk a < rk b)
    (hbody : ∀ c ∈ SEc, ∀ a ∈ c.neg, Ifc a)
    (hcl : PredGClG isG upf Ifc ltp core SEc SEp) (hp : GoodG isG ltp SEp Vp)
    (hcore : ∀ a ∈ core, Vp (upf a))
    (hifcSupp : ∀ a, Ifc a → ¬ isG a → Vp (upf a) →
      SuppA lt SEc (ItrueOver rk SEc Ifc (fun a => Vp (upf a))) a) :
    GoodG isG lt SEc (ItrueOver rk SEc Ifc (fun a => Vp (upf a))) ∧
      (∀ a, Ifc a → (ItrueOver rk SEc Ifc (fun a => Vp (upf a)) a ↔ Vp (upf a))) := by
  classical
  have hagree : ∀ a, Ifc a → (ItrueOver rk SEc Ifc (fun a => Vp (upf a)) a ↔ Vp (upf a)) :=
    fun a ha => ItrueOver_of_V rk SEc Ifc (fun a => Vp (upf a)) ha
  refine ⟨⟨local_satG rk SEc Ifc (fun a => Vp (upf a)) hinj hlow hbody
    (ifc_of_predG hcl hp hcore), fun a ha hg => ?_⟩, hagree⟩
  by_cases hI : Ifc a
  · exact hifcSupp a hI hg ((hagree a hI).1 ha)
  · exact produced_suppG rk SEc Ifc (fun a => Vp (upf a)) lt hirr hord hI ha

/-- **Ground agreement on a forest**, any atom type: the ground atoms are
interface atoms fixed by the Pred substitution.  Every element is good,
reads `G` on ground atoms, and agrees with its parent on the interface. -/
theorem ground_forestG {E F : Type} {isG : α → Prop} [DecidablePred isG]
    (upf : F → α → α) (Ifc : α → Prop)
    (hgI : ∀ a, isG a → Ifc a) (hgU : ∀ i a, isG a → upf i a = a)
    (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE : E → Finset (PClause α)) (core : E → Finset α)
    (lt : E → α → α → Prop) (rk : E → α → ℕ) (V : E → α → Prop) (G : α → Prop)
    (hirr : ∀ e a, ¬ lt e a a)
    (hroot : ∀ e, par e = none →
      GoodG isG (lt e) (SE e) (V e) ∧ ∀ a, isG a → (V e a ↔ G a))
    (hV : ∀ e p i, par e = some (p, i) →
      V e = ItrueOver (rk e) (SE e) Ifc (fun a => V p (upf i a)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (hlow : ∀ e p i, par e = some (p, i) → LowerSet (rk e) Ifc)
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, Ifc a)
    (hcl : ∀ e p i, par e = some (p, i) →
      PredGClG isG (upf i) Ifc (lt p) (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upf i a))
    (hifcSupp : ∀ e p i, par e = some (p, i) → ∀ a, Ifc a → ¬ isG a → V e a →
      SuppA (lt e) (SE e) (V e) a) :
    ∀ e, GoodG isG (lt e) (SE e) (V e) ∧ (∀ a, isG a → (V e a ↔ G a)) ∧
      ∀ p i, par e = some (p, i) → ∀ a, Ifc a → (V e a ↔ V p (upf i a)) := by
  intro e
  induction h : dep e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rcases hpe : par e with _ | ⟨p, i⟩
    · exact ⟨(hroot e hpe).1, (hroot e hpe).2, fun p i h => by simp at h⟩
    · obtain ⟨hgp, hGp, -⟩ := ih (dep p) (h ▸ hdep e p i hpe) p rfl
      have hVe := hV e p i hpe
      have hs := ground_stepG (hirr e) (hinj e p i hpe) (hlow e p i hpe) (hord e)
        (hbody e p i hpe) (hcl e p i hpe) hgp (hcore e p i hpe) (fun a hI hg ha => by
          rw [← hVe]
          refine hifcSupp e p i hpe a hI hg ?_
          rw [hVe]; exact (ItrueOver_of_V _ _ _ _ hI).2 ha)
      rw [← hVe] at hs
      refine ⟨hs.1, fun a ha => ?_, fun p' i' h' a hI => ?_⟩
      · rw [hs.2 a (hgI a ha), hgU i a ha]; exact hGp a ha
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact hs.2 a hI

/-- **The root valuation with its ground atoms replaced stays good**, any atom
type, if the replacement agrees on the ground atoms of the root's clauses. -/
theorem rootG_good {isG : α → Prop} [DecidablePred isG] {lt : α → α → Prop}
    {S : Finset (PClause α)} {J G : α → Prop} (hJ : GoodG isG lt S J)
    (hloc : ∀ c ∈ S, ∀ a ∈ lits c, isG a → (G a ↔ J a)) :
    GoodG isG lt S (fun a => if isG a then G a else J a) := by
  have hag : ∀ c ∈ S, ∀ b ∈ lits c, ((if isG b then G b else J b) ↔ J b) := by
    intro c hc b hb
    by_cases hg : isG b
    · rw [if_pos hg]; exact hloc c hc b hb hg
    · rw [if_neg hg]
  refine ⟨fun c hc hneg => ?_, fun a ha hng => ?_⟩
  · obtain ⟨b, hb, hJb⟩ := hJ.1 c hc (fun b hb =>
      (hag c hc b (mem_lits.2 (Or.inl hb))).1 (hneg b hb))
    exact ⟨b, hb, (hag c hc b (mem_lits.2 (Or.inr hb))).2 hJb⟩
  · have hJa : J a := by simpa [if_neg hng] using ha
    obtain ⟨c, hc, hmax, hneg, hpos⟩ := hJ.2 a hJa hng
    exact ⟨c, hc, hmax, fun b hb => (hag c hc b (mem_lits.2 (Or.inl hb))).2 (hneg b hb),
      fun b hb hba hV => hpos b hb hba ((hag c hc b (mem_lits.2 (Or.inr hb))).1 hV)⟩

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The atoms of an ordinary context with individual terms (`XA`) plus the
parent's view of a successor's role atoms with an individual:
`so R i o` is `R(f_i(x), o)`, `si R i o` is `R(o, f_i(x))`. -/
inductive XB (F Con Rol Ind : Type) where
  | a : XA F Con Rol Ind → XB F Con Rol Ind
  | so : Rol → F → Ind → XB F Con Rol Ind
  | si : Rol → F → Ind → XB F Con Rol Ind
deriving DecidableEq

/-- The Pred substitution on `XB`: local atoms by `up i`, `R(x, o) ↦
R(f_i(x), o)`, `R(o, x) ↦ R(o, f_i(x))`, the rest unchanged. -/
def upB (i : F) : XB F Con Rol Ind → XB F Con Rol Ind
  | .a (.l a) => .a (.l (up i a))
  | .a (.ro R o) => .so R i o
  | .a (.ri R o) => .si R i o
  | b => b

/-- KM's interface of a successor: function-free local atoms, ground concept
atoms, and the role atoms `R(x, o)`, `R(o, x)` (engine.rs
`pred_pool_eligible`: every function-free head crosses). -/
def IfcB : XB F Con Rol Ind → Prop
  | .a (.l a) => a.isV = true
  | .a (.g _ _) => True
  | .a (.ro _ _) => True
  | .a (.ri _ _) => True
  | _ => False

/-- Ground concept atoms `B(o)`. -/
def IsGB : XB F Con Rol Ind → Prop
  | .a (.g _ _) => True
  | _ => False

instance : DecidablePred (IsGB : XB F Con Rol Ind → Prop) := fun a => by
  rcases a with a | _ | _
  · cases a <;> simp only [IsGB] <;> infer_instance
  all_goals simp only [IsGB]; infer_instance

/-- The largest term of the atom is a Skolem term `f_i(x)` (the equality
`f_i(x) ≈ o` included). -/
def SkB : XB F Con Rol Ind → Prop
  | .a (.l a) => a.isV = false
  | .a (.e _ _) => True
  | .so _ _ _ => True
  | .si _ _ _ => True
  | _ => False

theorem ifcB_iff (a : XB F Con Rol Ind) : IfcB a ↔ ¬ SkB a := by
  rcases a with (a | _ | _ | _ | _) | _ | _ <;> simp [IfcB, SkB]

theorem gB_ifc (a : XB F Con Rol Ind) (h : IsGB a) : IfcB a := by
  rcases a with (a | _ | _ | _ | _) | _ | _ <;> simp_all [IsGB, IfcB]

theorem gB_up (i : F) (a : XB F Con Rol Ind) (h : IsGB a) : upB i a = a := by
  rcases a with (a | _ | _ | _ | _) | _ | _ <;> simp_all [IsGB, upB]

/-- A rank is term-major if every atom whose largest term is a Skolem term
lies above every other atom (calc.rs `lteq` compares the largest terms first,
and Skolem terms, `FTERM_BASE` and above, lie above `y`, `x` and every
individual). -/
def TermMajor (rk : XB F Con Rol Ind → ℕ) : Prop := ∀ a b, ¬ SkB a → SkB b → rk a < rk b

/-- **KM's interface is a lower set of every term-major rank.** -/
theorem ifcB_lower {rk : XB F Con Rol Ind → ℕ} (h : TermMajor rk) : LowerSet rk IfcB := by
  intro a b ha hlt
  rw [ifcB_iff] at ha ⊢
  intro hb
  exact absurd (h a b ha hb) (not_lt.2 hlt.le)

/-- The term level of an atom in calc.rs: `y` is `0`, `x` is `1`, an
individual `o` is `2 + ix o`, a Skolem term is `N` (above every individual). -/
def lvB (ix : Ind → ℕ) (N : ℕ) : XB F Con Rol Ind → ℕ
  | .a (.l a) => if a.isV then (match a with | .cn _ .y => 0 | _ => 1) else N
  | .a (.g _ o) => 2 + ix o
  | .a (.ro _ o) => 2 + ix o
  | .a (.ri _ o) => 2 + ix o
  | _ => N

/-- A rank strictly monotone in the term level is term-major once the
Skolem level lies above every individual. -/
theorem termMajor_of_lv {ix : Ind → ℕ} {N : ℕ} (h1 : 1 < N) (hN : ∀ o, 2 + ix o < N)
    {rk : XB F Con Rol Ind → ℕ} (hmono : ∀ a b, lvB ix N a < lvB ix N b → rk a < rk b) :
    TermMajor rk := by
  intro a b ha hb
  apply hmono
  have hbN : lvB ix N b = N := by
    rcases b with (b | _ | _ | _ | _) | _ | _ <;> simp only [SkB] at hb <;> simp [lvB, hb]
  rw [hbN]
  rcases a with (a | ⟨B, o⟩ | ⟨R, o⟩ | ⟨R, o⟩ | _) | _ | _
  · have hv : a.isV = true := by simpa [SkB] using ha
    simp only [lvB, hv, if_true]; split <;> omega
  · simp only [lvB]; exact hN o
  · simp only [lvB]; exact hN o
  · simp only [lvB]; exact hN o
  all_goals simp [SkB] at ha

/-- The old interface `IfcX`, read on `XB`. -/
def IfcXB : XB F Con Rol Ind → Prop
  | .a a => IfcX a
  | _ => False

/-- **The old interface is not a lower set** of a rank monotone in the term
level once there are two individuals `ix o < ix o'`: `R(x, o)` lies below
`B(o')`. -/
theorem ifcX_not_lower {ix : Ind → ℕ} {N : ℕ} {rk : XB F Con Rol Ind → ℕ}
    (hmono : ∀ a b, lvB ix N a < lvB ix N b → rk a < rk b) {o o' : Ind} (h : ix o < ix o')
    (R : Rol) (B : Con) : ¬ LowerSet rk IfcXB := by
  intro hl
  have := hl (.a (.g B o')) (.a (.ro R o)) trivial (hmono _ _ (by simp only [lvB]; omega))
  exact this

/-! ## Ground agreement over `XB` -/

/-- The child's interface valuation read in the parent, over `XB`. -/
def childValB (i : F) (Vp : XB F Con Rol Ind → Prop) : XB F Con Rol Ind → Prop :=
  fun a => Vp (upB i a)

/-- **Ground agreement on a forest over KM's interface.** -/
theorem ground_forestB {E : Type} (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE : E → Finset (PClause (XB F Con Rol Ind))) (core : E → Finset (XB F Con Rol Ind))
    (lt : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (rk : E → XB F Con Rol Ind → ℕ)
    (V : E → XB F Con Rol Ind → Prop) (G : Con → Ind → Prop)
    (hirr : ∀ e a, ¬ lt e a a)
    (hroot : ∀ e, par e = none →
      GoodG IsGB (lt e) (SE e) (V e) ∧ ∀ B o, V e (.a (.g B o)) ↔ G B o)
    (hV : ∀ e p i, par e = some (p, i) → V e = ItrueOver (rk e) (SE e) IfcB (childValB i (V p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (htm : ∀ e p i, par e = some (p, i) → TermMajor (rk e))
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcB a)
    (hcl : ∀ e p i, par e = some (p, i) →
      PredGClG IsGB (upB i) IfcB (lt p) (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upB i a))
    (hifcSupp : ∀ e p i, par e = some (p, i) → ∀ a, IfcB a → ¬ IsGB a → V e a →
      SuppA (lt e) (SE e) (V e) a) :
    ∀ e, GoodG IsGB (lt e) (SE e) (V e) ∧ (∀ B o, V e (.a (.g B o)) ↔ G B o) ∧
      ∀ p i, par e = some (p, i) → ∀ a, IfcB a → (V e a ↔ V p (upB i a)) := by
  classical
  let G' : XB F Con Rol Ind → Prop := fun a => match a with
    | .a (.g B o) => G B o
    | _ => False
  have h := ground_forestG (isG := IsGB) upB IfcB gB_ifc gB_up dep par hdep SE core lt rk V G'
    hirr (fun e he => ⟨(hroot e he).1, fun a ha => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
      exact (hroot e he).2 B o⟩) hV hinj (fun e p i h => ifcB_lower (htm e p i h)) hord hbody
    hcl hcore hifcSupp
  exact fun e => ⟨(h e).1, fun B o => (h e).2.1 (.a (.g B o)) trivial, (h e).2.2⟩

/-- The root valuation with the ground atoms read in `G`, over `XB`. -/
def rootVB (G : Con → Ind → Prop) (J : XB F Con Rol Ind → Prop) : XB F Con Rol Ind → Prop :=
  fun a => if IsGB a then (match a with | .a (.g B o) => G B o | _ => False) else J a

/-- **Ground agreement with the root side**, over `XB`: one root `e0` whose
valuation is its model `J` with the ground atoms read in `G`, `G` agreeing
with `J` on the individuals of the root's clauses (as `root_groundX` gives,
with `G` a model of the ground context's ground clauses). -/
theorem root_forestB {E : Type} (e0 : E) (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (hroot1 : ∀ e, par e = none → e = e0)
    (SE : E → Finset (PClause (XB F Con Rol Ind))) (core : E → Finset (XB F Con Rol Ind))
    (lt : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (rk : E → XB F Con Rol Ind → ℕ)
    (V : E → XB F Con Rol Ind → Prop) (J : XB F Con Rol Ind → Prop) (G : Con → Ind → Prop)
    {A : Ind → Prop}
    (hJ : GoodG IsGB (lt e0) (SE e0) J)
    (hloc : ∀ c ∈ SE e0, ∀ B o, (XB.a (.g B o) : XB F Con Rol Ind) ∈ lits c → A o)
    (hGJ : ∀ B o, A o → (G B o ↔ J (.a (.g B o))))
    (hV0 : V e0 = rootVB G J)
    (hirr : ∀ e a, ¬ lt e a a)
    (hV : ∀ e p i, par e = some (p, i) → V e = ItrueOver (rk e) (SE e) IfcB (childValB i (V p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (htm : ∀ e p i, par e = some (p, i) → TermMajor (rk e))
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcB a)
    (hcl : ∀ e p i, par e = some (p, i) →
      PredGClG IsGB (upB i) IfcB (lt p) (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upB i a))
    (hifcSupp : ∀ e p i, par e = some (p, i) → ∀ a, IfcB a → ¬ IsGB a → V e a →
      SuppA (lt e) (SE e) (V e) a) :
    ∀ e, GoodG IsGB (lt e) (SE e) (V e) ∧ (∀ B o, V e (.a (.g B o)) ↔ G B o) ∧
      ∀ p i, par e = some (p, i) → ∀ a, IfcB a → (V e a ↔ V p (upB i a)) := by
  classical
  refine ground_forestB dep par hdep SE core lt rk V G hirr (fun e he => ?_) hV hinj htm hord
    hbody hcl hcore hifcSupp
  obtain rfl := hroot1 e he
  rw [hV0]
  refine ⟨?_, fun B o => by simp [rootVB, IsGB]⟩
  have := rootG_good (isG := IsGB) (G := fun a => match a with
    | .a (.g B o) => G B o
    | _ => False) hJ (fun c hc a ha hg => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at hg
      exact hGJ B o (hloc c hc B o ha))
  exact this

/-! ## The realisation fields `gnd` and `ifc` -/

/-- **`RealOK.gnd` and `RealOK.ifc` from a forest over `XB`.**  A realisation
whose valuations are `XB` valuations read on `XA`, whose non-redirected
existing successors are children in the forest, and whose ground model is
`G`: every element reads `G`, and a child's `x`- and `y`-atoms are its
parent's view. -/
theorem real_gnd_ifc {E : Type} (r : Real F Con Rol Ind E) (VB : E → XB F Con Rol Ind → Prop)
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) (par : E → Option (E × F)) (G : Con → Ind → Prop)
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = some (e, i))
    (hG : ∀ e B o, VB e (.a (.g B o)) ↔ G B o)
    (hI : ∀ e p i, par e = some (p, i) → ∀ a, IfcB a → (VB e a ↔ VB p (upB i a)))
    (hgc : ∀ B o, r.gc B o ↔ G B o) :
    (∀ e B o, r.V e (.g B o) ↔ r.gc B o) ∧
    (∀ e i, r.ρ e i = none → HasF (r.V e) i →
      (∀ B, r.V (r.next e i) (.l (.cx B)) ↔ r.V e (.l (.cn B (.f i)))) ∧
      (∀ B, r.V (r.next e i) (.l (.cn B .y)) ↔ r.V e (.l (.cx B))) ∧
      (∀ R, r.V (r.next e i) (.l (.out R .y)) ↔ r.V e (.l (.inn R (.f i)))) ∧
      (∀ R, r.V (r.next e i) (.l (.inn R .y)) ↔ r.V e (.l (.out R (.f i))))) ∧
    (∀ e i, r.ρ e i = none → HasF (r.V e) i →
      (∀ R o, VB (r.next e i) (.a (.ro R o)) ↔ VB e (.so R i o)) ∧
      (∀ R o, VB (r.next e i) (.a (.ri R o)) ↔ VB e (.si R i o))) := by
  refine ⟨fun e B o => by rw [hVr, hG, hgc], fun e i hρ hF => ?_, fun e i hρ hF => ?_⟩
  · have h := hI _ _ _ (hpar e i hρ hF)
    refine ⟨fun B => ?_, fun B => ?_, fun R => ?_, fun R => ?_⟩ <;>
      rw [hVr, hVr] <;> exact h _ (by simp [IfcB, LA.isV])
  · have h := hI _ _ _ (hpar e i hρ hF)
    exact ⟨fun R o => h _ trivial, fun R o => h _ trivial⟩

end ContextCalculus.CBAlg.GroundSk
