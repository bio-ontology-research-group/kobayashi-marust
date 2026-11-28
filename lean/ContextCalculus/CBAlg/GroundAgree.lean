import ContextCalculus.CBAlg.RedirectInv

/-!
# Ground agreement down a tree of elements (plan step R2)

`Redirect.RealOK.gnd` asks every element to read ground atoms `B(o)` as the
ground model does, and `loc_of_closed`, `inv_of_closed` and `locO_of_closed`
ask the element's extended valuation to satisfy its extended clause set `SE`
with supports.  This module builds such valuations the way the paper's
completeness proof does (arXiv:1805.01396, appendix C.3, condition L4:
`Γ_t ∩ Ω = Γ_o`): the ground atoms are decided once, at the root (the query
context's model), and every other element treats them as **interface atoms**,
like its `x`- and `y`-atoms, fixed from above.

* `local_satG`, `produced_suppG`: the candidate model over a fixed interface
  (`Exchange.ItrueOver`) for any atom type (the `LA` versions are
  `Completeness.local_sat`, `produced_supp`).
* `upX`, `IfcX`, `childVal`: the Pred substitution `{y ↦ x, x ↦ f_i(x)}` on
  extended atoms, ground atoms unchanged; the interface of a successor
  (function-free local atoms and ground atoms); the child's interface
  valuation read in the parent.
* `PredGCl`: closure under Pred with ground atoms (ground atoms are
  predecessor triggers; ground body atoms are copied verbatim into the
  conclusion, as Pred and r-Pred do in the paper's Table 2).
* **`ifc_of_pred`**: the interface clauses of a child hold under the parent's
  values (with the ground atoms as the parent reads them).
* **`ground_step`**: the child's candidate model over that interface satisfies
  the child's clauses, reads every ground atom as the parent does, and
  supports its produced atoms.
* **`ground_tree`**, **`ground_forest`**: by induction on depth, every element
  of a tree whose root reads the ground model `G` satisfies its clauses and
  reads `G` (`RealOK.gnd`), with supports of its non-ground true atoms.
* **`locOG_of_closed`**: the individual-neighbour part of `loc` from `LocOCl`
  where a ground body atom needs either a support or only a hypothesis
  `B(o) → B(o)` in the context (the engine's offers, docs/NOMINALS-CB.md
  sections 13–14), so ground atoms need no support at non-root elements.

Not covered here: the supports of the child's non-ground interface atoms
(the `deliver` step of `Completeness.lean`, taken as the hypothesis
`hifcSupp`), the individuals (the ground context's own clauses must hold in
`G`: the paper gets this from r-Pred with `n = 0` into the query context, KM
only for clauses over individuals the query context announced), and the
order condition that interface atoms lie below produced atoms (`LowerSet`,
the paper's condition O2).
-/

namespace ContextCalculus.CBAlg.GroundAgree

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- The candidate model over a fixed interface satisfies every clause whose
body lies in the interface, given the interface clauses hold (any atom
type). -/
theorem local_satG (rk : α → ℕ) (S : Finset (PClause α)) (Ifc β : α → Prop)
    (hinj : Function.Injective rk) (hV : LowerSet rk Ifc)
    (hbody : ∀ c ∈ S, ∀ a ∈ c.neg, Ifc a)
    (hVcl : ∀ c ∈ S, (∀ a ∈ lits c, Ifc a) → c.sat β) :
    ∀ c ∈ S, c.sat (ItrueOver rk S Ifc β) := by
  classical
  intro c hc hneg
  by_contra hpos
  push Not at hpos
  by_cases hall : ∀ a ∈ lits c, Ifc a
  · obtain ⟨a, ha, hαa⟩ := hVcl c hc hall (fun b hb =>
      (ItrueOver_of_V rk S Ifc β (hall b (mem_lits.2 (Or.inl hb)))).1 (hneg b hb))
    exact hpos a ha ((ItrueOver_of_V rk S Ifc β (hall a (mem_lits.2 (Or.inr ha)))).2 hαa)
  · push Not at hall
    obtain ⟨b, hb, hVb⟩ := hall
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (lits c) rk ⟨b, hb⟩
    have hVm : ¬ Ifc m := by
      intro h
      rcases lt_or_eq_of_le (hmax b hb) with hlt | heq
      · exact hVb (hV m b h hlt)
      · exact hVb (hinj heq ▸ h)
    have hmpos : m ∈ c.pos :=
      (mem_lits.1 hm).resolve_left (fun h => hVm (hbody c hc m h))
    have hsm : StrictMaxR rk c m :=
      ⟨hmpos, fun h => hVm (hbody c hc m h),
        fun b' hb' hne => lt_of_le_of_ne (hmax b' hb') (fun h => hne (hinj h))⟩
    apply hpos m hmpos
    rw [ItrueOver_def rk S Ifc β m]
    exact Or.inr ⟨hVm, c, hc, hsm, hneg, fun b' hb' _ => hpos b' hb'⟩

/-- A produced (non-interface) atom is supported (any atom type). -/
theorem produced_suppG (rk : α → ℕ) (S : Finset (PClause α)) (Ifc β : α → Prop)
    (lt : α → α → Prop) (hirr : ∀ a, ¬ lt a a)
    (hord : ∀ c ∈ S, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt a b → rk a < rk b)
    {a : α} (hVa : ¬ Ifc a) (ha : ItrueOver rk S Ifc β a) :
    SuppA lt S (ItrueOver rk S Ifc β) a := by
  rw [ItrueOver_def rk S Ifc β a] at ha
  rcases ha with ⟨h, _⟩ | ⟨_, c, hc, hsm, hneg, hpos⟩
  · exact absurd h hVa
  refine ⟨c, hc, ⟨hsm.1, fun b hb hab => ?_⟩, hneg, hpos⟩
  have hba : b ≠ a := by rintro rfl; exact hirr _ hab
  have h1 := hord c hc a hsm.1 b hb hab
  have h2 := hsm.2.2 b (mem_lits.2 (Or.inr hb)) hba
  omega

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The Pred substitution on extended atoms: local atoms by `up i`, ground
atoms unchanged. -/
def upX (i : F) : XA F Con Rol Ind → XA F Con Rol Ind
  | .l a => .l (up i a)
  | a => a

/-- Interface atoms of a successor: function-free local atoms (over `x`, `y`)
and ground concept atoms. -/
def IfcX : XA F Con Rol Ind → Prop
  | .l a => a.isV = true
  | .g _ _ => True
  | _ => False

/-- The child's interface valuation, read in the parent. -/
def childVal (i : F) (Vp : XA F Con Rol Ind → Prop) : XA F Con Rol Ind → Prop :=
  fun a => Vp (upX i a)

/-- A valuation satisfies the clauses and supports its true non-ground
atoms. -/
def GoodX (lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop)
    (SE : Finset (PClause (XA F Con Rol Ind))) (V : XA F Con Rol Ind → Prop) : Prop :=
  (∀ c ∈ SE, c.sat V) ∧ (∀ a, V a → ¬ IsG a → SuppA lt SE V a)

/-- Closure under Pred with ground atoms: for every interface clause of the
child and every choice of premises in the parent for the non-ground atoms of
its body and of the child's core, the parent subsumes the resolvent, with the
ground body atoms copied verbatim and the ground head atoms kept. -/
def PredGCl (lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop) (i : F)
    (core : Finset (XA F Con Rol Ind)) (SEc SEp : Finset (PClause (XA F Con Rol Ind))) : Prop :=
  ∀ c ∈ SEc, (∀ a ∈ lits c, IfcX a) → ∀ prem : XA F Con Rol Ind → PClause (XA F Con Rol Ind),
    (∀ a ∈ (c.neg ∪ core).image (upX i), ¬ IsG a → prem a ∈ SEp ∧ MaxA lt (prem a) a) →
    SubX' (resA IsG ((c.neg ∪ core).image (upX i)) (c.pos.image (upX i)) prem) SEp

/-- **Interface clauses of a child hold under the parent's values.** -/
theorem ifc_of_pred {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop} {i : F}
    {core : Finset (XA F Con Rol Ind)} {SEc SEp : Finset (PClause (XA F Con Rol Ind))}
    {Vp : XA F Con Rol Ind → Prop} (hcl : PredGCl lt i core SEc SEp) (hp : GoodX lt SEp Vp)
    (hcore : ∀ a ∈ core, Vp (upX i a)) :
    ∀ c ∈ SEc, (∀ a ∈ lits c, IfcX a) → c.sat (childVal i Vp) := by
  intro c hc hall hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen IsG hp.1 hp.2 (hcl c hc hall) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
    rcases Finset.mem_union.1 hb' with h | h
    · exact hb b h
    · exact hcore b h)
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
  exact ⟨b, hb', hVa⟩

/-- **One step down.**  The child's candidate model over the interface read
in the parent satisfies the child's clauses, agrees with the parent on the
interface (in particular on every ground atom), and supports its true
non-ground atoms (the interface ones by `hifcSupp`, the `deliver` step). -/
theorem ground_step {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop} (hirr : ∀ a, ¬ lt a a)
    {rk : XA F Con Rol Ind → ℕ} {i : F} {core : Finset (XA F Con Rol Ind)}
    {ltp : XA F Con Rol Ind → XA F Con Rol Ind → Prop}
    {SEc SEp : Finset (PClause (XA F Con Rol Ind))} {Vp : XA F Con Rol Ind → Prop}
    (hinj : Function.Injective rk) (hlow : LowerSet rk IfcX)
    (hord : ∀ c ∈ SEc, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt a b → rk a < rk b)
    (hbody : ∀ c ∈ SEc, ∀ a ∈ c.neg, IfcX a)
    (hcl : PredGCl ltp i core SEc SEp) (hp : GoodX ltp SEp Vp)
    (hcore : ∀ a ∈ core, Vp (upX i a))
    (hifcSupp : ∀ a, IfcX a → ¬ IsG a → childVal i Vp a →
      SuppA lt SEc (ItrueOver rk SEc IfcX (childVal i Vp)) a) :
    GoodX lt SEc (ItrueOver rk SEc IfcX (childVal i Vp)) ∧
      (∀ a, IfcX a → (ItrueOver rk SEc IfcX (childVal i Vp) a ↔ Vp (upX i a))) ∧
      (∀ B o, ItrueOver rk SEc IfcX (childVal i Vp) (.g B o) ↔ Vp (.g B o)) := by
  classical
  have hagree : ∀ a, IfcX a → (ItrueOver rk SEc IfcX (childVal i Vp) a ↔ Vp (upX i a)) :=
    fun a ha => ItrueOver_of_V rk SEc IfcX (childVal i Vp) ha
  refine ⟨⟨local_satG rk SEc IfcX (childVal i Vp) hinj hlow hbody (ifc_of_pred hcl hp hcore),
    fun a ha hg => ?_⟩, hagree, fun B o => hagree (.g B o) trivial⟩
  by_cases hI : IfcX a
  · exact hifcSupp a hI hg ((hagree a hI).1 ha)
  · exact produced_suppG rk SEc IfcX (childVal i Vp) lt hirr hord hI ha

/-- **Ground agreement on a tree** (assembly by induction on depth). -/
theorem ground_tree {E : Type} (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE : E → Finset (PClause (XA F Con Rol Ind)))
    (lt : E → XA F Con Rol Ind → XA F Con Rol Ind → Prop) (V : E → XA F Con Rol Ind → Prop)
    (G : Con → Ind → Prop)
    (hroot : ∀ e, par e = none → GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ G B o)
    (hstep : ∀ e p i, par e = some (p, i) → GoodX (lt p) (SE p) (V p) →
      GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ V p (.g B o)) :
    ∀ e, GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ G B o := by
  intro e
  induction h : dep e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rcases hpe : par e with _ | ⟨p, i⟩
    · exact hroot e hpe
    · obtain ⟨hgp, hGp⟩ := ih (dep p) (h ▸ hdep e p i hpe) p rfl
      obtain ⟨hge, hGe⟩ := hstep e p i hpe hgp
      exact ⟨hge, fun B o => (hGe B o).trans (hGp B o)⟩

/-- **Ground agreement on a forest of candidate models.**  Every non-root
element's valuation is the candidate model over its interface read in its
parent; the roots satisfy their clauses with supports and read the ground
model `G` (for the query context, `G` is its own model's ground part).  Then
every element satisfies its clauses, supports its true non-ground atoms, and
reads `G` on ground atoms (`RealOK.gnd`). -/
theorem ground_forest {E : Type} (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE : E → Finset (PClause (XA F Con Rol Ind))) (core : E → Finset (XA F Con Rol Ind))
    (lt : E → XA F Con Rol Ind → XA F Con Rol Ind → Prop) (rk : E → XA F Con Rol Ind → ℕ)
    (V : E → XA F Con Rol Ind → Prop) (G : Con → Ind → Prop)
    (hirr : ∀ e a, ¬ lt e a a)
    (hroot : ∀ e, par e = none → GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ G B o)
    (hV : ∀ e p i, par e = some (p, i) → V e = ItrueOver (rk e) (SE e) IfcX (childVal i (V p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (hlow : ∀ e p i, par e = some (p, i) → LowerSet (rk e) IfcX)
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcX a)
    (hcl : ∀ e p i, par e = some (p, i) → PredGCl (lt p) i (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upX i a))
    (hifcSupp : ∀ e p i, par e = some (p, i) → ∀ a, IfcX a → ¬ IsG a → V e a →
      SuppA (lt e) (SE e) (V e) a) :
    ∀ e, GoodX (lt e) (SE e) (V e) ∧ ∀ B o, V e (.g B o) ↔ G B o := by
  refine ground_tree dep par hdep SE lt V G hroot (fun e p i hpe hgp => ?_)
  have hVe := hV e p i hpe
  have hs := ground_step (hirr e) (hinj e p i hpe) (hlow e p i hpe) (hord e) (hbody e p i hpe)
    (hcl e p i hpe) hgp (hcore e p i hpe) (fun a hI hg ha => by
      rw [← hVe]
      refine hifcSupp e p i hpe a hI hg ?_
      rw [hVe]; exact (ItrueOver_of_V _ _ _ _ hI).2 ha)
  rw [← hVe] at hs
  exact ⟨hs.1, hs.2.2⟩

/-- The hypothesis clause `a → a`. -/
def hypX (a : XA F Con Rol Ind) : PClause (XA F Con Rol Ind) := ⟨{a}, {a}⟩

/-- **The individual-neighbour part of `loc`, ground atoms by offers.**  As
`locO_of_closed`, but a true ground body atom of the instance needs only a
hypothesis `B(o) → B(o)` in the context (the engine's offers of individual
labels) or a support; supports are required of non-ground atoms only, which
`ground_forest` provides. -/
theorem locOG_of_closed {O : List (OClause F Con Rol)}
    {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop} (hirr : ∀ a, ¬ lt a a)
    {ρ : F → Option Ind} {SE : Finset (PClause (XA F Con Rol Ind))} {V : XA F Con Rol Ind → Prop}
    (hcl : LocOCl O lt ρ SE) (hg : GoodX lt SE V)
    (hoffer : ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => .o o) a)) →
      ∀ a ∈ (oc.body.map (instX ρ (fun _ => .o o))).toFinset, IsG a →
        hypX a ∈ SE ∨ SuppA lt SE V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => .o o) a)) →
        ∃ a ∈ oc.head, V (instX ρ (fun _ => .o o) a) := by
  classical
  intro oc hoc o hgd hb
  set body := (oc.body.map (instX ρ (fun _ => .o o))).toFinset with hbody
  set head := (oc.head.map (instX ρ (fun _ => .o o))).toFinset with hhead
  have hbV : ∀ a ∈ body, V a := by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact hb b hb'
  let free : XA F Con Rol Ind → Prop := fun a => a ∉ body ∨ (IsG a ∧ hypX a ∈ SE)
  have hsupp : ∀ a, V a → ¬ free a → SuppA lt SE V a := by
    intro a hVa hf
    simp only [free, not_or, not_and, not_not] at hf
    by_cases hG : IsG a
    · rcases hoffer oc hoc o hgd hb a hf.1 hG with h | h
      · exact absurd h (hf.2 hG)
      · exact h
    · exact hg.2 a hVa hG
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen free hg.1 hsupp (body := body) (head := head)
    (fun prem hp => by
      let prem' : XA F Con Rol Ind → PClause (XA F Con Rol Ind) :=
        fun a => if free a then hypX a else prem a
      have hp' : ∀ a ∈ body, prem' a ∈ SE ∧ MaxA lt (prem' a) a := by
        intro a ha
        by_cases hf : free a
        · have hf' : IsG a ∧ hypX a ∈ SE := hf.resolve_left (not_not.2 ha)
          simp only [prem', if_pos hf]
          exact ⟨hf'.2, by simp [hypX], fun b hb => by
            simp only [hypX, Finset.mem_singleton] at hb; subst hb; exact hirr _⟩
        · simp only [prem', if_neg hf]; exact hp a ha hf
      obtain ⟨d, hd, hdn, hdp⟩ := hcl oc hoc o hgd prem' hp'
      refine ⟨d, hd, fun x hx => ?_, fun x hx => ?_⟩
      · have := hdn hx
        simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at this ⊢
        rcases this with ⟨_, h⟩ | ⟨a, ⟨ha, -⟩, hxa⟩
        · exact h.elim
        · by_cases hf : free a
          · simp only [prem', if_pos hf, hypX, Finset.mem_singleton] at hxa
            subst hxa; exact Or.inl ⟨ha, hf⟩
          · simp only [prem', if_neg hf] at hxa
            exact Or.inr ⟨a, ⟨ha, hf⟩, hxa⟩
      · have := hdp hx
        simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at this ⊢
        rcases this with ⟨a, ⟨ha, -⟩, hxa⟩ | h
        · by_cases hf : free a
          · simp only [prem', if_pos hf, hypX, Finset.mem_erase, Finset.mem_singleton] at hxa
            exact absurd hxa.2 hxa.1
          · simp only [prem', if_neg hf] at hxa
            exact Or.inl ⟨a, ⟨ha, hf⟩, hxa⟩
        · exact Or.inr h) hbV
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

end ContextCalculus.CBAlg.GroundAgree
