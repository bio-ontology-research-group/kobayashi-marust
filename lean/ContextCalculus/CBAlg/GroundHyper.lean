import ContextCalculus.CBAlg.GroundReal

/-!
# Ground premises with bodies in the ground context's Hyper (work item 3)

`GroundRules.HyperCl free` asks the ground context to hold the Hyper
conclusion of an inverse instance with its ground body atoms *kept*, which is
Hyper with the hypothesis premise `B(o) → B(o)` for each of them.  The engine
has that hypothesis only when some context pushed `B(o)`; otherwise its Hyper
resolves `B(o)` against a ground clause of the ground context with `B(o)`
maximal (any body).  This module states the inverse obligation with that
rule.

* `HyperFull ltr Sr body head`: closure of the ground context under Hyper for
  the instance with **every** body atom resolved against a premise of `Sr`
  with it maximal (ground premises with bodies included).
* **`inv_full`**: at an element whose valuation is good for its clauses and
  makes no equality literal true, r-Succ, full Hyper in the ground context and
  r-Pred give the instance, provided each true ground body atom has a ground
  support in the ground context (a ground clause with it maximal, body true,
  other head atoms false).  The ground premise's body and other head atoms
  travel through r-Pred as ground atoms (copied verbatim) and are decided by
  the ground model the element reads.
* **`inv_of_rulesB_full`**: `RealOK.inv` over `XB` with `HyperFull` instead of
  `HyperCl IsGB`; **`realOK_of_forest_full`**, **`posnom_model_full`**:
  `realOK_of_forest` and `posnom_model` with it.
* `hyperCl_of_full`: `HyperFull` with a hypothesis clause in `Sr` for each
  ground body atom gives the old `HyperCl` (so the old hypothesis is the
  special case of pushed ground atoms).
-/

namespace ContextCalculus.CBAlg.GroundHyper

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.GroundReal

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

instance : DecidablePred (fun _ : α => False) := fun _ => instDecidableFalse

/-- Hyper in the ground context for one instance, every body atom resolved. -/
def HyperFull (ltr : α → α → Prop) (Sr : Finset (PClause α)) (body head : Finset α) : Prop :=
  ∀ prem : α → PClause α, (∀ a ∈ body, prem a ∈ Sr ∧ MaxA ltr (prem a) a) →
    SubX' (resA (fun _ => False) body head prem) Sr

/-- A ground support of `a` in the ground context. -/
def GSupp (free : α → Prop) (ltr : α → α → Prop) (Sr : Finset (PClause α)) (V : α → Prop)
    (a : α) : Prop :=
  ∃ e ∈ Sr, MaxA ltr e a ∧ (∀ b ∈ lits e, free b) ∧ (∀ b ∈ e.neg, V b) ∧
    ∀ b ∈ e.pos, b ≠ a → ¬ V b

theorem mem_resF_neg {body head : Finset α} {prem : α → PClause α} {x : α}
    (h : x ∈ (resA (fun _ => False) body head prem).neg) : ∃ a ∈ body, x ∈ (prem a).neg := by
  simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, and_false,
    false_or, not_false_eq_true, and_true] at h
  exact h

theorem mem_resF_pos {body head : Finset α} {prem : α → PClause α} {x : α}
    (h : x ∈ (resA (fun _ => False) body head prem).pos) :
    (∃ a ∈ body, x ∈ (prem a).pos.erase a) ∨ x ∈ head := by
  simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
    not_false_eq_true, and_true] at h
  exact h

/-- **The inverse obligation with full Hyper in the ground context.** -/
theorem inv_full {free : α → Prop} [DecidablePred free] {lt ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {eqA trig : α → Prop} {S Sr : Finset (PClause α)} {V : α → Prop}
    {body head : Finset α} (htrig : ∀ a ∈ body, ¬ free a → trig a)
    (hrs : RSuccCl lt eqA trig S Sr) (hhy : HyperFull ltr Sr body head)
    (hrp : RPredCl free lt eqA S Sr) (hg : GoodG free lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a ∈ body, free a → V a → GSupp free ltr Sr V a)
    (hb : ∀ a ∈ body, V a) : ∃ a ∈ head, V a := by
  classical
  -- supports in the element's clauses
  let sp : α → PClause α := fun a =>
    if h : V a ∧ ¬ free a then Classical.choose (hg.2 a h.1 h.2) else PClause.bot
  have hsp : ∀ a, V a → ¬ free a → sp a ∈ S ∧ MaxA lt (sp a) a ∧
      (∀ b ∈ (sp a).neg, V b) ∧ ∀ b ∈ (sp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hg.2 a h1 h2)
    simp only [sp, dif_pos (And.intro h1 h2)]
    exact this
  -- ground supports in the ground context
  let gp : α → PClause α := fun a =>
    if h : a ∈ body ∧ free a then Classical.choose (hgs a h.1 h.2 (hb a h.1)) else PClause.bot
  have hgp : ∀ a ∈ body, free a → gp a ∈ Sr ∧ MaxA ltr (gp a) a ∧ (∀ b ∈ lits (gp a), free b) ∧
      (∀ b ∈ (gp a).neg, V b) ∧ ∀ b ∈ (gp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hgs a h1 h2 (hb a h1))
    simp only [gp, dif_pos (And.intro h1 h2)]
    exact this
  let pr : α → PClause α := fun a => if free a then gp a else hypA a
  obtain ⟨d, hd, hdn, hdp⟩ := hhy pr (fun a ha => by
    by_cases hf : free a
    · simp only [pr, if_pos hf]; exact ⟨(hgp a ha hf).1, (hgp a ha hf).2.1⟩
    · simp only [pr, if_neg hf]
      obtain ⟨h1, h2, h3, h4⟩ := hsp a (hb a ha) hf
      exact ⟨hrs _ h1 a (htrig a ha hf) h2 (star_of_supp hg.1 hneq h3 h4), by simp [hypA],
        fun b hb' => by simp only [hypA, Finset.mem_singleton] at hb'; subst hb'; exact hirr _⟩)
  -- the body of `d` is true; a true head atom of `d` is in `head`
  have hdneg : ∀ x ∈ d.neg, V x := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_resF_neg (hdn hx)
    by_cases hf : free a
    · simp only [pr, if_pos hf] at hxa; exact (hgp a ha hf).2.2.2.1 x hxa
    · simp only [pr, if_neg hf, hypA, Finset.mem_singleton] at hxa; subst hxa; exact hb x ha
  have hdpos : ∀ x ∈ d.pos, V x → x ∈ head := by
    intro x hx hVx
    rcases mem_resF_pos (hdp hx) with ⟨a, ha, hxa⟩ | h
    · by_cases hf : free a
      · simp only [pr, if_pos hf] at hxa
        exact absurd hVx ((hgp a ha hf).2.2.2.2 x (Finset.mem_erase.1 hxa).2
          (Finset.mem_erase.1 hxa).1)
      · simp only [pr, if_neg hf, hypA, Finset.mem_erase, Finset.mem_singleton] at hxa
        exact absurd hxa.2 hxa.1
    · exact h
  obtain ⟨k, hk, hkn, hkp⟩ := hrp d hd sp (fun x hx hf => by
    obtain ⟨h1, h2, h3, h4⟩ := hsp x (hdneg x hx) hf
    exact ⟨h1, h2, star_of_supp hg.1 hneq h3 h4⟩)
  obtain ⟨z, hz, hVz⟩ := hg.1 k hk (by
    intro y hy
    rcases Finset.mem_union.1 (hkn hy) with h | h
    · exact hdneg y (Finset.mem_filter.1 h).1
    · obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 h
      have hx' := Finset.mem_filter.1 hx
      exact (hsp x (hdneg x hx'.1) hx'.2).2.2.1 y hyx)
  rcases Finset.mem_union.1 (hkp hz) with h | h
  · obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.1 h
    have hx' := Finset.mem_filter.1 hx
    rw [Finset.mem_erase] at hzx
    exact absurd hVz ((hsp x (hdneg x hx'.1) hx'.2).2.2.2 z hzx.2 hzx.1)
  · exact ⟨z, hdpos z h hVz, hVz⟩

/-- `HyperFull` with the hypothesis clauses of the ground body atoms gives
the old `HyperCl` (ground body atoms kept). -/
theorem hyperCl_of_full {free : α → Prop} [DecidablePred free] {ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {Sr : Finset (PClause α)} {body head : Finset α}
    (hhy : HyperFull ltr Sr body head) (hhyp : ∀ a ∈ body, free a → hypA a ∈ Sr) :
    HyperCl free ltr Sr body head := by
  classical
  intro prem hp
  let pr : α → PClause α := fun a => if free a then hypA a else prem a
  have hmaxH : ∀ a, MaxA ltr (hypA a) a := fun a => ⟨by simp [hypA], fun b hb => by
    simp only [hypA, Finset.mem_singleton] at hb; subst hb; exact hirr _⟩
  obtain ⟨d, hd, hdn, hdp⟩ := hhy pr (fun a ha => by
    by_cases hf : free a
    · simp only [pr, if_pos hf]; exact ⟨hhyp a ha hf, hmaxH a⟩
    · simp only [pr, if_neg hf]; exact hp a ha hf)
  refine ⟨d, hd, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_resF_neg (hdn hx)
    by_cases hf : free a
    · simp only [pr, if_pos hf, hypA, Finset.mem_singleton] at hxa; subst hxa
      simp only [resA, Finset.mem_union, Finset.mem_filter]; exact Or.inl ⟨ha, hf⟩
    · simp only [pr, if_neg hf] at hxa
      simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      exact Or.inr ⟨a, ⟨ha, hf⟩, hxa⟩
  · rcases mem_resF_pos (hdp hx) with ⟨a, ha, hxa⟩ | h
    · by_cases hf : free a
      · simp only [pr, if_pos hf, hypA, Finset.mem_erase, Finset.mem_singleton] at hxa
        exact absurd hxa.2 hxa.1
      · simp only [pr, if_neg hf] at hxa
        simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
        exact Or.inl ⟨a, ⟨ha, hf⟩, hxa⟩
    · simp only [resA, Finset.mem_union]; exact Or.inr h

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **`RealOK.inv` over `XB` with full Hyper in the ground context.** -/
theorem inv_of_rulesB_full {O : List (OClause F Con Rol)}
    {lt ltr : XB F Con Rol Ind → XB F Con Rol Ind → Prop} (hirr : ∀ a, ¬ ltr a a)
    {eqA : XB F Con Rol Ind → Prop} {S Sr : Finset (PClause (XB F Con Rol Ind))}
    {V : XB F Con Rol Ind → Prop}
    (hrs : RSuccCl lt eqA TrigB S Sr)
    (hhy : ∀ oc ∈ O, ∀ o : Ind, HyperFull ltr Sr
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : RPredCl IsGB lt eqA S Sr) (hg : GoodG IsGB lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a, IsGB a → V a → GSupp IsGB ltr Sr V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (.a (invX o a))) →
      ∃ a ∈ oc.head, V (.a (invX o a)) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := inv_full (free := IsGB) hirr (fun a ha hf => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact trig_invX o b (fun h => hf ((isGB_a _).2 h)))
    hrs (hhy oc hoc o) hrp hg hneq (fun a _ hf hV => hgs a hf hV) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

/-- **Every field of `RealOK`** with full Hyper in the ground context
(`HyperFull`) and ground supports (`GSupp`) in place of `HyperCl IsGB`. -/
theorem realOK_of_forest_full {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (r : Real F Con Rol Ind E) (VB : E → XB F Con Rol Ind → Prop)
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) (par : E → Option (E × F)) (G : Con → Ind → Prop)
    (SE Sr : E → Finset (PClause (XB F Con Rol Ind)))
    (lt ltr : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (eqA : XB F Con Rol Ind → Prop)
    (hgood : ∀ e, GoodG IsGB (lt e) (SE e) (VB e))
    (hG : ∀ e B o, VB e (.a (.g B o)) ↔ G B o)
    (hI : ∀ e p i, par e = some (p, i) → ∀ a, IfcB a → (VB e a ↔ VB p (upB i a)))
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = some (e, i))
    (hgc : ∀ B o, r.gc B o ↔ G B o)
    (hrootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o)
    (hrootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o')
    (hrootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o)
    (hindInj : Function.Injective r.ind)
    (hchildNR : ∀ e i o, r.ρ e i = none → r.next e i ≠ r.ind o)
    (hnomExact : ∀ o o', r.gc (nom o) o' ↔ o' = o)
    (hnonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o))))
    (hloc : ∀ e, LocClB O (lt e) (r.ρ e) (SE e))
    (hirr : ∀ e a, ¬ ltr e a a)
    (hrs : ∀ e, RSuccCl (lt e) eqA TrigB (SE e) (Sr e))
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
    (hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (ltr e) (Sr e) (VB e) a) :
    RealOK O nom r := by
  obtain ⟨hgnd, hifc, -⟩ := real_gnd_ifc r VB hVr par G hpar hG hI hgc
  refine ⟨hgnd, hrootC, hrootRo, hrootRi, hindInj, hchildNR, hifc, hnomExact, hnonRoot,
    fun e oc hoc t ht hb => ?_, fun e oc hoc o hb => ?_⟩
  · simp only [hVr] at hb ⊢
    exact loc_of_clB (hloc e) (hgood e) oc hoc t ht hb
  · simp only [hVr] at hb ⊢
    exact inv_of_rulesB_full (hirr e) (hrs e) (hhy e) (hrp e) (hgood e) (hneq e) (hgs e) oc hoc o hb

/-- **The end-to-end model for positive nominals** with full Hyper in the
ground context: `posnom_model` with `HyperFull` and ground supports in place
of `HyperCl IsGB`. -/
theorem posnom_model_full {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc)
    (r : Real F Con Rol Ind E) (VB : E → XB F Con Rol Ind → Prop)
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a))
    (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE Sr : E → Finset (PClause (XB F Con Rol Ind))) (core : E → Finset (XB F Con Rol Ind))
    (lt ltr : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (rk : E → XB F Con Rol Ind → ℕ)
    (eqA : XB F Con Rol Ind → Prop) (G : Con → Ind → Prop)
    (hirr : ∀ e a, ¬ lt e a a) (hirrr : ∀ e a, ¬ ltr e a a)
    (hroot : ∀ e, par e = none →
      GoodG IsGB (lt e) (SE e) (VB e) ∧ ∀ B o, VB e (.a (.g B o)) ↔ G B o)
    (hV : ∀ e p i, par e = some (p, i) →
      VB e = ItrueOver (rk e) (SE e) IfcB (childValB i (VB p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (htm : ∀ e p i, par e = some (p, i) → TermMajor (rk e))
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcB a)
    (hcl : ∀ e p i, par e = some (p, i) →
      PredGClG IsGB (upB i) IfcB (lt p) (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, VB p (upB i a))
    (hdel : ∀ e p i, par e = some (p, i) →
      DeliverCl IsGB (upB i) IfcB (lt p) (lt e) (SE p) (SE e))
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = some (e, i))
    (hgc : ∀ B o, r.gc B o ↔ G B o)
    (hrootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o)
    (hrootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o')
    (hrootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o)
    (hindInj : Function.Injective r.ind)
    (hchildNR : ∀ e i o, r.ρ e i = none → r.next e i ≠ r.ind o)
    (hnomExact : ∀ o o', r.gc (nom o) o' ↔ o' = o)
    (hnonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o))))
    (hloc : ∀ e, LocClB O (lt e) (r.ρ e) (SE e))
    (hrs : ∀ e, RSuccCl (lt e) eqA TrigB (SE e) (Sr e))
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
    (hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (ltr e) (Sr e) (VB e) a)
    {e0 : E} {Q : Con} (hQ : VB e0 (.a (.l (.cx Q)))) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0 := by
  classical
  let G' : XB F Con Rol Ind → Prop := fun a => match a with
    | .a (.g B o) => G B o
    | _ => False
  have hf := ground_forestD (isG := IsGB) upB IfcB gB_ifc gB_up upB_ng dep par hdep SE core lt rk
    VB G' hirr (fun e he => ⟨(hroot e he).1, fun a ha => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
      exact (hroot e he).2 B o⟩) hV hinj (fun e p i h => ifcB_lower (htm e p i h)) hord hbody
    hcl hcore hdel
  have hok := realOK_of_forest_full (nom := nom) r VB hVr par G SE Sr lt ltr eqA (fun e => (hf e).1)
    (fun e B o => (hf e).2.1 (.a (.g B o)) trivial) (fun e => (hf e).2.2) hpar hgc hrootC
    hrootRo hrootRi hindInj hchildNR hnomExact hnonRoot hloc hirrr hrs hhy hrp hneq hgs
  obtain ⟨h1, h2, h3, -⟩ := GroundReal.forest_model hO hok
  exact ⟨h1, h2, h3, (hVr e0 _).2 hQ⟩

end ContextCalculus.CBAlg.GroundHyper
