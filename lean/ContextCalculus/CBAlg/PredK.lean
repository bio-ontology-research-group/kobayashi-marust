import ContextCalculus.CBAlg.SoundB

/-!
# KM's Pred and r-Pred: ground body atoms resolved when the receiver provides them

Section 4.35 of docs/CB-ALGORITHM-PROOF.md found that `PredGClG` (Pred with
every ground body atom copied verbatim) is not what KM derives.  KM's Pred
arrival (engine.rs `pred_from_neighbor`, `pred_local`, `apply_pred_payload`)
copies a ground body atom `B(o)` into the conclusion's body only when the
receiver has **no** clause with `B(o)` maximal (`PredClause::copies_verbatim`
is consulted only when the provider list is empty); otherwise it resolves the
atom against every provider, like a non-ground atom.  The same code receives
r-Pred payloads from the ground context, so `RPredCl IsGB` has the same gap.

This module states the closures with KM's choice and re-proves the model
construction.

* `FreeK isG lt S a`: `a` is ground and no clause of the receiver `S` has it
  maximal.  `PredKCl` (Pred) and `RPredCl (FreeK …)` (r-Pred) are the
  closures with `FreeK` as the set of verbatim-copied atoms.
* `ProvSupp`: every true ground atom that has a provider in `S` has a support
  in `S` (a clause with it maximal, body true, other head atoms false).  This
  is the new obligation: a resolved ground atom needs a premise, and the
  model construction reads ground atoms from the ground model, not from the
  receiver's clauses.
* **`ifc_of_predK`**, **`ground_forestK`**: ground agreement down a tree with
  `PredKCl` and `ProvSupp` of every parent in place of `PredGClG`.
* **`inv_fullK`**, **`posnom_model_fullK`**: the inverse obligation and the
  end-to-end model with KM's Pred and r-Pred.
* **`provSupp_of_deliv`**: `ProvSupp` from a ground support in the ground
  context (`GSupp`) that reaches the receiver up to subsumption, when the two
  orders agree on ground atoms.
* **`predK_step_validB`**, **`rpredK_step_validB`**: the conclusions are
  sound (`resA_validB` holds for any set of copied atoms).
-/

namespace ContextCalculus.CBAlg.PredK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.GroundReal ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.SoundB

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- A ground atom that the receiver does not provide: KM copies it verbatim. -/
def FreeK (isG : α → Prop) (lt : α → α → Prop) (S : Finset (PClause α)) (a : α) : Prop :=
  isG a ∧ ∀ d ∈ S, ¬ MaxA lt d a

noncomputable instance (isG : α → Prop) (lt : α → α → Prop) (S : Finset (PClause α)) :
    DecidablePred (FreeK isG lt S) := Classical.decPred _

/-- **KM's Pred closure**: the image of a child clause over the interface,
with the child's core, resolved in the parent against premises for every body
atom except the ground atoms the parent does not provide (copied). -/
def PredKCl (isG : α → Prop) (upf : α → α) (Ifc : α → Prop)
    (lt : α → α → Prop) (core : Finset α) (SEc SEp : Finset (PClause α)) : Prop :=
  ∀ c ∈ SEc, (∀ a ∈ lits c, Ifc a) → ∀ prem : α → PClause α,
    (∀ a ∈ (c.neg ∪ core).image upf, ¬ FreeK isG lt SEp a → prem a ∈ SEp ∧ MaxA lt (prem a) a) →
    SubX' (resA (FreeK isG lt SEp) ((c.neg ∪ core).image upf) (c.pos.image upf) prem) SEp

/-- Every true provided ground atom is supported. -/
def ProvSupp (isG : α → Prop) (lt : α → α → Prop) (S : Finset (PClause α)) (V : α → Prop) :
    Prop :=
  ∀ a, isG a → V a → (∃ d ∈ S, MaxA lt d a) → SuppA lt S V a

theorem not_freeK {isG : α → Prop} {lt : α → α → Prop} {S : Finset (PClause α)} {a : α}
    (hg : isG a) (h : ¬ FreeK isG lt S a) : ∃ d ∈ S, MaxA lt d a := by
  by_contra h'
  push Not at h'
  exact h ⟨hg, h'⟩

/-- Supports for every atom KM resolves. -/
theorem supp_of_notFreeK {isG : α → Prop} {lt : α → α → Prop} {S : Finset (PClause α)}
    {V : α → Prop} (hp : GoodG isG lt S V) (hps : ProvSupp isG lt S V) :
    ∀ a, V a → ¬ FreeK isG lt S a → SuppA lt S V a := by
  intro a ha hf
  by_cases hg : isG a
  · exact hps a hg ha (not_freeK hg hf)
  · exact hp.2 a ha hg

/-- `GoodG` for KM's copied atoms. -/
theorem goodK {isG : α → Prop} {lt : α → α → Prop} {S : Finset (PClause α)}
    {V : α → Prop} (hp : GoodG isG lt S V) (hps : ProvSupp isG lt S V) :
    GoodG (FreeK isG lt S) lt S V :=
  ⟨hp.1, supp_of_notFreeK hp hps⟩

/-- **The child's interface clauses hold in the parent's view**, with KM's
Pred. -/
theorem ifc_of_predK {isG : α → Prop} {upf : α → α} {Ifc : α → Prop}
    {lt : α → α → Prop} {core : Finset α} {SEc SEp : Finset (PClause α)} {Vp : α → Prop}
    (hcl : PredKCl isG upf Ifc lt core SEc SEp) (hp : GoodG isG lt SEp Vp)
    (hps : ProvSupp isG lt SEp Vp) (hcore : ∀ a ∈ core, Vp (upf a)) :
    ∀ c ∈ SEc, (∀ a ∈ lits c, Ifc a) → c.sat (fun a => Vp (upf a)) := by
  intro c hc hall hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen (FreeK isG lt SEp) hp.1 (supp_of_notFreeK hp hps)
    (hcl c hc hall) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
      rcases Finset.mem_union.1 hb' with h | h
      · exact hb b h
      · exact hcore b h)
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 ha
  exact ⟨b, hb', hVa⟩

/-- **Ground agreement on a forest with KM's Pred** (`ground_forestD` with
`PredKCl` and `ProvSupp` in place of `PredGClG`). -/
theorem ground_forestK {E F : Type} {isG : α → Prop} [DecidablePred isG]
    (upf : F → α → α) (Ifc : α → Prop)
    (hgI : ∀ a, isG a → Ifc a) (hgU : ∀ i a, isG a → upf i a = a)
    (hgN : ∀ i a, ¬ isG a → ¬ isG (upf i a))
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
      PredKCl isG (upf i) Ifc (lt p) (core e) (SE e) (SE p))
    (hps : ∀ e, ProvSupp isG (lt e) (SE e) (V e))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, V p (upf i a))
    (hdel : ∀ e p i, par e = some (p, i) →
      DeliverCl isG (upf i) Ifc (lt p) (lt e) (SE p) (SE e)) :
    ∀ e, GoodG isG (lt e) (SE e) (V e) ∧ (∀ a, isG a → (V e a ↔ G a)) ∧
      ∀ p i, par e = some (p, i) → ∀ a, Ifc a → (V e a ↔ V p (upf i a)) := by
  intro e
  induction h : dep e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rcases hpe : par e with _ | ⟨p, i⟩
    · exact ⟨(hroot e hpe).1, (hroot e hpe).2, fun p i h => by simp at h⟩
    · obtain ⟨hgp, hGp, -⟩ := ih (dep p) (h ▸ hdep e p i hpe) p rfl
      have hVe := hV e p i hpe
      have hsat := local_satG (rk e) (SE e) Ifc (fun a => V p (upf i a)) (hinj e p i hpe)
        (hlow e p i hpe) (hbody e p i hpe)
        (ifc_of_predK (hcl e p i hpe) hgp (hps p) (hcore e p i hpe))
      have hag : ∀ b, Ifc b →
          (ItrueOver (rk e) (SE e) Ifc (fun a => V p (upf i a)) b ↔ V p (upf i b)) :=
        fun b hb => ItrueOver_of_V _ _ _ _ hb
      have hgood : GoodG isG (lt e) (SE e) (ItrueOver (rk e) (SE e) Ifc (fun a => V p (upf i a))) :=
        ⟨hsat, fun a ha hg => by
          by_cases hI : Ifc a
          · exact deliverG (hirr e) (hdel e p i hpe) hgp hsat hag hI hg (hgN i a hg) ha
          · exact produced_suppG (rk e) (SE e) Ifc _ (lt e) (hirr e) (hord e) hI ha⟩
      rw [← hVe] at hgood hag
      refine ⟨hgood, fun a ha => ?_, fun p' i' h' a hI => ?_⟩
      · rw [hag a (hgI a ha), hgU i a ha]; exact hGp a ha
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact hag a hI

/-- **The inverse obligation with KM's r-Pred.**  `inv_fullS` with two sets
of copied atoms: `free` (the ground atoms of the instance, resolved in the
ground context against ground supports) and `fr` (the atoms r-Pred copies
back, KM's `FreeK`), every non-`free` body atom being non-`fr`. -/
theorem inv_fullK {free fr : α → Prop} [DecidablePred free] [DecidablePred fr]
    {lt ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {eqA trig : α → Prop} {S Sr : Finset (PClause α)} {V : α → Prop}
    {body head : Finset α} (htrig : ∀ a ∈ body, ¬ free a → trig a)
    (hfr : ∀ a ∈ body, ¬ free a → ¬ fr a)
    (hrs : RSuccClS lt eqA trig S Sr) (hhy : HyperFull ltr Sr body head)
    (hrp : RPredCl fr lt eqA S Sr) (hg : GoodG fr lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a ∈ body, free a → V a → GSupp free ltr Sr V a)
    (hb : ∀ a ∈ body, V a) : ∃ a ∈ head, V a := by
  classical
  let sp : α → PClause α := fun a =>
    if h : V a ∧ ¬ fr a then Classical.choose (hg.2 a h.1 h.2) else PClause.bot
  have hsp : ∀ a, V a → ¬ fr a → sp a ∈ S ∧ MaxA lt (sp a) a ∧
      (∀ b ∈ (sp a).neg, V b) ∧ ∀ b ∈ (sp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hg.2 a h1 h2)
    simp only [sp, dif_pos (And.intro h1 h2)]
    exact this
  have hhp : ∀ a ∈ body, ¬ free a →
      ∃ d ∈ Sr, MaxA ltr d a ∧ d.neg ⊆ {a} ∧ d.pos ⊆ {a} := by
    intro a ha hf
    obtain ⟨h1, h2, h3, h4⟩ := hsp a (hb a ha) (hfr a ha hf)
    have hst := star_of_supp hg.1 hneq h3 h4
    exact hyp_prem hirr hrp hg.1 (hfr a ha hf) h1 h2 hst h3 h4
      (hrs _ h1 a (htrig a ha hf) h2 hst)
  let hq : α → PClause α := fun a =>
    if h : a ∈ body ∧ ¬ free a then Classical.choose (hhp a h.1 h.2) else PClause.bot
  have hhq : ∀ a ∈ body, ¬ free a → hq a ∈ Sr ∧ MaxA ltr (hq a) a ∧ (hq a).neg ⊆ {a} ∧
      (hq a).pos ⊆ {a} := by
    intro a h1 h2
    have := Classical.choose_spec (hhp a h1 h2)
    simp only [hq, dif_pos (And.intro h1 h2)]
    exact this
  let gp : α → PClause α := fun a =>
    if h : a ∈ body ∧ free a then Classical.choose (hgs a h.1 h.2 (hb a h.1)) else PClause.bot
  have hgp : ∀ a ∈ body, free a → gp a ∈ Sr ∧ MaxA ltr (gp a) a ∧ (∀ b ∈ lits (gp a), free b) ∧
      (∀ b ∈ (gp a).neg, V b) ∧ ∀ b ∈ (gp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hgs a h1 h2 (hb a h1))
    simp only [gp, dif_pos (And.intro h1 h2)]
    exact this
  let pr : α → PClause α := fun a => if free a then gp a else hq a
  obtain ⟨d, hd, hdn, hdp⟩ := hhy pr (fun a ha => by
    by_cases hf : free a
    · simp only [pr, if_pos hf]; exact ⟨(hgp a ha hf).1, (hgp a ha hf).2.1⟩
    · simp only [pr, if_neg hf]; exact ⟨(hhq a ha hf).1, (hhq a ha hf).2.1⟩)
  have hdneg : ∀ x ∈ d.neg, V x := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_resF_neg (hdn hx)
    by_cases hf : free a
    · simp only [pr, if_pos hf] at hxa; exact (hgp a ha hf).2.2.2.1 x hxa
    · simp only [pr, if_neg hf] at hxa
      rw [Finset.mem_singleton.1 ((hhq a ha hf).2.2.1 hxa)]; exact hb a ha
  have hdpos : ∀ x ∈ d.pos, V x → x ∈ head := by
    intro x hx hVx
    rcases mem_resF_pos (hdp hx) with ⟨a, ha, hxa⟩ | h
    · by_cases hf : free a
      · simp only [pr, if_pos hf] at hxa
        exact absurd hVx ((hgp a ha hf).2.2.2.2 x (Finset.mem_erase.1 hxa).2
          (Finset.mem_erase.1 hxa).1)
      · simp only [pr, if_neg hf] at hxa
        exact absurd (Finset.mem_singleton.1 ((hhq a ha hf).2.2.2 (Finset.mem_erase.1 hxa).2))
          (Finset.mem_erase.1 hxa).1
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

/-- **`ProvSupp` from delivered ground supports.**  If every true provided
ground atom has a ground support in the ground context that reaches the
receiver up to subsumption, and the receiver's order on ground atoms is
contained in the ground context's, the receiver supports the atom. -/
theorem provSupp_of_deliv {isG : α → Prop} {lt ltr : α → α → Prop}
    {S Sr : Finset (PClause α)} {V : α → Prop} (hsat : ∀ c ∈ S, c.sat V)
    (hlt : ∀ a b, isG a → isG b → lt a b → ltr a b)
    (hdl : ∀ a, isG a → V a → (∃ d ∈ S, MaxA lt d a) →
      ∃ e ∈ Sr, MaxA ltr e a ∧ (∀ b ∈ lits e, isG b) ∧ (∀ b ∈ e.neg, V b) ∧
        (∀ b ∈ e.pos, b ≠ a → ¬ V b) ∧ SubX' e S) :
    ProvSupp isG lt S V := by
  intro a hga hVa hpr
  obtain ⟨e, -, hme, hge, hen, hep, d, hd, hdn, hdp⟩ := hdl a hga hVa hpr
  have hdneg : ∀ b ∈ d.neg, V b := fun b hb => hen b (hdn hb)
  obtain ⟨x, hx, hVx⟩ := hsat d hd hdneg
  have hxa : x = a := by
    by_contra hne; exact hep x (hdp hx) hne hVx
  subst hxa
  refine ⟨d, hd, ⟨hx, fun b hb hab => ?_⟩, hdneg, fun b hb hba => hep b (hdp hb) hba⟩
  exact hme.2 b (hdp hb) (hlt x b hga (hge b (mem_lits.2 (Or.inr (hdp hb)))) hab)

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **`RealOK.inv` over `XB` with KM's r-Pred.** -/
theorem inv_of_rulesB_fullK {O : List (OClause F Con Rol)}
    {lt ltr : XB F Con Rol Ind → XB F Con Rol Ind → Prop} (hirr : ∀ a, ¬ ltr a a)
    {eqA : XB F Con Rol Ind → Prop} {S Sr : Finset (PClause (XB F Con Rol Ind))}
    {V : XB F Con Rol Ind → Prop}
    (hrs : RSuccClS lt eqA TrigB S Sr)
    (hhy : ∀ oc ∈ O, ∀ o : Ind, HyperFull ltr Sr
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : RPredCl (FreeK IsGB lt S) lt eqA S Sr) (hg : GoodG IsGB lt S V)
    (hps : ProvSupp IsGB lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a, IsGB a → V a → GSupp IsGB ltr Sr V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (.a (invX o a))) →
      ∃ a ∈ oc.head, V (.a (invX o a)) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := inv_fullK (free := IsGB) (fr := FreeK IsGB lt S) hirr
    (fun a ha hf => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact trig_invX o b (fun h => hf ((isGB_a _).2 h)))
    (fun _ _ hf h => hf h.1)
    hrs (hhy oc hoc o) hrp (goodK hg hps) hneq (fun a _ hf hV => hgs a hf hV) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

/-- **The end-to-end model for positive nominals with KM's Pred and r-Pred**:
`posnom_model_fullS` with `PredKCl` for `PredGClG`, `RPredCl (FreeK …)` for
`RPredCl IsGB`, and the new obligation `ProvSupp` at every element. -/
theorem posnom_model_fullK {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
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
      PredKCl IsGB (upB i) IfcB (lt p) (core e) (SE e) (SE p))
    (hps : ∀ e, ProvSupp IsGB (lt e) (SE e) (VB e))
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
    (hrs : ∀ e, RSuccClS (lt e) eqA TrigB (SE e) (Sr e))
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl (FreeK IsGB (lt e) (SE e)) (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
    (hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (ltr e) (Sr e) (VB e) a)
    {e0 : E} {Q : Con} (hQ : VB e0 (.a (.l (.cx Q)))) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0 := by
  classical
  let G' : XB F Con Rol Ind → Prop := fun a => match a with
    | .a (.g B o) => G B o
    | _ => False
  have hf := ground_forestK (isG := IsGB) upB IfcB gB_ifc gB_up upB_ng dep par hdep SE core lt rk
    VB G' hirr (fun e he => ⟨(hroot e he).1, fun a ha => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
      exact (hroot e he).2 B o⟩) hV hinj (fun e p i h => ifcB_lower (htm e p i h)) hord hbody
    hcl hps hcore hdel
  obtain ⟨hgnd, hifc, -⟩ := real_gnd_ifc r VB hVr par G hpar
    (fun e B o => (hf e).2.1 (.a (.g B o)) trivial) (fun e => (hf e).2.2) hgc
  have hok : RealOK O nom r := by
    refine ⟨hgnd, hrootC, hrootRo, hrootRi, hindInj, hchildNR, hifc, hnomExact, hnonRoot,
      fun e oc hoc t ht hb => ?_, fun e oc hoc o hb => ?_⟩
    · simp only [hVr] at hb ⊢
      exact loc_of_clB (hloc e) (hf e).1 oc hoc t ht hb
    · simp only [hVr] at hb ⊢
      exact inv_of_rulesB_fullK (hirrr e) (hrs e) (hhy e) (hrp e) (hf e).1 (hps e) (hneq e)
        (hgs e) oc hoc o hb
  obtain ⟨h1, h2, h3, -⟩ := GroundReal.forest_model hO hok
  exact ⟨h1, h2, h3, (hVr e0 _).2 hQ⟩


/-! ## The run state as one bundle -/

/-- The data of a KM run state read as a realisation: the elements, their
valuations, the tree, the context clauses, the ground context's clauses as
seen by each element, cores, orders and ranks. -/
structure PosRun (F Con Rol Ind E : Type) where
  r : Real F Con Rol Ind E
  VB : E → XB F Con Rol Ind → Prop
  dep : E → ℕ
  par : E → Option (E × F)
  SE : E → Finset (PClause (XB F Con Rol Ind))
  Sr : E → Finset (PClause (XB F Con Rol Ind))
  core : E → Finset (XB F Con Rol Ind)
  lt : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop
  ltr : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop
  rk : E → XB F Con Rol Ind → ℕ
  eqA : XB F Con Rol Ind → Prop
  G : Con → Ind → Prop

/-- **Everything `posnom_model_fullK` asks of a run state**, field by field
(the closure conditions of sections 4.29–4.36 with KM's Pred and r-Pred). -/
structure PosRunOK (O : List (OClause F Con Rol)) (nom : Ind → Con) {E : Type}
    (R : PosRun F Con Rol Ind E) : Prop where
  hVr : ∀ e a, R.r.V e a ↔ R.VB e (.a a)
  hdep : ∀ e p i, R.par e = some (p, i) → R.dep p < R.dep e
  hirr : ∀ e a, ¬ R.lt e a a
  hirrr : ∀ e a, ¬ R.ltr e a a
  hroot : ∀ e, R.par e = none →
    GoodG IsGB (R.lt e) (R.SE e) (R.VB e) ∧ ∀ B o, R.VB e (.a (.g B o)) ↔ R.G B o
  hV : ∀ e p i, R.par e = some (p, i) →
    R.VB e = ItrueOver (R.rk e) (R.SE e) IfcB (childValB i (R.VB p))
  hinj : ∀ e p i, R.par e = some (p, i) → Function.Injective (R.rk e)
  htm : ∀ e p i, R.par e = some (p, i) → TermMajor (R.rk e)
  hord : ∀ e, ∀ c ∈ R.SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, R.lt e a b → R.rk e a < R.rk e b
  hbody : ∀ e p i, R.par e = some (p, i) → ∀ c ∈ R.SE e, ∀ a ∈ c.neg, IfcB a
  hcl : ∀ e p i, R.par e = some (p, i) →
    PredKCl IsGB (upB i) IfcB (R.lt p) (R.core e) (R.SE e) (R.SE p)
  hps : ∀ e, ProvSupp IsGB (R.lt e) (R.SE e) (R.VB e)
  hcore : ∀ e p i, R.par e = some (p, i) → ∀ a ∈ R.core e, R.VB p (upB i a)
  hdel : ∀ e p i, R.par e = some (p, i) →
    DeliverCl IsGB (upB i) IfcB (R.lt p) (R.lt e) (R.SE p) (R.SE e)
  hpar : ∀ e i, R.r.ρ e i = none → HasF (R.r.V e) i → R.par (R.r.next e i) = some (e, i)
  hgc : ∀ B o, R.r.gc B o ↔ R.G B o
  hrootC : ∀ o B, R.r.V (R.r.ind o) (.l (.cx B)) ↔ R.r.gc B o
  hrootRo : ∀ o Q o', R.r.V (R.r.ind o) (.ro Q o') ↔ R.r.gr Q o o'
  hrootRi : ∀ o Q o', R.r.V (R.r.ind o) (.ri Q o') ↔ R.r.gr Q o' o
  hindInj : Function.Injective R.r.ind
  hchildNR : ∀ e i o, R.r.ρ e i = none → R.r.next e i ≠ R.r.ind o
  hnomExact : ∀ o o', R.r.gc (nom o) o' ↔ o' = o
  hnonRoot : ∀ e, (∀ o, e ≠ R.r.ind o) → ∀ o, ¬ R.r.V e (.l (.cx (nom o)))
  hloc : ∀ e, LocClB O (R.lt e) (R.r.ρ e) (R.SE e)
  hrs : ∀ e, RSuccClS (R.lt e) R.eqA TrigB (R.SE e) (R.Sr e)
  hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (R.ltr e) (R.Sr e)
    (oc.body.map (fun a => XB.a (invX o a))).toFinset
    (oc.head.map (fun a => XB.a (invX o a))).toFinset
  hrp : ∀ e, RPredCl (FreeK IsGB (R.lt e) (R.SE e)) (R.lt e) R.eqA (R.SE e) (R.Sr e)
  hneq : ∀ e b, R.eqA b → ¬ R.VB e b
  hgs : ∀ e a, IsGB a → R.VB e a → GSupp IsGB (R.ltr e) (R.Sr e) (R.VB e) a

/-- `posnom_model_fullK` for a bundled run state. -/
theorem posRun_model {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R)
    {e0 : E} {Q : Con} (hQ : R.VB e0 (.a (.l (.cx Q)))) :
    Model R.r.interp O ∧ (∀ o e, R.r.interp.conc (nom o) e ↔ e = R.r.ind o) ∧
      (∀ B o, R.r.interp.conc B (R.r.ind o) ↔ R.r.gc B o) ∧ R.r.interp.conc Q e0 :=
  posnom_model_fullK hO R.r R.VB h.hVr R.dep R.par h.hdep R.SE R.Sr R.core R.lt R.ltr R.rk R.eqA
    R.G h.hirr h.hirrr h.hroot h.hV h.hinj h.htm h.hord h.hbody h.hcl h.hps h.hcore h.hdel h.hpar
    h.hgc h.hrootC h.hrootRo h.hrootRi h.hindInj h.hchildNR h.hnomExact h.hnonRoot h.hloc h.hrs
    h.hhy h.hrp h.hneq h.hgs hQ

/-- **The two-way readout of a subsumption from a bundled run state.**
`e0` is the query element (a root of the tree, reading the query context's
clauses `SE e0`), `hsound` the soundness invariant (`run_validB`), `hB`
KM's readout convention (section 4.35). -/
theorem posRun_entails_iff {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {R : PosRun F Con Rol Ind E} (h : PosRunOK O nom R)
    {e0 : E} (he0 : R.par e0 = none) {Q B : Con} (hQ : R.VB e0 (.a (.l (.cx Q))))
    (hsound : ∀ c ∈ R.SE e0, ValidB O nom {.a (.l (.cx Q))} c)
    (hB : ∀ c ∈ R.SE e0, MaxA (R.lt e0) c (.a (.l (.cx B))) →
      c.pos ⊆ {.a (.l (.cx B))} ∧ c.neg ⊆ {.a (.l (.cx Q))}) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx Q))} ∧ c.pos ⊆ {.a (.l (.cx B))}) ↔
      EntailsNom O nom Q B :=
  posnom_entails_iff h.hVr hsound (posRun_model hO h hQ) (h.hroot e0 he0).1 hB

/-- **The two-way readout of consistency from a bundled run state**: when
the ground context `SG` has no empty clause, the run state meets
`PosRunOK` and has a query element. -/
theorem posRun_consistent_iff (o : Ind) {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {SG : Finset (PClause (XB F Con Rol Ind))}
    (hsound : ∀ c ∈ SG, ValidB O nom ∅ c)
    (hcomp : PClause.bot ∉ SG → ∃ (E : Type) (R : PosRun F Con Rol Ind E), PosRunOK O nom R ∧
      ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    PClause.bot ∉ SG ↔ ConsistentNom O nom := by
  constructor
  · intro hb
    obtain ⟨E, R, h, e0, Q, hQ⟩ := hcomp hb
    obtain ⟨hm, hn, -⟩ := posRun_model hO h hQ
    exact ⟨E, R.r.interp, hm, fun o => ⟨R.r.ind o, hn o⟩⟩
  · intro hc hb
    exact not_consistentNom_of_validB o (hsound _ hb) hc

/-- **The head part of the readout convention from the order.**  If `B(x)`
lies below every other head atom of the query context (calc.rs's order with
the queried atom least) and the clauses with `B(x)` maximal have their body
in the core, the convention `hB` of `posRun_entails_iff` holds. -/
theorem hB_of_least {α : Type} [DecidableEq α] {SQ : Finset (PClause α)} {lt : α → α → Prop}
    {Q B : α} (hleast : ∀ c ∈ SQ, ∀ b ∈ c.pos, b ≠ B → lt B b)
    (hbody : ∀ c ∈ SQ, MaxA lt c B → c.neg ⊆ {Q}) :
    ∀ c ∈ SQ, MaxA lt c B → c.pos ⊆ {B} ∧ c.neg ⊆ {Q} := by
  intro c hc hm
  refine ⟨fun b hb => ?_, hbody c hc hm⟩
  by_contra hne
  exact hm.2 b hb (hleast c hc b hb (fun h => hne (Finset.mem_singleton.2 h)))

/-! ## Soundness of KM's conclusions -/

variable {O : List (OClause F Con Rol)} {nom : Ind → Con}

/-- The conclusion of `PredKCl` is valid in the parent (KM's choice of copied
atoms is one choice of `free` in `resA_validB`). -/
theorem predK_step_validB {K Kc : Finset (XB F Con Rol Ind)} (i : F)
    {lt : XB F Con Rol Ind → XB F Con Rol Ind → Prop} {S : Finset (PClause (XB F Con Rol Ind))}
    {c : PClause (XB F Con Rol Ind)} (hc : ValidB O nom Kc c)
    (hif : ∀ a ∈ c.neg ∪ c.pos ∪ Kc, IfcB a) {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ (c.neg ∪ Kc).image (upB i), ¬ FreeK IsGB lt S a → ValidB O nom K (prem a)) :
    ValidB O nom K
      (resA (FreeK IsGB lt S) ((c.neg ∪ Kc).image (upB i)) (c.pos.image (upB i)) prem) :=
  resA_validB _ (pred_validB i hc hif) hprem

/-- The conclusion of KM's r-Pred is valid in the receiver. -/
theorem rpredK_step_validB {K : Finset (XB F Con Rol Ind)}
    {lt : XB F Con Rol Ind → XB F Con Rol Ind → Prop} {S : Finset (PClause (XB F Con Rol Ind))}
    {d : PClause (XB F Con Rol Ind)} (hd : ValidB O nom ∅ d)
    {prem : XB F Con Rol Ind → PClause (XB F Con Rol Ind)}
    (hprem : ∀ a ∈ d.neg, ¬ FreeK IsGB lt S a → ValidB O nom K (prem a)) :
    ValidB O nom K (resA (FreeK IsGB lt S) d.neg d.pos prem) :=
  rpred_step_validB _ hd hprem

end ContextCalculus.CBAlg.PredK
