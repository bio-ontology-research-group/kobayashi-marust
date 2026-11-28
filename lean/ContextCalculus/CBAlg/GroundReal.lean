import ContextCalculus.CBAlg.GroundSk

/-!
# The realisation obligations over `XB`, and the composed model

`Redirect.redirect_model` turns a realisation meeting `RealOK` into a model
with the exact nominal semantics.  This module derives every field of
`RealOK` from the forest of `GroundSk` (valuations over KM's interface `XB`)
and closure conditions over `XB`:

* `gnd`, `ifc`: `GroundSk.real_gnd_ifc` (ground agreement down the forest);
* `loc`: **`loc_of_clB`** from `LocClB` (Hyper at the element over extended
  atoms, every neighbour target the engine binds: `y`, a non-redirected
  `f_i(x)`, an individual; ground body atoms kept, as in the paper where
  ground atoms are interface atoms of every non-root element);
* `inv`: **`inv_of_rulesB`** from r-Succ with condition (*), Hyper in the
  ground context and r-Pred (`GroundRules`), over `XB`;
* the remaining fields (`rootC`, `rootRo`, `rootRi`, `indInj`, `childNR`,
  `nomExact`, `nonRoot`) as hypotheses.

**`realOK_of_forest`** assembles them; **`forest_model`** composes with
`redirect_model`; **`forest_sat`**: a query element whose valuation makes
`Q(x)` true is an instance of `Q` in a model of the clauses with
`{o}^I = {o}`.  The hypotheses that stay are listed in section 4.32 of
docs/CB-ALGORITHM-PROOF.md.
-/

namespace ContextCalculus.CBAlg.GroundReal

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk

set_option linter.unusedSectionVars false

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- Hyper at an element over `XB` for every ontology clause and every
admissible neighbour target, ground body atoms kept. -/
def LocClB (O : List (OClause F Con Rol)) (lt : XB F Con Rol Ind → XB F Con Rol Ind → Prop)
    (ρ : F → Option Ind) (SE : Finset (PClause (XB F Con Rol Ind))) : Prop :=
  ∀ oc ∈ O, ∀ t : NX F Ind, AdmT ρ t →
    HyperCl IsGB lt SE (oc.body.map (fun a => XB.a (instX ρ (fun _ => t) a))).toFinset
      (oc.head.map (fun a => XB.a (instX ρ (fun _ => t) a))).toFinset

/-- **`RealOK.loc` from Hyper over `XB`.** -/
theorem loc_of_clB {O : List (OClause F Con Rol)}
    {lt : XB F Con Rol Ind → XB F Con Rol Ind → Prop} {ρ : F → Option Ind}
    {SE : Finset (PClause (XB F Con Rol Ind))} {V : XB F Con Rol Ind → Prop}
    (hcl : LocClB O lt ρ SE) (hg : GoodG IsGB lt SE V) :
    ∀ oc ∈ O, ∀ t : NX F Ind, AdmT ρ t →
      (∀ a ∈ oc.body, V (.a (instX ρ (fun _ => t) a))) →
        ∃ a ∈ oc.head, V (.a (instX ρ (fun _ => t) a)) := by
  intro oc hoc t ht hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen IsGB hg.1 hg.2 (hcl oc hoc t ht) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

theorem isGB_a (x : XA F Con Rol Ind) : IsGB (XB.a x) ↔ IsG x := by
  cases x <;> simp [IsGB, IsG]

/-- r-Succ triggers over `XB`: `B(x)`, `R(x, o)`, `R(o, x)`. -/
def TrigB : XB F Con Rol Ind → Prop
  | .a a => TrigX a
  | _ => False

/-- **`RealOK.inv` from r-Succ, ground Hyper and r-Pred over `XB`.** -/
theorem inv_of_rulesB {O : List (OClause F Con Rol)}
    {lt ltr : XB F Con Rol Ind → XB F Con Rol Ind → Prop} (hirr : ∀ a, ¬ ltr a a)
    {eqA : XB F Con Rol Ind → Prop} {S Sr : Finset (PClause (XB F Con Rol Ind))}
    {V : XB F Con Rol Ind → Prop}
    (hrs : RSuccCl lt eqA TrigB S Sr)
    (hhy : ∀ oc ∈ O, ∀ o : Ind, HyperCl IsGB ltr Sr
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : RPredCl IsGB lt eqA S Sr) (hg : GoodG IsGB lt S V) (hneq : ∀ b, eqA b → ¬ V b) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (.a (invX o a))) →
      ∃ a ∈ oc.head, V (.a (invX o a)) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_supp IsGB hg.1 hg.2 (fun prem hp =>
    invCl_of_rules IsGB hirr (fun a ha hf => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
        exact trig_invX o b (fun h => hf ((isGB_a _).2 h)))
      hrs (hhy oc hoc o) hrp prem (fun a ha hf =>
        ⟨(hp a ha hf).1, (hp a ha hf).2.1,
          star_of_supp hg.1 hneq (hp a ha hf).2.2.1 (hp a ha hf).2.2.2⟩)) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

/-- **Every field of `RealOK` from the forest and the closure conditions.**
The valuations of the realisation are `XB` valuations (`VB`) read on `XA`;
every element (the individuals included) is good for its extended clause set
and reads the ground model `G`; a non-redirected existing successor is a
child in the forest with the interface agreement of `ground_forestB`; each
element's clause set is closed under Hyper over `XB` (`LocClB`), and under
r-Succ / r-Pred against its copy `Sr e` of the ground context, which is
closed under Hyper for the inverse instances. -/
theorem realOK_of_forest {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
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
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperCl IsGB (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b) :
    RealOK O nom r := by
  obtain ⟨hgnd, hifc, -⟩ := real_gnd_ifc r VB hVr par G hpar hG hI hgc
  refine ⟨hgnd, hrootC, hrootRo, hrootRi, hindInj, hchildNR, hifc, hnomExact, hnonRoot,
    fun e oc hoc t ht hb => ?_, fun e oc hoc o hb => ?_⟩
  · simp only [hVr] at hb ⊢
    exact loc_of_clB (hloc e) (hgood e) oc hoc t ht hb
  · simp only [hVr] at hb ⊢
    exact inv_of_rulesB (hirr e) (hrs e) (hhy e) (hrp e) (hgood e) (hneq e) oc hoc o hb

/-- **The composed model.**  Under the hypotheses of `realOK_of_forest` and
for clauses of KM's normal form without number restrictions (`RShape`), the
redirected interpretation is a model of the clauses, `{o}` denotes exactly
the individual `o`, and the individuals carry the ground model. -/
theorem forest_model {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {r : Real F Con Rol Ind E} (h : RealOK O nom r) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧
      (∀ R o o', r.interp.role R (r.ind o) (r.ind o') ↔ r.gr R o o') :=
  redirect_model hO h

/-- **Readout of satisfiability.**  A query element `e0` whose valuation makes
`Q(x)` true is an instance of `Q` in the composed model. -/
theorem forest_sat {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc) {r : Real F Con Rol Ind E} (h : RealOK O nom r)
    {VB : E → XB F Con Rol Ind → Prop} (hVr : ∀ e a, r.V e a ↔ VB e (.a a))
    {e0 : E} {Q : Con} (hQ : VB e0 (.a (.l (.cx Q)))) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      r.interp.conc Q e0 :=
  ⟨(redirect_model hO h).1, (redirect_model hO h).2.1, (hVr e0 _).2 hQ⟩

/-! ## Delivery: supports of a child's interface atoms -/

section Deliver

variable {α : Type} [DecidableEq α]

/-- `d`, a clause of the child, covers the atom `a` (the child's view of the
parent's `upf a`) of the parent's clause `c` (Succ's covering clause, as
`SuccCovers` of `Basic.lean`, any atom type; a body atom may also be read
directly in `c`'s body, as the ground body atoms Pred copies verbatim). -/
def CoversG (upf : α → α) (Ifc : α → Prop) (ltp ltc : α → α → Prop) (SEp : Finset (PClause α))
    (c : PClause α) (a : α) (d : PClause α) : Prop :=
  (∀ b ∈ d.neg, Ifc b ∧ (upf b ∈ c.neg ∨ ∃ e ∈ SEp, MaxA ltp e (upf b) ∧ e.neg ⊆ c.neg ∧
      e.pos.erase (upf b) ⊆ c.pos.erase (upf a))) ∧
  (∀ b ∈ d.pos, b ≠ a → Ifc b ∧ upf b ∈ c.pos.erase (upf a)) ∧
  (∀ b ∈ d.pos, b ≠ a → ¬ ltc a b)

/-- Delivery closure: for every parent clause with a maximal atom that is the
parent's view of a non-ground child interface atom, the child holds a covering
clause (Succ) or the hypothesis `a → a` (r-Succ of the predecessor's
concepts). -/
def DeliverCl (isG : α → Prop) (upf : α → α) (Ifc : α → Prop) (ltp ltc : α → α → Prop)
    (SEp SEc : Finset (PClause α)) : Prop :=
  ∀ c ∈ SEp, ∀ a, Ifc a → ¬ isG a → MaxA ltp c (upf a) →
    (∃ d ∈ SEc, CoversG upf Ifc ltp ltc SEp c a d) ∨ hypA a ∈ SEc

/-- **Delivery.**  A true non-ground interface atom of the child whose
parent view is true and non-ground is supported in the child. -/
theorem deliverG {isG : α → Prop} {upf : α → α} {Ifc : α → Prop} {ltp ltc : α → α → Prop}
    (hirr : ∀ a, ¬ ltc a a) {SEp SEc : Finset (PClause α)} {Vp Vc : α → Prop}
    (hcl : DeliverCl isG upf Ifc ltp ltc SEp SEc) (hp : GoodG isG ltp SEp Vp)
    (hsatc : ∀ d ∈ SEc, d.sat Vc) (hag : ∀ b, Ifc b → (Vc b ↔ Vp (upf b)))
    {a : α} (hI : Ifc a) (hg : ¬ isG a) (hgu : ¬ isG (upf a)) (ha : Vc a) :
    SuppA ltc SEc Vc a := by
  obtain ⟨c, hc, hmax, hcn, hcp⟩ := hp.2 (upf a) ((hag a hI).1 ha) hgu
  rcases hcl c hc a hI hg hmax with ⟨d, hd, h1, h2, h3⟩ | hh
  · have hrest : ∀ x ∈ c.pos.erase (upf a), ¬ Vp x := fun x hx =>
      hcp x (Finset.mem_erase.1 hx).2 (Finset.mem_erase.1 hx).1
    have hbody : ∀ b ∈ d.neg, Vc b := by
      intro b hb
      obtain ⟨hIb, hin | ⟨e, he, -, hen, hep⟩⟩ := h1 b hb
      · exact (hag b hIb).2 (hcn _ hin)
      obtain ⟨x, hx, hJx⟩ := hp.1 e he (fun y hy => hcn y (hen hy))
      by_cases hxb : x = upf b
      · exact (hag b hIb).2 (hxb ▸ hJx)
      · exact absurd hJx (hrest x (hep (Finset.mem_erase.2 ⟨hxb, hx⟩)))
    have hoth : ∀ b ∈ d.pos, b ≠ a → ¬ Vc b := fun b hb hne hV =>
      hrest _ (h2 b hb hne).2 ((hag b (h2 b hb hne).1).1 hV)
    obtain ⟨x, hx, hVx⟩ := hsatc d hd hbody
    have hxa : x = a := by
      by_contra hne; exact hoth x hx hne hVx
    subst hxa
    refine ⟨d, hd, ⟨hx, fun b hb => ?_⟩, hbody, hoth⟩
    by_cases hb' : b = x
    · subst hb'; exact hirr _
    · exact h3 b hb hb'
  · refine ⟨hypA a, hh, ⟨by simp [hypA], fun b hb => ?_⟩, fun b hb => ?_, fun b hb hne => ?_⟩
    · simp only [hypA, Finset.mem_singleton] at hb; subst hb; exact hirr _
    · simp only [hypA, Finset.mem_singleton] at hb; subst hb; exact ha
    · simp only [hypA, Finset.mem_singleton] at hb; exact absurd hb hne

/-- **Pred provenance of a delivered atom.**  The parent clause `c` is a
weakening of the Pred image of a child clause `d` in which `a` is maximal:
premises for the non-ground body atoms with their atom maximal (and below the
delivered atom `upf a`), ground body atoms copied, every head atom mapped.
For `R(x, o)` this is the only way the parent gets `R(f_i(x), o)` (no Succ
rule creates it, calc.rs `is_succ_trigger`); `d` is the child's own clause,
e.g. the result of Join with the ground context. -/
def PredOrig (isG : α → Prop) [DecidablePred isG] (upf : α → α) (Ifc : α → Prop)
    (ltp ltc : α → α → Prop) (SEc SEp : Finset (PClause α)) (c : PClause α) (a : α) : Prop :=
  ∃ d ∈ SEc, a ∈ d.pos ∧ (∀ b ∈ lits d, Ifc b) ∧ (∀ b ∈ d.pos, b ≠ a → ¬ ltc a b) ∧
    ∃ prem : α → PClause α,
      (∀ b ∈ d.neg.image upf, ¬ isG b → prem b ∈ SEp ∧ MaxA ltp (prem b) b ∧ ltp b (upf a)) ∧
      Strengthens (resA isG (d.neg.image upf) (d.pos.image upf) prem) c

/-- Pred provenance gives Succ's covering clause. -/
theorem coversG_of_pred {isG : α → Prop} [DecidablePred isG] {upf : α → α} {Ifc : α → Prop}
    {ltp ltc : α → α → Prop} {SEc SEp : Finset (PClause α)}
    (hinjI : ∀ a b, Ifc a → Ifc b → upf a = upf b → a = b)
    {c : PClause α} {a : α} (hIa : Ifc a) (h : PredOrig isG upf Ifc ltp ltc SEc SEp c a) :
    ∃ d ∈ SEc, CoversG upf Ifc ltp ltc SEp c a d := by
  obtain ⟨d, hd, -, hI, hord, prem, hprem, hsn, hsp⟩ := h
  refine ⟨d, hd, fun b hb => ⟨hI b (mem_lits.2 (Or.inl hb)), ?_⟩,
    fun b hb hba => ⟨hI b (mem_lits.2 (Or.inr hb)), ?_⟩, hord⟩
  · have hub : upf b ∈ d.neg.image upf := Finset.mem_image_of_mem _ hb
    by_cases hg : isG (upf b)
    · exact Or.inl (hsn (Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hub, hg⟩))))
    · obtain ⟨hpS, hpM, hlt⟩ := hprem _ hub hg
      refine Or.inr ⟨prem (upf b), hpS, hpM, fun x hx => hsn (Finset.mem_union.2 (Or.inr
        (Finset.mem_biUnion.2 ⟨upf b, Finset.mem_filter.2 ⟨hub, hg⟩, hx⟩))), fun x hx => ?_⟩
      refine Finset.mem_erase.2 ⟨fun hxa => ?_, hsp (Finset.mem_union.2 (Or.inl
        (Finset.mem_biUnion.2 ⟨upf b, Finset.mem_filter.2 ⟨hub, hg⟩, hx⟩)))⟩
      subst hxa
      exact hpM.2 _ (Finset.mem_erase.1 hx).2 hlt
  · exact Finset.mem_erase.2 ⟨fun h' => hba (hinjI b a (hI b (mem_lits.2 (Or.inr hb))) hIa h'),
      hsp (Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ hb)))⟩

/-- **Delivery from Pred provenance**: if every parent clause with a maximal
parent view of a non-ground child interface atom has Pred provenance (or
the child holds the r-Succ hypothesis), `DeliverCl` holds. -/
theorem deliverCl_of_pred {isG : α → Prop} [DecidablePred isG] {upf : α → α} {Ifc : α → Prop}
    {ltp ltc : α → α → Prop} {SEp SEc : Finset (PClause α)}
    (hinjI : ∀ a b, Ifc a → Ifc b → upf a = upf b → a = b)
    (horig : ∀ c ∈ SEp, ∀ a, Ifc a → ¬ isG a → MaxA ltp c (upf a) →
      PredOrig isG upf Ifc ltp ltc SEc SEp c a ∨ hypA a ∈ SEc) :
    DeliverCl isG upf Ifc ltp ltc SEp SEc := by
  intro c hc a hI hg hmax
  rcases horig c hc a hI hg hmax with h | h
  · exact Or.inl (coversG_of_pred hinjI hI h)
  · exact Or.inr h

/-- **Ground agreement on a forest with delivery**, any atom type:
`ground_forestG` with the supports of the children's interface atoms from
`DeliverCl` instead of a hypothesis. -/
theorem ground_forestD {E F : Type} {isG : α → Prop} [DecidablePred isG]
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
      PredGClG isG (upf i) Ifc (lt p) (core e) (SE e) (SE p))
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
        (hlow e p i hpe) (hbody e p i hpe) (ifc_of_predG (hcl e p i hpe) hgp (hcore e p i hpe))
      have hag : ∀ b, Ifc b →
          (ItrueOver (rk e) (SE e) Ifc (fun a => V p (upf i a)) b ↔ V p (upf i b)) :=
        fun b hb => ItrueOver_of_V _ _ _ _ hb
      have hs := ground_stepG (hirr e) (hinj e p i hpe) (hlow e p i hpe) (hord e)
        (hbody e p i hpe) (hcl e p i hpe) hgp (hcore e p i hpe) (fun a hI hg hVp =>
          deliverG (hirr e) (hdel e p i hpe) hgp hsat hag hI hg (hgN i a hg) ((hag a hI).2 hVp))
      rw [← hVe] at hs
      refine ⟨hs.1, fun a ha => ?_, fun p' i' h' a hI => ?_⟩
      · rw [hs.2 a (hgI a ha), hgU i a ha]; exact hGp a ha
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        exact hs.2 a hI

end Deliver

/-- `upB` keeps non-ground atoms non-ground. -/
theorem upB_ng (i : F) (a : XB F Con Rol Ind) (h : ¬ IsGB a) : ¬ IsGB (upB i a) := by
  rcases a with (a | _ | _ | _ | _) | _ | _ <;> simp_all [IsGB, upB]

/-- `upB` is injective on KM's interface (as `up_injOn`). -/
theorem upB_injOn (i : F) (a b : XB F Con Rol Ind) (ha : IfcB a) (hb : IfcB b)
    (h : upB i a = upB i b) : a = b := by
  rcases a with ((a | _ | _ | _ | _) | _ | _) <;> rcases b with ((b | _ | _ | _ | _) | _ | _) <;>
    simp_all [upB, IfcB]
  · rcases a with _ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ <;>
      rcases b with _ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ <;> simp_all [up, LA.isV]

/-- **The end-to-end model for positive nominals.**  A forest over KM's
interface `XB` (roots good and reading `G`, every child the candidate model
over its parent's view, Pred with ground atoms, Succ/r-Succ delivery) whose
elements meet the local closure conditions over `XB`, read as a realisation:
the redirected interpretation is a model of the clauses with `{o}^I = {o}`
in which the query element `e0` is in `Q`. -/
theorem posnom_model {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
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
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperCl IsGB (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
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
  have hok := realOK_of_forest (nom := nom) r VB hVr par G SE Sr lt ltr eqA (fun e => (hf e).1)
    (fun e B o => (hf e).2.1 (.a (.g B o)) trivial) (fun e => (hf e).2.2) hpar hgc hrootC
    hrootRo hrootRi hindInj hchildNR hnomExact hnonRoot hloc hirrr hrs hhy hrp hneq
  obtain ⟨h1, h2, h3, -⟩ := forest_model hO hok
  exact ⟨h1, h2, h3, (hVr e0 _).2 hQ⟩

end ContextCalculus.CBAlg.GroundReal
