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

end ContextCalculus.CBAlg.GroundReal
