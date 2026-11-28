import ContextCalculus.CBAlg.GroundAgree

/-!
# `InvCl` from the separate rules r-Succ, Hyper in the ground context, r-Pred

`RedirectInv.InvCl` is a statement about the composite of three engine
steps.  This module states the three steps separately, over the extended
clauses `S` of a sending context and the ground context's clauses `Sr` in the
sender's coordinates (the ground context's `y` written as the sender's `x`),
and shows that their closure gives `InvCl` for the premises the engine
actually uses:

* `StarOK eqA S c a`: condition (*) of r-Succ (arXiv:1805.01396, Table 3) for
  the premise `c` with trigger `a`: no clause of `S` has its body inside
  `c`'s body and its head inside `c`'s other head atoms plus equality
  literals (`eqA`: the atoms `x ≈ o`, `y ≈ o`, `x ≈ y` of a language that has
  them; the zero-literal case, a strictly stronger clause, is included).
* `RSuccCl`: every maximal trigger atom (`B(x)`, `R(x, o)`, `R(o, x)`; KM
  offers central labels over root edges, docs/NOMINALS-CB.md sections 12,
  13.3) of a clause meeting (*) has its hypothesis `A → A` in `Sr`.
* `HyperCl`: Hyper closure of `Sr` for an instance, ground atoms kept.
* `RPredCl`: r-Pred: every clause of `Sr` is resolved against premises of `S`
  meeting (*) on its non-ground body atoms, ground body atoms copied verbatim.

Results.

* `star_of_supp`: a support meets (*) when the valuation makes no equality
  literal true (the element is not merged with an individual or with its
  predecessor; the other case is the merge route).
* `hyper_sat_supp`: `RedirectInv.hyper_sat_gen` where the closure hypothesis
  may use that the premises are supports.
* **`invCl_of_rules`**: the three closures give the composite resolvent for
  premises meeting (*).
* **`inv_of_rules`**: `RealOK.inv` at an element whose valuation satisfies
  `S`, supports its non-ground atoms and makes no equality literal true, from
  `RSuccCl`, `HyperCl` and `RPredCl`.

What is still assumed: in the ground context the ground body atoms of the
instance are kept (`free`), which is what Hyper does when the ground context
holds their hypotheses `B(o) → B(o)` (r-Succ of `B(o)`, KM's offers of
individual labels) and otherwise needs ground premises (not modelled).
-/

namespace ContextCalculus.CBAlg.GroundRules

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- Condition (*) of r-Succ for the premise `c` with trigger `a`. -/
def StarOK (eqA : α → Prop) (S : Finset (PClause α)) (c : PClause α) (a : α) : Prop :=
  ¬ ∃ d ∈ S, d.neg ⊆ c.neg ∧ ∀ b ∈ d.pos, b ∈ c.pos.erase a ∨ eqA b

/-- A support meets (*) when no equality literal is true. -/
theorem star_of_supp {eqA : α → Prop} {S : Finset (PClause α)} {V : α → Prop}
    (hsat : ∀ d ∈ S, d.sat V) (hneq : ∀ b, eqA b → ¬ V b) {c : PClause α} {a : α}
    (hcn : ∀ b ∈ c.neg, V b) (hcp : ∀ b ∈ c.pos, b ≠ a → ¬ V b) : StarOK eqA S c a := by
  rintro ⟨d, hd, hdn, hdp⟩
  obtain ⟨b, hb, hVb⟩ := hsat d hd (fun b hb => hcn b (hdn hb))
  rcases hdp b hb with h | h
  · exact hcp b (Finset.mem_erase.1 h).2 (Finset.mem_erase.1 h).1 hVb
  · exact hneq b h hVb

/-- The hypothesis clause. -/
def hypA (a : α) : PClause α := ⟨{a}, {a}⟩

/-- r-Succ into the ground context. -/
def RSuccCl (lt : α → α → Prop) (eqA trig : α → Prop) (S Sr : Finset (PClause α)) : Prop :=
  ∀ c ∈ S, ∀ a, trig a → MaxA lt c a → StarOK eqA S c a → hypA a ∈ Sr

/-- Hyper closure of the ground context for one instance `body → head`, the
`free` (ground) body atoms kept. -/
def HyperCl (free : α → Prop) [DecidablePred free] (ltr : α → α → Prop) (Sr : Finset (PClause α))
    (body head : Finset α) : Prop :=
  ∀ prem : α → PClause α, (∀ a ∈ body, ¬ free a → prem a ∈ Sr ∧ MaxA ltr (prem a) a) →
    SubX' (resA free body head prem) Sr

/-- r-Pred back to the sender, premises meeting (*). -/
def RPredCl (free : α → Prop) [DecidablePred free] (lt : α → α → Prop) (eqA : α → Prop)
    (S Sr : Finset (PClause α)) : Prop :=
  ∀ d ∈ Sr, ∀ prem : α → PClause α,
    (∀ a ∈ d.neg, ¬ free a → prem a ∈ S ∧ MaxA lt (prem a) a ∧ StarOK eqA S (prem a) a) →
    SubX' (resA free d.neg d.pos prem) S

theorem resA_mono (free : α → Prop) [DecidablePred free] {b1 b2 h1 h2 : Finset α}
    (hb : b1 ⊆ b2) (hh : h1 ⊆ h2) (prem : α → PClause α) :
    (resA free b1 h1 prem).neg ⊆ (resA free b2 h2 prem).neg ∧
      (resA free b1 h1 prem).pos ⊆ (resA free b2 h2 prem).pos := by
  constructor
  · intro x hx
    simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨h, h'⟩ | ⟨a, ⟨ha, ha'⟩, hxa⟩
    · exact Or.inl ⟨hb h, h'⟩
    · exact Or.inr ⟨a, ⟨hb ha, ha'⟩, hxa⟩
  · intro x hx
    simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨a, ⟨ha, ha'⟩, hxa⟩ | h
    · exact Or.inl ⟨a, ⟨hb ha, ha'⟩, hxa⟩
    · exact Or.inr (hh h)

/-- **The composite from the three rules.** -/
theorem invCl_of_rules (free : α → Prop) [DecidablePred free] {lt ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {eqA trig : α → Prop} {S Sr : Finset (PClause α)}
    {body head : Finset α} (htrig : ∀ a ∈ body, ¬ free a → trig a)
    (hrs : RSuccCl lt eqA trig S Sr) (hhy : HyperCl free ltr Sr body head)
    (hrp : RPredCl free lt eqA S Sr) (prem : α → PClause α)
    (hp : ∀ a ∈ body, ¬ free a → prem a ∈ S ∧ MaxA lt (prem a) a ∧ StarOK eqA S (prem a) a) :
    SubX' (resA free body head prem) S := by
  classical
  obtain ⟨d, hd, hdn, hdp⟩ := hhy hypA (fun a ha hf => ⟨hrs _ (hp a ha hf).1 a (htrig a ha hf)
    (hp a ha hf).2.1 (hp a ha hf).2.2, by simp [hypA], fun b hb => by
      simp only [hypA, Finset.mem_singleton] at hb; subst hb; exact hirr _⟩)
  have hdn' : d.neg ⊆ body := by
    intro x hx
    have := hdn hx
    simp only [resA, hypA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_singleton] at this
    rcases this with ⟨h, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩
    · exact h
    · exact ha
  have hdp' : d.pos ⊆ head := by
    intro x hx
    have := hdp hx
    simp only [resA, hypA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_singleton] at this
    rcases this with ⟨a, -, hne, rfl⟩ | h
    · exact absurd rfl hne
    · exact h
  obtain ⟨e, he, hen, hep⟩ := hrp d hd prem (fun a ha hf => hp a (hdn' ha) hf)
  have hm := resA_mono free hdn' hdp' prem
  exact ⟨e, he, hen.trans hm.1, hep.trans hm.2⟩

/-- `hyper_sat_gen`, the closure used only for supports. -/
theorem hyper_sat_supp {lt : α → α → Prop} {S : Finset (PClause α)} {V : α → Prop}
    (free : α → Prop) [DecidablePred free] (hsat : ∀ c ∈ S, c.sat V)
    (hsupp : ∀ a, V a → ¬ free a → SuppA lt S V a) {body head : Finset α}
    (hcl : ∀ prem : α → PClause α, (∀ a ∈ body, ¬ free a → prem a ∈ S ∧ MaxA lt (prem a) a ∧
      (∀ b ∈ (prem a).neg, V b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ V b) →
      SubX' (resA free body head prem) S)
    (hb : ∀ a ∈ body, V a) : ∃ a ∈ head, V a := by
  classical
  let prem : α → PClause α := fun a =>
    if h : V a ∧ ¬ free a then Classical.choose (hsupp a h.1 h.2) else PClause.bot
  have hprem : ∀ a, V a → ¬ free a → prem a ∈ S ∧ MaxA lt (prem a) a ∧
      (∀ b ∈ (prem a).neg, V b) ∧ ∀ b ∈ (prem a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hsupp a h1 h2)
    simp only [prem, dif_pos (And.intro h1 h2)]
    exact this
  obtain ⟨d, hd, hdn, hdp⟩ := hcl prem (fun a ha hf => hprem a (hb a ha) hf)
  obtain ⟨x, hx, hVx⟩ := hsat d hd (by
    intro b hb'
    rcases Finset.mem_union.1 (hdn hb') with h | h
    · exact hb b (Finset.mem_filter.1 h).1
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 h
      have ha' := Finset.mem_filter.1 ha
      exact (hprem a (hb a ha'.1) ha'.2).2.2.1 b hba)
  rcases Finset.mem_union.1 (hdp hx) with h | h
  · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 h
    have ha' := Finset.mem_filter.1 ha
    rw [Finset.mem_erase] at hxa
    exact absurd hVx ((hprem a (hb a ha'.1) ha'.2).2.2.2 x hxa.2 hxa.1)
  · exact ⟨x, h, hVx⟩

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The r-Succ triggers of an ordinary context towards the ground context:
`B(x)` (central labels over root edges), `R(x, o)`, `R(o, x)`. -/
def TrigX : XA F Con Rol Ind → Prop
  | .l (.cx _) => True
  | .ro _ _ => True
  | .ri _ _ => True
  | _ => False

theorem trig_invX (o : Ind) (a : OA F Con Rol) (h : ¬ IsG (invX o a)) : TrigX (invX o a) := by
  rcases a with B | ⟨B, t⟩ | ⟨R, t⟩ | ⟨R, t⟩
  · exact absurd trivial h
  all_goals trivial

/-- **`RealOK.inv` from the separate rules.** -/
theorem inv_of_rules {O : List (OClause F Con Rol)}
    {lt ltr : XA F Con Rol Ind → XA F Con Rol Ind → Prop} (hirr : ∀ a, ¬ ltr a a)
    {eqA : XA F Con Rol Ind → Prop} {S Sr : Finset (PClause (XA F Con Rol Ind))}
    {V : XA F Con Rol Ind → Prop}
    (hrs : RSuccCl lt eqA TrigX S Sr)
    (hhy : ∀ oc ∈ O, ∀ o : Ind, HyperCl IsG ltr Sr (oc.body.map (invX o)).toFinset
      (oc.head.map (invX o)).toFinset)
    (hrp : RPredCl IsG lt eqA S Sr) (hg : GoodX lt S V) (hneq : ∀ b, eqA b → ¬ V b) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (invX o a)) → ∃ a ∈ oc.head, V (invX o a) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_supp IsG hg.1 hg.2 (fun prem hp =>
    invCl_of_rules IsG hirr (fun a ha hf => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
        exact trig_invX o b hf)
      hrs (hhy oc hoc o) hrp prem (fun a ha hf =>
        ⟨(hp a ha hf).1, (hp a ha hf).2.1,
          star_of_supp hg.1 hneq (hp a ha hf).2.2.1 (hp a ha hf).2.2.2⟩)) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

end ContextCalculus.CBAlg.GroundRules
