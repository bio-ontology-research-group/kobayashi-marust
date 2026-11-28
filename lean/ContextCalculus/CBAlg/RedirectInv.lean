import ContextCalculus.CBAlg.RedirectLoc

/-!
# The obligations `RealOK.inv` and the individual-neighbour part of `loc`
from closure of the extended clauses

A generic hyperresolution lemma over any atom type (`hyper_sat_gen`): if a
valuation satisfies a clause set, every true atom outside a set of *free*
atoms has a supporting clause, and the clause set subsumes the resolvent of
an instance `body → head` against supporting premises (free body atoms kept
in the body, as r-Pred copies ground body atoms verbatim), then the instance
holds in the valuation.

Applied to the extended clauses of a context:

* **`inv_of_closed`**: `RealOK.inv` from closure under the composed step
  r-Succ of `R(x, o)` / `R(o, x)`, Hyper in the ground context with the centre
  at `o` and the neighbour at the sender, and r-Pred back (`InvCl`), with the
  ground atoms of the instance free (true in the ground model, copied into
  the resolvent's body);
* **`locO_of_closed`**: the individual-neighbour part of `loc` (`hO` of
  `loc_of`) from closure under Hyper in the context with `z ↦ o` (`LocOCl`),
  ground atoms needing premises like any other (Join, r-Pred with `n = 0`).

What stays assumed is that the valuation is supported on the extended atoms
(each true atom has a clause in `SE` with it maximal, true body, other head
atoms false), which for ground atoms is ground agreement (plan step R2).
-/

namespace ContextCalculus.CBAlg.Redirect

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq

set_option linter.unusedSectionVars false

section Gen

variable {α : Type} [DecidableEq α]

/-- Maximal head atom (any atom type). -/
def MaxA (lt : α → α → Prop) (c : PClause α) (a : α) : Prop := a ∈ c.pos ∧ ∀ b ∈ c.pos, ¬ lt a b

/-- Support (any atom type). -/
def SuppA (lt : α → α → Prop) (S : Finset (PClause α)) (V : α → Prop) (a : α) : Prop :=
  ∃ c ∈ S, MaxA lt c a ∧ (∀ b ∈ c.neg, V b) ∧ ∀ b ∈ c.pos, b ≠ a → ¬ V b

/-- Subsumption (any atom type). -/
def SubX' (c : PClause α) (S : Finset (PClause α)) : Prop :=
  ∃ d ∈ S, d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos

/-- The hyperresolvent of `body → head` against premises, free body atoms
kept in the body. -/
def resA (free : α → Prop) [DecidablePred free] (body head : Finset α) (prem : α → PClause α) :
    PClause α :=
  ⟨body.filter free ∪ (body.filter (¬ free ·)).biUnion (fun a => (prem a).neg),
    (body.filter (¬ free ·)).biUnion (fun a => (prem a).pos.erase a) ∪ head⟩

/-- **Generic hyperresolution.** -/
theorem hyper_sat_gen {lt : α → α → Prop} {S : Finset (PClause α)} {V : α → Prop}
    (free : α → Prop) [DecidablePred free] (hsat : ∀ c ∈ S, c.sat V)
    (hsupp : ∀ a, V a → ¬ free a → SuppA lt S V a) {body head : Finset α}
    (hcl : ∀ prem : α → PClause α, (∀ a ∈ body, ¬ free a → prem a ∈ S ∧ MaxA lt (prem a) a) →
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
  obtain ⟨d, hd, hdn, hdp⟩ := hcl prem (fun a ha hf => ⟨(hprem a (hb a ha) hf).1,
    (hprem a (hb a ha) hf).2.1⟩)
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

/-- Ground concept atoms (free in the inverse step: r-Pred copies them). -/
def IsG : XA F Con Rol Ind → Prop
  | .g _ _ => True
  | _ => False

instance : DecidablePred (IsG : XA F Con Rol Ind → Prop) := fun a => by
  cases a <;> simp only [IsG] <;> infer_instance

/-- Closure of the extended clauses of a context under r-Succ / ground Hyper
with the centre at `o` / r-Pred, for the inverse instances of `O`. -/
def InvCl (O : List (OClause F Con Rol)) (lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop)
    (SE : Finset (PClause (XA F Con Rol Ind))) : Prop :=
  ∀ oc ∈ O, ∀ o : Ind, ∀ prem : XA F Con Rol Ind → PClause (XA F Con Rol Ind),
    (∀ a ∈ (oc.body.map (invX o)).toFinset, ¬ IsG a → prem a ∈ SE ∧ MaxA lt (prem a) a) →
    SubX' (resA IsG (oc.body.map (invX o)).toFinset (oc.head.map (invX o)).toFinset prem) SE

/-- **`RealOK.inv` from closure.** -/
theorem inv_of_closed {O : List (OClause F Con Rol)} {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop}
    {SE : Finset (PClause (XA F Con Rol Ind))} {V : XA F Con Rol Ind → Prop}
    (hcl : InvCl O lt SE) (hsat : ∀ c ∈ SE, c.sat V)
    (hsupp : ∀ a, V a → ¬ IsG a → SuppA lt SE V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (invX o a)) → ∃ a ∈ oc.head, V (invX o a) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen IsG hsat hsupp (hcl oc hoc o) (by
    intro a ha
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

/-- Closure of the extended clauses of a context under Hyper with the
neighbour at an individual (`z ↦ o`), for the clauses with a neighbour. -/
def LocOCl (O : List (OClause F Con Rol)) (lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop)
    (ρ : F → Option Ind) (SE : Finset (PClause (XA F Con Rol Ind))) : Prop :=
  ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
    ∀ prem : XA F Con Rol Ind → PClause (XA F Con Rol Ind),
    (∀ a ∈ (oc.body.map (instX ρ (fun _ => .o o))).toFinset, prem a ∈ SE ∧ MaxA lt (prem a) a) →
    SubX' (resA (fun _ => False) (oc.body.map (instX ρ (fun _ => .o o))).toFinset
      (oc.head.map (instX ρ (fun _ => .o o))).toFinset prem) SE

/-- **The individual-neighbour part of `loc` from closure.** -/
theorem locO_of_closed {O : List (OClause F Con Rol)} {lt : XA F Con Rol Ind → XA F Con Rol Ind → Prop}
    {ρ : F → Option Ind} {SE : Finset (PClause (XA F Con Rol Ind))} {V : XA F Con Rol Ind → Prop}
    (hcl : LocOCl O lt ρ SE) (hsat : ∀ c ∈ SE, c.sat V) (hsupp : ∀ a, V a → SuppA lt SE V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∃ g ∈ oc.body, g.guards 0) →
      (∀ a ∈ oc.body, V (instX ρ (fun _ => .o o) a)) →
        ∃ a ∈ oc.head, V (instX ρ (fun _ => .o o) a) := by
  intro oc hoc o hg hb
  obtain ⟨a, ha, hVa⟩ := hyper_sat_gen (fun _ => False) hsat (fun a h _ => hsupp a h)
    (fun prem hp => hcl oc hoc o hg prem (fun a ha => hp a ha id)) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

end ContextCalculus.CBAlg.Redirect
