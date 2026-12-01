import ContextCalculus.KoncludeHT.Model
import ContextCalculus.KoncludeHT.Termination

/-!
# The satisfiability decision of the Konclude-port calculus

`decide`: from every graph satisfying the invariant the exhaustive search
either closes or reaches a complete clash-free graph (by well-founded
induction on `next_wellFounded`).  Together with soundness of refutation
and model existence this gives the exact decision theorem
`closes_iff_unsat`: the search for a root label `S` closes exactly when `S`
is unsatisfiable with respect to the source TBox.  Every result is
independent of the rule-application strategy and of the order in which OR
alternatives are tried.
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bm : BlockMode} {bk : Blocking} {T : Terminology} {cl : List SC}

/-- No inverse role occurs in the closure or the role hierarchy. -/
def InverseFree (T : Terminology) (cl : List SC) : Prop :=
  (∀ s ∈ cl, ∀ r f, (s.exFiller = some (r, f) ∨ s.allFiller = some (r, f)) → r.inv = false) ∧
  (∀ a ∈ T.rias, a.sub.inv = false ∧ a.sup.inv = false)

/-- The blocking mode is admissible: equality blocking always, subset
blocking for inverse-free inputs. -/
def ModeOK (bm : BlockMode) (T : Terminology) (cl : List SC) : Prop :=
  bm = .equal ∨ InverseFree T cl

theorem SubRole.inv_eq {H : List RIA} (hH : ∀ a ∈ H, a.sub.inv = false ∧ a.sup.inv = false)
    {r s : Role} (h : SubRole H r s) : r.inv = s.inv := by
  induction h with
  | refl => rfl
  | step _ hm ih =>
      rename_i s t _
      rcases hm with hm | hm
      · have := hH _ hm; simp at this; rw [ih, this.1, this.2]
      · have := hH _ hm; simp [Role.inverse] at this; rw [ih]
        cases hs : s.inv <;> cases ht : t.inv <;> simp_all

theorem noBackProp_of_inverseFree {G : Graph} (hI : Inv cl G) (hf : InverseFree T cl) :
    NoBackProp T.rias G := by
  intro x hx s hs r f hsf z k hy r' hr' hsub
  have hrinv : r.inv = false := hf.1 s (hI.labels x hx s hs) r f (Or.inr hsf)
  have hr'inv : r'.inv = false := by
    rcases hI.gen z k hy with ⟨s', r'', f', hs', hf', _, he⟩
    rw [he, Finset.mem_singleton] at hr'
    subst hr'
    exact hf.1 s' (List.mem_of_getElem? hs') _ f' (Or.inl hf')
  have := SubRole.inv_eq hf.2 hsub
  simp [Role.inverse, hr'inv, hrinv] at this

theorem ModeOK.mode {G : Graph} (h : ModeOK bm T cl) (hI : Inv cl G) :
    bm = .equal ∨ NoBackProp T.rias G :=
  h.imp id (noBackProp_of_inverseFree hI)

/-- Graphs reachable by rule applications. -/
abbrev Reach (bk : Blocking) (T : Terminology) (cl : List SC) : Graph → Graph → Prop :=
  Relation.ReflTransGen (Next bk T cl)

theorem Reach.inv (hcl : ClosedCl T cl) {G G' : Graph} (h : Reach (.anc bm) T cl G G')
    (hI : Inv cl G) : Inv cl G' := by
  induction h with
  | refl => exact hI
  | tail _ hn ih => exact hn.inv hcl (Blocking.anc_atLeastEqual bm) ih

theorem Reach.tree {G G' : Graph} (h : Reach bk T cl G G') (hT : G.Tree) : G'.Tree := by
  induction h with
  | refl => exact hT
  | tail _ hn ih =>
      rcases hn with ⟨Gs, hs, hG'⟩
      exact hs.tree ih _ hG'

theorem Step.root_label {G : Graph} {Gs : List Graph} (h : Step bk T cl G Gs) :
    ∀ G' ∈ Gs, G.label [] ⊆ G'.label [] := by
  intro G' hG'
  cases h with
  | some =>
      simp only [List.mem_singleton] at hG'; subst hG'
      simp only [Graph.newChild]
      rw [Function.update_of_ne (by simp)]
  | or =>
      simp at hG'
      rcases hG' with rfl | rfl <;> exact label_subset_addLabel _ _ _ _
  | _ => simp only [List.mem_singleton] at hG'; subst hG'; exact label_subset_addLabel _ _ _ _

theorem Reach.root_label {G G' : Graph} (h : Reach bk T cl G G') : G.label [] ⊆ G'.label [] := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hn ih =>
      rcases hn with ⟨Gs, hs, hG'⟩
      exact ih.trans (hs.root_label _ hG')

/-- **Dichotomy.**  The exhaustive search from a graph satisfying the
invariant either closes or reaches a complete clash-free graph. -/
theorem decide (hcl : ClosedCl T cl) {G : Graph} (hI : Inv cl G) :
    Closes (.anc bm) T cl G ∨ Opens (.anc bm) T cl G := by
  induction G using (next_wellFounded (bk := .anc bm) hcl (Blocking.anc_atLeastEqual bm)).induction with
  | _ G ih =>
    by_cases hc : G.Clash
    · exact Or.inl (.clash hc)
    by_cases hcomp : Complete (.anc bm) T cl G
    · exact Or.inr ⟨G, .refl, hcomp, hc⟩
    simp only [Complete, not_not] at hcomp
    obtain ⟨Gs, hs⟩ := hcomp
    by_cases hall : ∀ G' ∈ Gs, Closes (.anc bm) T cl G'
    · exact Or.inl (.step hs hall)
    push Not at hall
    obtain ⟨G', hG', hnc⟩ := hall
    have hnext : Next (.anc bm) T cl G G' := ⟨Gs, hs, hG'⟩
    rcases ih G' ⟨hI, hnext⟩ (hnext.inv hcl (Blocking.anc_atLeastEqual bm) hI) with h | ⟨G'', hr, hcomp', hc'⟩
    · exact absurd h hnc
    · exact Or.inr ⟨G'', .head hnext hr, hcomp', hc'⟩

/-- A complete clash-free graph reached from the initial graph of `S` gives a
model of the source TBox whose root satisfies `S`; positive named classes
hold at the root exactly when they are in the final root label. -/
theorem model_of_opens {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) {G : Graph}
    (hr : Reach (.anc bm) T cl (Graph.init S) G) (hcomp : Complete (.anc bm) T cl G) (hc : ¬ G.Clash) :
    ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ S, I.satSC s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : SC) ∈ G.label []) := by
  have hI := hr.inv hcl (inv_init hS)
  obtain ⟨D, I, hO, x, hx, hatom⟩ := model_of_complete hF hI.toInvBase hcomp hc (hmode.mode hI)
  refine ⟨D, I, hO, x, fun s hs => hx s (hr.root_label ?_), hatom⟩
  simp [Graph.init, hs]

/-- **Exact satisfiability decision.**  The search for root label `S` closes
if and only if `S` is unsatisfiable with respect to the source TBox. -/
theorem closes_iff_unsat {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) :
    Closes (.anc bm) T cl (Graph.init S) ↔
      ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ S, I.satSC t x := by
  constructor
  · exact unsat_of_closes hF
  · intro hunsat
    rcases decide (bm := bm) hcl (inv_init hS) with h | ⟨G, hr, hcomp, hc⟩
    · exact h
    · obtain ⟨D, I, hO, x, hx, _⟩ := model_of_opens hF hcl hmode hS hr hcomp hc
      exact absurd ⟨D, I, hO, x, hx⟩ hunsat

/-- Closing and opening exclude each other. -/
theorem not_closes_and_opens {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) :
    ¬ (Closes (.anc bm) T cl (Graph.init S) ∧ Opens (.anc bm) T cl (Graph.init S)) := by
  rintro ⟨hcls, G, hr, hcomp, hc⟩
  obtain ⟨D, I, hO, x, hx, _⟩ := model_of_opens hF hcl hmode hS hr hcomp hc
  exact unsat_of_closes hF hcls ⟨D, I, hO, x, hx⟩

/-- **Strategy independence.**  When `S` is unsatisfiable, *no* run of the
algorithm ends in a complete clash-free graph; when it is satisfiable, *no*
search tree closes.  Hence any strategy that applies rules until a clash or
completion and backtracks over OR alternatives returns the right answer. -/
theorem opens_iff_sat {O : TBox} (hF : Faithful T O) (hcl : ClosedCl T cl)
    (hmode : ModeOK bm T cl) {S : Finset SC} (hS : ∀ s ∈ S, s ∈ cl) :
    Opens (.anc bm) T cl (Graph.init S) ↔
      ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ t ∈ S, I.satSC t x := by
  constructor
  · rintro ⟨G, hr, hcomp, hc⟩
    obtain ⟨D, I, hO, x, hx, _⟩ := model_of_opens hF hcl hmode hS hr hcomp hc
    exact ⟨D, I, hO, x, hx⟩
  · intro hsat
    rcases decide (bm := bm) hcl (inv_init hS) with h | h
    · exact absurd hsat ((closes_iff_unsat hF hcl hmode hS).1 h)
    · exact h

end ContextCalculus.KoncludeHT
