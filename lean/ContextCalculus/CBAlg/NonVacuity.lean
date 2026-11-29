import ContextCalculus.CBAlg.Deviations
import ContextCalculus.CBAlg.Equality
import ContextCalculus.CBAlg.Rename
import ContextCalculus.CBAlg.NoOffer
import ContextCalculus.CBAlg.EqLayer
import ContextCalculus.CBAlg.EqFlat
import ContextCalculus.CBAlg.EqPred
import ContextCalculus.CBAlg.EqGlobal
import ContextCalculus.CBAlg.EqProc
import ContextCalculus.CBAlg.FrontCard
import ContextCalculus.CBAlg.FrontTrans
import ContextCalculus.CBAlg.EqRust
import ContextCalculus.CBAlg.FrontRIA

/-!
# Non-vacuity of the conditional theorems

The main theorems of `CBAlg/` are conditional: a context structure that is
closed (`ClosedG`), has the right shape (`Shape`) and sound root clauses gives
exact readouts (`completeness`, `state_entails_iff`, …); the covering lemmas
assume clauses in the successor.  This file builds concrete structures that
meet every hypothesis, so none of these statements is vacuous.

The example: one role `r`, two concepts (`true` is `B`, `false` is `C`), one
Skolem function, the ontology `⊤ ⊑ ∃r.B` as the two clauses `→ r(x,f(x))`
and `→ B(f(x))`.  Context `false` is the query context of `B`, context `true`
its successor (and its own successor), with core `{B(x), r(y,x)}`.  The
structure is closed under every rule with the label offer, has the shape the
model construction needs, and its root clauses are sound, so
`state_entails_iff` reads off `B ⋢ C` (`nv_not_entails`); the real Succ, Pred
and offer conditions are exercised (an edge, a loop, a Pred-relevant
hypothesis `B(y) → B(y)`).
-/

namespace ContextCalculus.CBAlg.NonVacuity

open ContextCalculus.PropRes ContextCalculus.Exchange ContextCalculus.CBAlg

abbrev L := LA Unit Bool Unit

/-- `⊤ ⊑ ∃r.B`. -/
def O : List (OClause Unit Bool Unit) :=
  [⟨[], [.out () (.f ())]⟩, ⟨[], [.cn true (.f ())]⟩]

def Sq : Finset (PClause L) :=
  {unitC (.cx true), unitC (.out () (.f ())), unitC (.cn true (.f ()))}

def Sv : Finset (PClause L) :=
  {unitC (.cx true), unitC (.out () (.f ())), unitC (.cn true (.f ())),
    unitC (.inn () .y), hyp (.cn true .y)}

/-- Root `false`, successor `true` (a loop on itself). -/
def st : CState Unit Bool Unit Bool where
  S := fun v => if v then Sv else Sq
  succ := fun _ _ => some true
  core := fun v => if v then {.cx true, .inn () .y} else {.cx true}

def ord : Bool → L → L → Prop := fun _ _ _ => False

/-- A code for the ten atoms, `C(x)` first. -/
def code : L → ℕ
  | .cx false => 0
  | .cx true => 1
  | .cn false .y => 2
  | .cn true .y => 3
  | .cn false (.f _) => 4
  | .cn true (.f _) => 5
  | .out _ .y => 6
  | .out _ (.f _) => 7
  | .inn _ .y => 8
  | .inn _ (.f _) => 9

/-- Interface atoms first, `C(x)` least. -/
def rk : Bool → L → ℕ := fun _ a => code a + (if a.isV then 0 else 10)

theorem rk_inj (v : Bool) : Function.Injective (rk v) := by
  unfold rk; decide

theorem rk_lower (v : Bool) : Exchange.LowerSet (rk v) (fun a => a.isV = true) := by
  unfold Exchange.LowerSet rk; decide

theorem mem_S_pos {v : Bool} {c : PClause L} (hc : c ∈ st.S v) :
    c = unitC (.cx true) ∨ c = unitC (.out () (.f ())) ∨ c = unitC (.cn true (.f ())) ∨
      c = unitC (.inn () .y) ∨ c = hyp (.cn true .y) := by
  cases v <;> simp [st, Sq, Sv] at hc <;> tauto

theorem unit_mem_true {a : L}
    (ha : a = .cx true ∨ a = .out () (.f ()) ∨ a = .cn true (.f ()) ∨ a = .inn () .y) :
    unitC a ∈ st.S true := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp [st, Sv]

theorem unit_mem_any (v : Bool) {a : L}
    (ha : a = .cx true ∨ a = .out () (.f ()) ∨ a = .cn true (.f ())) :
    unitC a ∈ st.S v := by
  cases v <;> rcases ha with rfl | rfl | rfl <;> simp [st, Sv, Sq]

theorem subsumed_of_mem {c : PClause L} {S : Finset (PClause L)} (h : c ∈ S) : Subsumed c S :=
  ⟨c, h, subset_rfl, subset_rfl⟩

theorem pred_witness {u : Bool} {i : Unit} {c : PClause L} {K : Finset L}
    {prem : L → PClause L} {b : L} (hb : b ∈ c.pos) (hm : unitC (up i b) ∈ st.S u) :
    Subsumed (predRes i c K prem) (st.S u) :=
  ⟨unitC (up i b), hm, by simp [unitC], by
    intro x hx
    simp only [unitC, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)⟩

theorem nv_closed : ClosedG O st ord where
  core := by
    intro v a ha
    refine subsumed_of_mem ?_
    cases v
    · simp [st] at ha; subst ha; exact unit_mem_any false (Or.inl rfl)
    · simp [st] at ha
      rcases ha with rfl | rfl
      · exact unit_mem_true (Or.inl rfl)
      · exact unit_mem_true (Or.inr (Or.inr (Or.inr rfl)))
  hyper := by
    intro v oc hoc σ prem _ _
    simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl
    · refine ⟨unitC (.out () (.f ())), unit_mem_any v (Or.inr (Or.inl rfl)), by simp [unitC],
        by simp [unitC, hyperRes, instHead, inst, instT]⟩
    · refine ⟨unitC (.cn true (.f ())), unit_mem_any v (Or.inr (Or.inr rfl)), by simp [unitC],
        by simp [unitC, hyperRes, instHead, inst, instT]⟩
  succ := by
    intro u c hc i a ha hmax
    have hapos := hmax.1
    refine ⟨true, rfl, covers_unit (subsumed_of_mem (unit_mem_true ?_))⟩
    rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl <;>
      simp only [unitC, hyp, Finset.mem_singleton] at hapos <;> subst hapos <;>
      simp [LA.isF, down] at ha ⊢
  rsucc := by
    intro u c hc B hmax i v hs
    have hapos := hmax.1
    simp only [st, Option.some.injEq] at hs
    subst hs
    rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl <;>
      simp only [unitC, hyp, Finset.mem_singleton, LA.cx.injEq, reduceCtorEq] at hapos
    subst hapos
    exact subsumed_of_mem (by simp [st, Sv])
  pred := by
    intro u i v hs c hc _ hpos prem _ _
    simp only [st, Option.some.injEq] at hs
    subst hs
    rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl
    · exact pred_witness (b := .cx true) (by simp [unitC]) (unit_mem_any u (Or.inr (Or.inr rfl)))
    · exact absurd (hpos (.out () (.f ())) (by simp [unitC])) (by simp [LA.isV])
    · exact absurd (hpos (.cn true (.f ())) (by simp [unitC])) (by simp [LA.isV])
    · exact pred_witness (b := .inn () .y) (by simp [unitC]) (unit_mem_any u (Or.inr (Or.inl rfl)))
    · exact pred_witness (b := .cn true .y) (by simp [hyp]) (unit_mem_any u (Or.inl rfl))
  coreFact := by
    intro u i v hs a ha
    simp only [st, Option.some.injEq] at hs
    subst hs
    simp only [st, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact subsumed_of_mem (unit_mem_any u (Or.inr (Or.inr rfl)))
    · exact subsumed_of_mem (unit_mem_any u (Or.inr (Or.inl rfl)))

theorem nv_shape : Shape st ord rk false where
  notTarget := by intro u i; simp [st]
  rootBody := by
    intro c hc
    simp only [st, Sq, Bool.false_eq_true, if_false, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  noBot := by simp [st, Sq, unitC, PClause.bot]
  bodyV := by
    intro v hv c hc a ha
    cases v
    · exact absurd rfl hv
    · rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl <;>
        simp [unitC, hyp] at ha
      subst ha; rfl
  coreV := by
    intro v hv a ha
    cases v
    · exact absurd rfl hv
    · simp only [st, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl
  irrefl := fun _ _ h => h
  rkInj := rk_inj
  ordOK := fun _ _ _ _ _ _ _ h => h.elim
  lower := fun v _ => rk_lower v

theorem nv_guarded : ∀ oc ∈ O, oc.Guarded := by
  intro oc hoc
  simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl <;>
    refine ⟨fun a ha => by simp at ha, fun a ha j hj => ?_⟩ <;>
    simp at ha <;> subst ha <;> simp [OA.term?] at hj

theorem nv_sound : ∀ c ∈ st.S false, Valid O (st.core false) c := by
  intro c hc
  simp only [st, Sq, Bool.false_eq_true, if_false, Finset.mem_insert,
    Finset.mem_singleton] at hc
  intro D I hm p d hK _
  rcases hc with rfl | rfl | rfl
  · exact ⟨.cx true, by simp [unitC], hK _ (by simp [st])⟩
  · obtain ⟨a, ha, hat⟩ := hm ⟨[], [.out () (.f ())]⟩ (by simp [O]) d (fun _ => d) (by simp)
    simp only [List.mem_singleton] at ha; subst ha
    exact ⟨.out () (.f ()), by simp [unitC], hat⟩
  · obtain ⟨a, ha, hat⟩ := hm ⟨[], [.cn true (.f ())]⟩ (by simp [O]) d (fun _ => d) (by simp)
    simp only [List.mem_singleton] at ha; subst ha
    exact ⟨.cn true (.f ()), by simp [unitC], hat⟩

/-- The model construction runs on this structure. -/
theorem nv_completeness :
    ∃ (D : Type) (I : Interp Unit Bool Unit D) (d : D), Model I O ∧ I.conc true d ∧
      ¬ I.conc false d := by
  obtain ⟨D, I, d, hm, hc, hr⟩ := completeness nv_closed nv_shape nv_guarded
  refine ⟨D, I, d, hm, hc true (by simp [st]), hr false ?_ ?_⟩
  · intro c hc a ha hne
    simp only [st, Sq, Bool.false_eq_true, if_false, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [unitC] at ha <;> subst ha <;> decide
  · simp [st, Sq, unitC]

/-- **The exact readout applies**: `state_entails_iff` on this structure
reads off `B ⋢ C`. -/
theorem nv_not_entails : ¬ Entails O true false := by
  intro h
  have := (state_entails_iff (rk := rk) nv_closed (fun _ => nv_shape) nv_guarded nv_sound
    (A := true) (B := false) (by simp [st]) (by
      intro c hc a ha hne
      simp only [st, Sq, Bool.false_eq_true, if_false, Finset.mem_insert,
        Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> simp [unitC] at ha <;> subst ha <;> decide)).2 h
  simp [st, Sq, unitC, PClause.bot] at this

/-- `state_consistent_iff` and `state_unsat_iff` apply to the same kind of
structure (root with empty core, resp. core `{B(x)}`): here `B` is
satisfiable. -/
theorem nv_sat : ¬ Unsat O true := by
  intro h
  have := (state_unsat_iff (rk := rk) nv_closed (fun _ => nv_shape) nv_guarded nv_sound
    (A := true) (by simp [st])).2 h
  simp [st, Sq, unitC, PClause.bot] at this

/-- The structure also meets the hypotheses of `completeness0` (no offer). -/
theorem nv_completeness0 :
    ∃ (D : Type) (I : Interp Unit Bool Unit D) (d : D), Model I O ∧ I.conc true d :=
  have h := completeness0 (rk := rk) (q := false)
    ⟨nv_closed.core, nv_closed.hyper, nv_closed.succ, nv_closed.pred, nv_closed.coreFact⟩
    nv_shape
    ⟨fun v c hc a ha => by
        rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl <;>
          simp [unitC, hyp] at ha <;> subst ha <;> rfl,
      fun v c hc a ha => by
        rcases mem_S_pos hc with rfl | rfl | rfl | rfl | rfl <;>
          simp [unitC, hyp] at ha <;> subst ha <;> rfl⟩
    nv_guarded (by
      intro oc hoc a ha R t
      simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hoc
      rcases hoc with rfl | rfl <;> simp at ha <;> subst ha <;> simp)
  let ⟨D, I, d, hm, hc, _⟩ := h
  ⟨D, I, d, hm, hc true (by simp [st])⟩

/-! ## The covering lemmas -/

/-- Trigger skip: the unit `→ r(y,x)` in the successor covers `r(x,f(x))`. -/
example : ∃ d ∈ st.S true, SuccCovers ord st false () true (unitC (.out () (.f ())))
    (.out () (.f ())) d :=
  covers_unit (subsumed_of_mem (unit_mem_true (Or.inr (Or.inr (Or.inr rfl)))))

/-- A structure for the class-dropping lemmas: the successor holds
`B(x) → C(x)` and the predecessor `→ B(f(x))`. -/
def st2 : CState Unit Bool Unit Bool where
  S := fun v => if v then {⟨{.cx true}, {.cx false}⟩} else {unitC (.cn true (.f ()))}
  succ := fun _ _ => some true
  core := fun _ => ∅

example : ∃ d ∈ st2.S true, SuccCovers ord st2 false () true (unitC (.cn false (.f ())))
    (.cn false (.f ())) d :=
  covers_partner (p := .cn true (.f ())) (e := unitC (.cn true (.f ()))) rfl
    (subsumed_of_mem (by simp [st2, down]))
    (by simp [st2]) ⟨by simp [unitC], fun _ _ h => h⟩ (by simp [unitC]) (by simp [unitC])

example : ∃ d ∈ st2.S true, SuccCovers ord st2 false () true (unitC (.cn false (.f ())))
    (.cn false (.f ())) d :=
  covers_class_drop (q := .cn true (.f ())) (e := unitC (.cn true (.f ()))) (Γ := ∅) (Δ := ∅)
    rfl (subsumed_of_mem (by simp [st2, down])) (by simp [st2]) ⟨by simp [unitC], fun _ _ h => h⟩
    (by simp [unitC]) (by simp [unitC]) _ (by simp [unitC]) (by simp [unitC])

/-- Unpushed successor atoms: the successor's unit `→ B(x)` comes back by
Pred as `→ B(f(x))` and covers it. -/
example : ∃ d ∈ st.S true, SuccCovers ord st false () true (unitC (.cn true (.f ())))
    (.cn true (.f ())) d := by
  refine covers_pred (fun _ => PClause.bot) (d := unitC (.cx true))
    (unit_mem_true (Or.inl rfl)) (by simp [unitC]) (by simp [unitC, LA.isV]) (by simp [unitC])
    ?_ ?_ (by simp [unitC]) (by simp [unitC, down]) (by simp [unitC, down])
  · intro x hx
    simp [predRes, unitC, st, PClause.bot] at hx
  · intro x hx
    simp [predRes, unitC, st, PClause.bot, up] at hx ⊢
    exact hx

/-! ## Equality rules -/

/-- The premises of the equality rules can be valid: `→ y ≈ y`. -/
example : ValidE ([] : List (OClauseE Unit Bool Unit)) ∅
    (supPos .y .y ⟨∅, {.e .y .y}⟩ ⟨∅, {.e .y .y}⟩ (.e .y .y)) :=
  supPos_valid (by simp) (fun _ _ _ _ _ _ _ => ⟨.e .y .y, by simp, rfl⟩)
    (fun _ _ _ _ _ _ _ => ⟨.e .y .y, by simp, rfl⟩)

/-! ## The equational layer -/

/-- A closed layer: `{s ≈ t₀}` and `{s ≉ t₁, s ≈ t₀}` over two terms with
different values, ranked with equations below inequations. -/
def lork : EqLayer.Occ (Fin 2) → ℕ := fun o => (if o.1 then 0 else 2) + o.2

def lR : Finset (Finset (EqLayer.Occ (Fin 2))) := {{(true, 0)}, {(false, 1), (true, 0)}}

theorem lR_closed : EqLayer.Closed (fun t : Fin 2 => t) lork lR where
  ne := by intro C hC; simp [lR] at hC; rcases hC with rfl | rfl <;> simp
  sup := by
    intro C₀ hC₀ C hC m₀ hm₀ m hm hpos hmax₀ hmax hcase
    exfalso
    simp only [lR, Finset.mem_insert, Finset.mem_singleton] at hC₀ hC
    rcases hC₀ with rfl | rfl <;> rcases hC with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₀ hm <;>
      rcases hm₀ with rfl | rfl <;> (try rcases hm with rfl | rfl) <;>
      simp [lork] at hpos hcase hmax hmax₀
  factor := by
    intro C hC m hm o ho hmp hop hne hv _
    simp only [lR, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm ho <;>
      rcases hm with rfl | rfl <;> (try rcases ho with rfl | rfl) <;> simp_all

theorem lR_ord : EqLayer.OrdOK lork :=
  ⟨by unfold lork; decide, by intro t u; unfold lork; simp; omega⟩

example : ∃ τ : Option (Fin 2), ∀ C ∈ lR, ∃ o ∈ C, EqLayer.OTrue (fun t => t) τ o :=
  let ⟨τ, _, h⟩ := EqLayer.layer_choice _ lork lR lR_ord lR_closed
  ⟨τ, h⟩

/-! ## Flat equational clauses -/

/-- `→ f₂ ≈ f₁`, `f₂ ≉ f₀ →` (head inequation), `f₁ ≉ f₀ →`, over three
terms ranked `0 < 1 < 2`; closed under Eq and Factor. -/
def fS : Finset (EqFlat.Cl (Fin 3)) := {⟨∅, {(2, 1)}⟩, ⟨{(2, 0)}, ∅⟩, ⟨{(1, 0)}, ∅⟩}

def flr : EqFlat.Lit (Fin 3) → ℕ := fun l => 10 * l.2.1 + (if l.1 then 0 else 5) + l.2.2

theorem fS_ord : EqFlat.OrdOK (fun t : Fin 3 => (t : ℕ)) flr := by
  refine ⟨Fin.val_injective, by unfold flr; decide, fun σ τ a b h => ?_, fun s t u => ?_⟩
  · unfold flr; dsimp only; have := a.2.isLt; have := b.2.isLt; split_ifs <;> omega
  · unfold flr; simp; have := t.isLt; omega

theorem fS_pos {c : EqFlat.Cl (Fin 3)} (hc : c ∈ fS) {a : EqFlat.At (Fin 3)} (ha : a ∈ c.pos) :
    a = (2, 1) ∧ c = ⟨∅, {(2, 1)}⟩ := by
  simp only [fS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp at ha
  exact ⟨ha, rfl⟩

theorem fS_closed : EqFlat.Closed (fun t : Fin 3 => (t : ℕ)) flr fS := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    have e₀ := fS_pos h₀ (by simpa [EqFlat.mem_lits] using hM₀.1)
    have e := fS_pos h (by simpa [EqFlat.mem_lits] using hM.1)
    simp only [Prod.mk.injEq] at e₀ e
    exact absurd (e.1.2.trans e₀.1.2.symm) hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨e₀, rfl⟩ := fS_pos h₀ (by simpa [EqFlat.mem_lits] using hM₀.1)
    simp only [Prod.mk.injEq] at e₀
    obtain ⟨rfl, rfl⟩ := e₀
    have hn : (2, u) ∈ c.neg := by simpa [EqFlat.mem_lits] using hM.1
    simp only [fS, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp at hn
    subst hn
    exact ⟨⟨{(1, 0)}, ∅⟩, by simp [fS], by decide, by simp⟩
  · intro c h s t t' hM ht' hne
    have e := fS_pos h (by simpa [EqFlat.mem_lits] using hM.1)
    have e' := fS_pos h ht'
    simp only [Prod.mk.injEq] at e e'
    exact absurd (e'.1.2.trans e.1.2.symm) hne

example : ∃ nf : Fin 3 → Fin 3, ∀ c ∈ fS, c.sat (EqFlat.tv nf) :=
  let ⟨nf, _, _, h⟩ := EqFlat.flat_model fS_ord (by
    intro c hc a ha
    simp only [fS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp at ha <;> subst ha <;> decide) fS_closed
  ⟨nf, h⟩

/-! ## The end-to-end ALCHI theorems -/

/-- `A ⊑ ∃r⁻.(B ⊓ ∀r.A)`, with a bridge for `r` and the `∀` introduction
everywhere: the side conditions of `km_alchi_entails_iff` hold. -/
def OF : List (Front.Axiom (Fin 2) (Fin 1)) :=
  [.sub (.atom 0) (.ex (.inv 0) (.and (.atom 1) (.all (.name 0) (.atom 0))))]

theorem OF_covers : Front.Covers OF [0] := by
  intro ax hax
  simp only [OF, List.mem_singleton] at hax
  subst hax
  simp [Front.nnf, Front.ConOK, Front.RoleOK]

theorem OF_negCover : Front.NegCover (fun _ => true) OF := by
  intro ax hax
  simp only [OF, List.mem_singleton] at hax
  subst hax
  simp [Front.nnf, Front.NegOK]

/-- The end-to-end readout theorem applies to this ontology. -/
example (fr rr bwd fwd) (A B : Fin 2) := km_alchi_entails_iff (intro := fun _ => true) (O := OF)
  (rs := [0]) fr rr bwd fwd OF_covers OF_negCover A B

/-! ## The per-context model with equality and predicate atoms -/

/-- Terms `y = 0 < x = 1 < f = 2`, one concept `B`; the clauses `→ f ≈ y`,
`→ B(f)` and `→ B(y)` (the last over the interface), closed under Eq into
predicate atoms. -/
def pS : Finset (EqPred.MC (Fin 3) (Fin 1)) :=
  {⟨∅, {.e 2 0}⟩, ⟨∅, {.p 0 2}⟩, ⟨∅, {.p 0 0}⟩}

def plr : Bool × EqPred.MA (Fin 3) (Fin 1) → ℕ
  | (b, .e a c) => 10 * a + (if b then 0 else 3) + c
  | (_, .p _ u) => 10 * u + 7

theorem pS_ord : EqPred.OrdOK (fun t : Fin 3 => (t : ℕ)) plr := by
  refine ⟨⟨Fin.val_injective, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold EqPred.flr) <;> unfold plr <;> decide

theorem pS_neg {c : EqPred.MC (Fin 3) (Fin 1)} (hc : c ∈ pS) : c.neg = ∅ := by
  simp only [pS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

theorem pS_e {c : EqPred.MC (Fin 3) (Fin 1)} (hc : c ∈ pS) {a b : Fin 3}
    (h : EqPred.MA.e a b ∈ c.pos) : a = 2 ∧ b = 0 ∧ c = ⟨∅, {.e 2 0}⟩ := by
  simp only [pS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp at h
  exact ⟨h.1, h.2, rfl⟩

theorem pS_p {c : EqPred.MC (Fin 3) (Fin 1)} (hc : c ∈ pS) {q : Fin 1}
    (h : EqPred.MA.p q 2 ∈ c.pos) : c = ⟨∅, {.p 0 2}⟩ := by
  simp only [pS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> simp at h
  rfl

theorem pS_closed : EqPred.Closed (fun t : Fin 3 => (t : ℕ)) plr pS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    have e₀ := pS_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have e := pS_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    exact absurd (e.2.1.trans e₀.2.1.symm) hne
  · intro c₀ h₀ c h s t u hM₀ hM
    have hn := ((EqPred.mem_mlits.1 hM.1).resolve_left (by simp)).2
    rw [pS_neg h] at hn; simp at hn
  · intro c h s t t' hM ht' hne
    have e := pS_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    have e' := pS_e h ht'
    exact absurd (e'.2.1.trans e.2.1.symm) hne
  · intro c₀ h₀ c h s t q hM₀ hM
    obtain ⟨rfl, rfl, rfl⟩ := pS_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    obtain rfl := pS_p h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    obtain rfl : q = 0 := Subsingleton.elim _ _
    exact Or.inl ⟨⟨∅, {.p 0 0}⟩, by simp [pS], by simp, by decide⟩

/-- `pred_model` applies: the model sends `f` to `y` and makes `B(y)` true. -/
theorem nv_pred_model : ∃ (nf : Fin 3 → Fin 3) (J : Fin 1 → Fin 3 → Prop), nf 2 = 0 ∧ J 0 0 := by
  obtain ⟨nf, J, -, -, hlow, hj, hsat, -, -⟩ := EqPred.pred_model (k₀ := 2) (J₀ := fun _ _ => True)
    pS_ord
    (fun c hc a b hab => by
      rw [pS_neg hc, Finset.empty_union] at hab
      obtain ⟨rfl, rfl, -⟩ := pS_e hc hab; decide)
    (fun c hc q u h => by rw [pS_neg hc] at h; simp at h)
    pS_closed
    (fun c hc hlev => by
      simp only [pS, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact absurd (hlev (.e 2 0) (by simp)) (by decide)
      · exact absurd (hlev (.p 0 2) (by simp)) (by decide)
      · intro _; exact ⟨.p 0 0, by simp, trivial⟩)
  obtain ⟨a, ha, hat⟩ := hsat ⟨∅, {.e 2 0}⟩ (by simp [pS]) (by simp)
  simp only [Finset.mem_singleton] at ha
  subst ha
  refine ⟨nf, J, ?_, (hj 0 0 (by decide)).2 trivial⟩
  have h0 : nf 0 = 0 := hlow 0 (by decide)
  have : nf 2 = nf 0 := hat
  rw [this, h0]

/-! ## Completeness with equality: merged successors -/

section EqGlobalNV

open EqGlobal

/-- Two Skolem functions, one concept, one role. -/
abbrev EF := Fin 2

def efr : EF → ℕ := fun i => i

def pcode : PS (Fin 1) (Fin 1) → ℕ
  | .c _ => 0
  | .o _ => 1
  | .i _ => 2

def elr : Bool × GA EF (Fin 1) (Fin 1) → ℕ
  | (b, .e s t) => 20 * trk efr s + (if b then 0 else 5) + trk efr t
  | (_, .p q t) => 20 * trk efr t + 10 + pcode q

theorem elr_ord : EqPred.OrdOK (trk efr) elr := by
  refine ⟨⟨trk_inj Fin.val_injective, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold EqPred.flr) <;>
    unfold elr <;> decide

/-- `→ r(x,f_i(x))`, `→ f_1(x) ≈ f_0(x)`, and the successor's hypothesis
`r(y,x) → r(y,x)`. -/
def eU (i : EF) : GC EF (Fin 1) (Fin 1) := ⟨∅, {.p (.o 0) (some (.f i))}⟩
def eE : GC EF (Fin 1) (Fin 1) := ⟨∅, {.e (some (.f 1)) (some (.f 0))}⟩
def eH : GC EF (Fin 1) (Fin 1) := ⟨{.p (.i 0) (some .y)}, {.p (.i 0) (some .y)}⟩
/-- The query concept `A(x)` of the root and its offer `A(y) → A(y)`. -/
def eA : GC EF (Fin 1) (Fin 1) := ⟨∅, {.p (.c 0) none}⟩
def eHy : GC EF (Fin 1) (Fin 1) := ⟨{.p (.c 0) (some .y)}, {.p (.c 0) (some .y)}⟩

def eS : Bool → Finset (GC EF (Fin 1) (Fin 1))
  | false => {eU 0, eU 1, eE, eA}
  | true => {eU 0, eU 1, eE, eH, eHy}

def ecore : Bool → Finset (GA EF (Fin 1) (Fin 1))
  | false => {.p (.c 0) none}
  | true => ∅

/-- The root `false` (query context of `A`) and one successor `true`, the
successor of both contexts along both functions. -/
def est : CS EF (Fin 1) (Fin 1) Bool := ⟨eS, fun _ _ => some true, ecore⟩

/-- `⊤ ⊑ ∃r`, twice, with the two successors equal: `→ r(x,f_0)`,
`→ r(x,f_1)`, `→ f_1 ≈ f_0`. -/
def eO : List (OClauseE EF (Fin 1) (Fin 1)) :=
  [⟨[], [.out 0 (.f 0)], [], []⟩, ⟨[], [.out 0 (.f 1)], [], []⟩, ⟨[], [], [(.f 1, .f 0)], []⟩]

theorem eS_cases {v : Bool} {c : GC EF (Fin 1) (Fin 1)} (hc : c ∈ eS v) :
    c = eU 0 ∨ c = eU 1 ∨ c = eE ∨ c = eH ∨ c = eA ∨ c = eHy := by
  cases v <;> simp only [eS, Finset.mem_insert, Finset.mem_singleton] at hc <;> tauto

theorem eS_pos_e {v : Bool} {c : GC EF (Fin 1) (Fin 1)} (hc : c ∈ eS v) {s t : EqGlobal.LT EF}
    (h : EqPred.MA.e s t ∈ c.pos) : c = eE ∧ s = some (.f 1) ∧ t = some (.f 0) := by
  rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eU, eE, eH, eA, eHy] at h
  exact ⟨rfl, h⟩

theorem eS_pos_f {v : Bool} {c : GC EF (Fin 1) (Fin 1)} (hc : c ∈ eS v) {q' : PS (Fin 1) (Fin 1)}
    {i : EF} (h : EqPred.MA.p q' (some (NT.f i)) ∈ c.pos) : c = eU i ∧ q' = .o 0 := by
  rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eU, eE, eH, eA, eHy] at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem eS_pos_x {v : Bool} {c : GC EF (Fin 1) (Fin 1)} (hc : c ∈ eS v) {q' : PS (Fin 1) (Fin 1)}
    (h : EqPred.MA.p q' none ∈ c.pos) : c = eA ∧ v = false ∧ q' = .c 0 := by
  rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eU, eE, eH, eA, eHy] at h
  subst h
  cases v
  · exact ⟨rfl, rfl, rfl⟩
  · simp [eS, eU, eE, eH, eA, eHy] at hc

theorem eS_neg {v : Bool} {c : GC EF (Fin 1) (Fin 1)} (hc : c ∈ eS v) {a : GA EF (Fin 1) (Fin 1)}
    (h : a ∈ c.neg) : (c = eH ∧ a = .p (.i 0) (some .y)) ∨ (c = eHy ∧ a = .p (.c 0) (some .y)) := by
  rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eU, eE, eH, eA, eHy] at h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

theorem est_closed : ClosedE eO est efr (fun _ => elr) := by
  refine ⟨fun v a ha => ?_, ?_, fun v => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    fun u i v hs a ha => ?_⟩
  · cases v
    · simp only [est, ecore, Finset.mem_singleton] at ha
      subst ha
      exact ⟨eA, by simp [est, eS], by simp [eA, unitG], by simp [eA, unitG]⟩
    · simp [est, ecore] at ha
  · intro v oc hoc σ prem _ _ _
    simp only [eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl
    · refine ⟨eU 0, by cases v <;> simp [est, eS], ?_, ?_⟩ <;>
        simp [hyperG, bodyA, instA, instQ, instT, EqFlat.ori, trk, efr, eU]
    · refine ⟨eU 1, by cases v <;> simp [est, eS], ?_, ?_⟩ <;>
        simp [hyperG, bodyA, instA, instQ, instT, EqFlat.ori, trk, efr, eU]
    · refine ⟨eE, by cases v <;> simp [est, eS], ?_, ?_⟩ <;>
        simp [hyperG, bodyA, instA, instQ, instT, EqFlat.ori, trk, efr, eE]
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨-, rfl, rfl⟩ := eS_pos_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    obtain ⟨-, -, rfl⟩ := eS_pos_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    rcases eS_neg h ((EqPred.mem_mlits.1 hM.1).resolve_left (by simp)).2 with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
      cases h'
  · intro c h s t t' hM ht' hne
    obtain ⟨-, -, rfl⟩ := eS_pos_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    obtain ⟨-, -, rfl⟩ := eS_pos_e h ht'
    exact absurd rfl hne
  · intro c₀ h₀ c h s t q' hM₀ hM
    obtain ⟨rfl, rfl, rfl⟩ := eS_pos_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    obtain ⟨rfl, rfl⟩ := eS_pos_f h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    refine Or.inl ⟨eU 0, by cases v <;> simp [est, eS], by simp [eU], ?_⟩
    simp [EqPred.supR, eU, eE]
  · intro u c hc i q' hpm
    obtain ⟨rfl, rfl⟩ := eS_pos_f hc hpm.1
    exact ⟨true, rfl, Or.inl ⟨eH, by simp [est, eS], by simp [hypC, downA, eH], by simp [hypC, downA, eH]⟩⟩
  · intro u c hc B hpm i v hs
    obtain ⟨rfl, -, h'⟩ := eS_pos_x hc hpm.1
    simp only [PS.c.injEq] at h'
    subst h'
    obtain rfl : v = true := by simpa [est] using hs.symm
    exact ⟨eHy, by simp [est, eS], by simp [hypC, eHy], by simp [hypC, eHy]⟩
  · intro u i v hs c hc hI prem hprem _
    obtain rfl : v = true := by simpa [est] using hs.symm
    have hcH : c = eH ∨ c = eHy := by
      rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (hI (.p (.o 0) (some (.f 0))) (by simp [eU])) (by simp [IsI])
      · exact absurd (hI (.p (.o 0) (some (.f 1))) (by simp [eU])) (by simp [IsI])
      · exact absurd (hI (.e (some (.f 1)) (some (.f 0))) (by simp [eE])) (by simp [IsI])
      · exact Or.inl rfl
      · simp [est, eS, eU, eE, eH, eA, eHy] at hc
      · exact Or.inr rfl
    rcases hcH with rfl | rfl
    swap
    · have h1 := hprem (.p (.c 0) (some .y)) (by simp [eHy])
      obtain ⟨hpa, rfl, -⟩ := eS_pos_x h1.1 h1.2.1
      refine ⟨eA, by simp [est, eS], by simp [eA], ?_⟩
      simp [predG, eHy, eA, upA, est, ecore, hpa]
    have h1 := hprem (.p (.i 0) (some .y)) (by simp [eH])
    obtain ⟨hpa, -⟩ := eS_pos_f h1.1 h1.2.1
    refine ⟨eU i, by fin_cases i <;> cases u <;> simp [est, eS], by simp [eU], ?_⟩
    simp [predG, eH, eU, upA, est]
  · obtain rfl : v = true := by simpa [est] using hs.symm
    simp [est, ecore] at ha

theorem est_shape : ShapeE est efr (fun _ => elr) false := by
  refine ⟨Fin.val_injective, fun _ => elr_ord, fun u i => by simp [est], by decide, ?_, ?_, ?_,
    fun v hv a ha => ?_, ?_, ?_⟩
  · intro c hc q' t h
    rcases eS_neg hc h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [est, eS, eH, eU, eE, eA, eHy] at hc
  · intro c hc a ha
    simp only [est, eS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [eU, eE, eA] at ha <;> subst ha <;> simp [MentionsY]
  · intro v _ c hc q' t h
    rcases eS_neg hc h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> simp only [EqPred.MA.p.injEq] at h' <;>
      obtain ⟨rfl, rfl⟩ := h' <;> trivial
  · cases v
    · exact absurd rfl hv
    · simp [est, ecore] at ha
  · intro v c hc s t h
    rw [Finset.mem_union] at h
    rcases h with h | h
    · rcases eS_neg hc h with ⟨-, h'⟩ | ⟨-, h'⟩ <;> cases h'
    · obtain ⟨-, rfl, rfl⟩ := eS_pos_e hc h
      exact ⟨by simp, by simp, by simp [trk, efr]⟩
  · intro v c hc q' t h
    rcases eS_cases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eU, eE, eH, eA, eHy] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [SelfP]

/-- `completenessE` applies: the ontology with two merged successors has a
model, read off the context structure. -/

theorem eO_guarded : ∀ oc ∈ eO, GuardedE oc := by
  intro oc hoc
  simp only [eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [OA.term?]

theorem eO_ineq : IneqOK eO := by
  intro oc hoc p hp
  simp only [eO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl <;> simp at hp

/-- The root clauses are sound for the core `A(x)`. -/
theorem est_sound : ∀ c ∈ est.S false, ValidG eO (est.core false) c := by
  intro c hc D I hm p d hK
  simp only [est, eS, Finset.mem_insert, Finset.mem_singleton] at hc
  have h1 := hm _ (List.mem_cons_self ..) d (fun _ => d) (by simp)
  have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) d (fun _ => d) (by simp)
  have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) d
    (fun _ => d) (by simp)
  rcases hc with rfl | rfl | rfl | rfl <;> intro _
  · simp at h1
    exact ⟨_, Finset.mem_singleton_self _, h1⟩
  · simp at h2
    exact ⟨_, Finset.mem_singleton_self _, h2⟩
  · simp at h3
    exact ⟨_, Finset.mem_singleton_self _, h3⟩
  · exact ⟨_, Finset.mem_singleton_self _, hK _ (by simp [est, ecore])⟩

theorem nv_completenessE : ∃ (D : Type) (I : Interp EF (Fin 1) (Fin 1) D) (_ : D), ModelE I eO := by
  obtain ⟨D, I, d, h, -, -⟩ := completenessE est_closed est_shape eO_guarded eO_ineq
  exact ⟨D, I, d, h⟩

/-- `entailsE_iff` applies: `A ⊑ A` is read off the root of this structure. -/
theorem nv_entailsE : EntailsE eO 0 0 ↔ unitG (.p (.c 0) none) ∈ est.S false :=
  entailsE_iff est_closed est_shape eO_guarded eO_ineq rfl est_sound (by
    intro c hc a ha hne
    simp only [est, eS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [eU, eE, eA] at ha <;> subst ha <;>
      first | exact absurd rfl hne | decide)

/-- `unsatE_iff` applies: `A` is satisfiable, read off the root. -/
theorem nv_unsatE : UnsatE eO 0 ↔ PClause.bot ∈ est.S false :=
  unsatE_iff est_closed (fun _ => est_shape) eO_guarded eO_ineq rfl est_sound

end EqGlobalNV

/-! ## KM's cardinality clauses -/

section CardNV

open FrontCard

/-- Two elements, everything is `q`, `C` and `R`-related: `q ⊑ ≥ 2 R.C`
holds, so the Skolemised clauses have a model (`atLeast_skolem`), which
gives back two distinct successors (`atLeast_sound`); the clauses meet
`IneqOK` (`atLeastCl_ineq`). -/
def cI : Interp (Fin 2) (Fin 2) (Fin 1) (Fin 2) := ⟨fun _ _ => True, fun _ _ _ => True, fun _ d => d⟩

theorem nv_atLeast : ∃ I' : Interp (Fin 2) (Fin 2) (Fin 1) (Fin 2),
    ModelE I' (atLeastCl 0 1 0 2 id) ∧ ∀ d, AtLeastS I' 2 0 1 d := by
  obtain ⟨I', hc, hr, -, hm⟩ := atLeast_skolem cI (q := 0) (C := 1) (R := 0) (n := 2) (sk := id)
    Function.injective_id (fun d _ => ⟨id, Function.injective_id, fun _ => ⟨trivial, trivial⟩⟩)
  refine ⟨I', hm, fun d => atLeast_sound I' hm d ?_⟩
  rw [hc]; trivial

theorem nv_atLeast_ineq : ∀ oc ∈ atLeastCl (F := Fin 2) (0 : Fin 2) 1 (0 : Fin 1) 2 id,
    ∀ p ∈ oc.hne, EqGlobal.Creates (atLeastCl 0 1 0 2 id) oc p.1 ∧
      EqGlobal.Creates (atLeastCl 0 1 0 2 id) oc p.2 :=
  atLeastCl_ineq (fun _ h => h)

end CardNV

/-! ## Transitivity markers -/

section TransNV

open FrontTrans

/-- Two elements, the full relation for every role, concept `1` everywhere:
the consumer `T(x,y) ∧ C₀(y) → C₁(x)` and the universal
`R(x,y) → C₁(y)` hold with `T` transitive, so both markers (concept `2`)
are definable. -/
def tI : Interp (Fin 1) (Fin 3) (Fin 1) (Fin 2) :=
  ⟨fun B _ => B = 1, fun _ _ _ => True, fun _ d => d⟩

theorem nv_trans_marker : Model (FrontTrans.upd tI 2 (fun x => ∃ y, tI.role 0 x y ∧ ∀ C ∈ [0], tI.conc C y))
    (transMarker [] [0] [1] 0 2) :=
  (trans_marker_sound tI (Gs := []) (Cs := [0]) (Ds := [1]) (T := 0) (P := 2) (by decide)
    (fun _ _ _ _ _ => trivial) (by
      intro oc hoc d e _
      simp only [List.mem_singleton] at hoc; subst hoc
      exact ⟨.cx 1, by simp [consumer, onX], rfl⟩)).1

theorem nv_forall_marker : Model (FrontTrans.upd tI 2 (fun x => ∀ y, tI.role 0 x y →
    (∀ C ∈ ([] : List (Fin 3)), tI.conc C y) → ∃ C ∈ [1], tI.conc C y))
    (forallMarker [] [] [1] [0] 2) :=
  (forall_marker_sound tI (Gs := []) (Ds := []) (Cs := [1]) (R := 0) (T := 0) (Ls := [0]) (M := 2)
    (by decide) (fun _ _ _ _ _ => trivial) (fun _ _ h => h) (fun _ _ _ _ h => h) (by
      intro oc hoc d e _
      simp only [List.mem_singleton] at hoc; subst hoc
      exact ⟨.cn 1 (.z 0), by simp [universal, onZ], rfl⟩)).1

/-- An encoded existential consumer `A ⊓ ∃T.C ⊑ B` with its `__trans__`
marker `P` (concepts `A = 0`, `C = 1`, `B = 2`, `P = 3`). -/
def tO : List (OClause (Fin 1) (Fin 4) (Fin 1)) :=
  [consumer [0] [1] [2] 0, ⟨[.out 0 (.z 0), .cn 1 (.z 0)], [.cx 3]⟩,
    ⟨[.out 0 (.z 0), .cn 3 (.z 0)], [.cx 3]⟩, ⟨[.cx 0, .cx 3], [.cx 2]⟩]

/-- Every clause of `tO` has an admissible shape, so `entails_trans_iff`
applies: `tO` has the same name consequences with `T` transitive. -/
theorem tO_adm : ∀ oc ∈ tO, AdmC (fun _ => True) tO oc := by
  intro oc hoc
  simp only [tO, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨[0], [1], [2], 0, 3, trivial, rfl, by simp [tO, onZ], by simp [tO, onZ],
      Or.inr (by simp [tO, onX])⟩)
  · exact Or.inr (Or.inl ⟨[], [1], [3], 0, 3, trivial, rfl, by simp [tO, onZ], by simp [tO, onZ],
      Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨[], [3], [3], 0, 3, trivial, rfl, by simp [tO, onZ], by simp [tO, onZ],
      Or.inl rfl⟩)
  · exact Or.inl (fun a ha R hR => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> cases hR)

theorem nv_entails_trans : Entails tO 0 2 ↔ ∀ (D : Type) (I : Interp (Fin 1) (Fin 4) (Fin 1) D),
    Model I tO → (∀ T, (fun _ => True) T → Transitive I T) → ∀ d, I.conc 0 d → I.conc 2 d :=
  entails_trans_iff tO_adm 0 2

end TransNV

/-! ## The procedure with equality -/

section EqProcNV

open EqGlobal EqProc

/-- A run on the ontology `eO` (`⊤ ⊑ ∃r`, twice, the two successors equal):
the root `false` is the query context of `A`; the pay-as-you-go strategy
sends every trigger to the context `true` with empty core. -/
def eP : SetupE EF (Fin 1) (Fin 1) Bool :=
  ⟨eO, efr, fun _ c a => PMax elr c a, fun _ c l => EqPred.IsMax elr c l, ecore, fun v => v = false,
    fun _ _ _ _ => true⟩

/-- The rank `elr` is compatible with the run's maximality (here the rank
itself). -/
theorem eP_compat : Compat eP (fun _ => elr) := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem eP_wf : eP.WF := by
  refine ⟨eO_guarded, Fin.val_injective, fun _ _ _ h => h.1, fun _ _ _ h => h.1, fun v a ha => ?_,
    fun v hv a ha => ?_, fun _ _ _ _ => by simp [eP, ecore], fun _ _ _ _ => by simp [eP]⟩
  · cases v <;> simp [eP, ecore] at ha
    subst ha
    exact ⟨trivial, fun q' t h => by simp only [EqPred.MA.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [SelfP]⟩
  · simp only [eP] at hv; subst hv
    simp [eP, ecore] at ha; subst ha; simp [MentionsY]

/-- `kmE_unsat_iff` applies to the run, and with `nv_unsatE` it shows that
the saturated query context of `A` does not hold the empty clause. -/
theorem eP_root : eP.isRoot false := by simp [eP]

theorem eP_core : eP.core false = {.p (.c 0) none} := by simp [eP, ecore]

attribute [local irreducible] saturateE runE

theorem nv_kmE_unsat : PClause.bot ∉ saturateE eP false := by
  intro hb
  have hun : UnsatE eO 0 := (kmE_unsat_iff eP_wf eP_compat (fun _ => elr_ord) eO_ineq eP_root eP_core).2 hb
  have := nv_unsatE.1 hun
  simp [est, eS, PClause.bot, eU, eE, eA] at this

/-- `kmE_entails_iff` applies to the run: `A ⊑ A`, so the saturated query
context of `A` holds the unit `→ A(x)`. -/
theorem nv_kmE_entails : unitG (.p (.c 0) none) ∈ saturateE eP false := by
  have h := (kmE_entails_iff eP_wf eP_compat (fun _ => elr_ord) eO_ineq eP_root (B := 0) eP_core
    (fun C hC => absurd (Subsingleton.elim C 0) hC)).1 (fun _ _ _ _ hA => hA)
  exact h.resolve_left nv_kmE_unsat

end EqProcNV

/-! ## The Rust instance with equality (`EqRust`) -/

section EqRustNV

open EqGlobal EqProc EqRust

/-- The engine's run (its literal order, the central strategy) on `eO`. -/
noncomputable def rP : SetupE EF (Fin 1) (Fin 1) (ECtx EF (Fin 1) (Fin 1)) :=
  rustSetupE eO efr (fun r => r.val)

theorem rP_wf : rP.WF := rustSetupE_wf eO_guarded Fin.val_injective _

attribute [local irreducible] saturateE runE

/-- `kmE_unsat_iff_eng` applies to the Rust run: the query context of `A`
does not hold the empty clause. -/
theorem nv_rust_sat : PClause.bot ∉ saturateE rP (.inl (some 0)) := by
  intro hb
  have hun : UnsatE eO 0 := (kmE_unsat_iff_eng (P := rP) rP_wf (rid := fun r => r.val)
    Fin.val_injective rustSetupE_mx rustSetupE_mxl eO_ineq (q := .inl (some 0)) rfl rfl).2 hb
  exact nv_kmE_unsat ((kmE_unsat_iff eP_wf eP_compat (fun _ => elr_ord) eO_ineq eP_root
    eP_core).1 hun)

/-- `kmE_entails_iff_eng` applies to the Rust run and reads off `A ⊑ A`. -/
theorem nv_rust_entails : unitG (.p (.c 0) none) ∈ saturateE rP (.inl (some 0)) :=
  ((kmE_entails_iff_eng (P := rP) rP_wf (rid := fun r => r.val) Fin.val_injective
    rustSetupE_mx rustSetupE_mxl eO_ineq (q := .inl (some 0)) rfl rfl 0).1
    (fun _ _ _ _ hA => hA)).resolve_left nv_rust_sat

end EqRustNV

/-! ## Role-inclusion automata (`FrontRIA`) -/

section RIANV

open FrontRIA FrontTrans

/-- `t` (`0`) transitive, `t ⊑ r` (`1`). -/
def rRb : RBox (Fin 2) := ⟨[(0, 1)], [(0, 0, 0)]⟩

/-- KM's automaton for `r` (what `build` makes for this RBox; probe `t1.ofn`). -/
def rA : Aut (Fin 2) := ⟨[(2, 1, 3), (4, 0, 5)], [(0, 2), (3, 1), (2, 4), (5, 3), (5, 4)]⟩

def rmk : ℕ → ℕ := fun q => 10 + q

/-- `A ⊑ ∃t.B`, `B ⊑ ∃t.C`, `t ⊑ r`, `∃r.C ⊑ D` (concepts `A B C D` = `0 1 2 3`),
with KM's `__ria__` clauses for the consumer. -/
def rO : List (OClause (Fin 2) ℕ (Fin 2)) :=
  [⟨[.cx 0], [.out 0 (.f 0)]⟩, ⟨[.cx 0], [.cn 1 (.f 0)]⟩, ⟨[.cx 1], [.out 0 (.f 1)]⟩,
    ⟨[.cx 1], [.cn 2 (.f 1)]⟩, inclC 0 1, consumer [] [2] [3] 1, ⟨onX [2], [.cx (rmk 1)]⟩,
    ⟨onX [] ++ [.cx (rmk 0)], onX [3]⟩] ++ markerMv rA rmk

theorem rA_gen : ∀ R w, Gen rRb R w → (R = 0 → AccW rRb rA 4 w 5) ∧ (R = 1 → AccW rRb rA 2 w 3) := by
  intro R w h
  induction h with
  | base R =>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact AccW.move (q' := 5) (S := 0) (by simp [rA]) Relation.ReflTransGen.refl (AccW.nil _)
    · exact AccW.move (q' := 3) (S := 1) (by simp [rA]) Relation.ReflTransGen.refl (AccW.nil _)
  | @sub S R w hp _ ih =>
    simp only [rRb, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have h1 := ih.1 rfl
    have := accW_append (AccW.eps (q := 2) (q' := 4) (by simp [rA]) (AccW.nil 4)) (accW_append h1
      (AccW.eps (q := 5) (q' := 3) (by simp [rA]) (AccW.nil 3)))
    simpa using this
  | @chain S₁ S₂ R w₁ w₂ hp _ _ ih₁ ih₂ =>
    simp only [rRb, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    exact accW_append (ih₁.1 rfl) (AccW.eps (q' := 4) (by simp [rA]) (ih₂.1 rfl))

theorem rO_sub : ∀ p ∈ rRb.sub, inclC p.1 p.2 ∈ rO := by
  intro p hp; simp only [rRb, List.mem_singleton] at hp; subst hp; simp [rO]

theorem rO_adm : ∀ oc ∈ rO, AdmR rRb rO oc := by
  have hmv : ∀ c ∈ (markerMv rA rmk : List (OClause (Fin 2) ℕ (Fin 2))), c ∈ rO :=
    fun c hc => List.mem_append_right _ hc
  have free : ∀ (Gs : List ℕ) (H : List (OA (Fin 2) ℕ (Fin 2))),
      AdmR rRb rO ⟨Gs.map .cx, H⟩ := fun Gs H => Or.inl (fun a ha R hR => by
    obtain ⟨G, -, rfl⟩ := List.mem_map.1 ha; simp [roleOf] at hR)
  intro oc hoc
  simp only [rO, markerMv, rA, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.nil_append] at hoc
  rcases hoc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨m, hm, rfl⟩ | ⟨p, hp, rfl⟩
  · exact free [0] _
  · exact free [0] _
  · exact free [1] _
  · exact free [1] _
  · exact Or.inr (Or.inr (Or.inr ⟨0, 1, by simp [rRb], rfl⟩))
  · exact Or.inr (Or.inl ⟨[], [2], [3], 1, rA, rmk, rfl, fun w hw => by
      have := (rA_gen 1 w hw).2 rfl
      exact AccW.eps (q' := 2) (by simp [rA]) (by
        simpa using accW_append this (AccW.eps (q' := 1) (by simp [rA]) (AccW.nil 1))),
      by simp [rO], hmv, by simp [rO]⟩)
  · exact free [2] _
  · exact free [rmk 0] _
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨1, rA, rmk, 2, 3, rfl,
        fun w hw => (rA_gen 1 w hw).2 rfl, hmv⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨0, rA, rmk, 4, 5, rfl,
        fun w hw => (rA_gen 0 w hw).1 rfl, hmv⟩))
  · exact free [rmk p.2] _

/-- `entails_ria_iff` applies: over names the encoded clauses (without
`Trans(t)`) entail exactly what they entail with the RBox. -/
theorem nv_entails_ria : Entails rO 0 3 ↔ ∀ (D : Type) (I : Interp (Fin 2) ℕ (Fin 2) D),
    Model I rO → RModel I rRb → ∀ d, I.conc 0 d → I.conc 3 d :=
  entails_ria_iff rO_adm rO_sub 0 3

/-- And the right-hand side holds (`t` transitive, `t ⊑ r`), so the encoded
clause set alone entails `A ⊑ D`, which needs both steps of `t`. -/
theorem nv_ria_entails : Entails rO 0 3 := by
  refine nv_entails_ria.2 (fun D I hI hR d hA => ?_)
  have step : ∀ (oc : OClause (Fin 2) ℕ (Fin 2)), oc ∈ rO → ∀ d (e : ℕ → D),
      (∀ a ∈ oc.body, holdsO I d e a) → ∃ a ∈ oc.head, holdsO I d e a := fun oc h => hI oc h
  obtain ⟨a1, ha1, h1⟩ := step ⟨[.cx 0], [.out 0 (.f 0)]⟩ (by simp [rO]) d (fun _ => d)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hA)
  obtain ⟨a2, ha2, h2⟩ := step ⟨[.cx 0], [.cn 1 (.f 0)]⟩ (by simp [rO]) d (fun _ => d)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hA)
  simp only [List.mem_singleton] at ha1 ha2; subst ha1 ha2
  obtain ⟨a3, ha3, h3⟩ := step ⟨[.cx 1], [.out 0 (.f 1)]⟩ (by simp [rO]) (I.fn 0 d) (fun _ => d)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact h2)
  obtain ⟨a4, ha4, h4⟩ := step ⟨[.cx 1], [.cn 2 (.f 1)]⟩ (by simp [rO]) (I.fn 0 d) (fun _ => d)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact h2)
  simp only [List.mem_singleton] at ha3 ha4; subst ha3 ha4
  have ht : I.role 0 d (I.fn 1 (I.fn 0 d)) := hR.2 (0, 0, 0) (by simp [rRb]) _ _ _ h1 h3
  have hr : I.role 1 d (I.fn 1 (I.fn 0 d)) := hR.1 (0, 1) (by simp [rRb]) _ _ ht
  obtain ⟨a5, ha5, h5⟩ := step (consumer [] [2] [3] 1) (by simp [rO]) d (fun _ => I.fn 1 (I.fn 0 d))
    (by
      intro a ha
      simp only [consumer, onX, onZ, List.map_nil, List.map_cons, List.nil_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hr
      · exact h4)
  simp only [consumer, onX, List.map_cons, List.map_nil, List.mem_singleton] at ha5
  subst ha5; exact h5

theorem rRb_subR {U V : Fin 2} (h : SubR rRb U V) : U = V ∨ (U = 0 ∧ V = 1) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    simp only [rRb, List.mem_singleton, Prod.mk.injEq] at hbc
    obtain ⟨rfl, rfl⟩ := hbc
    rcases ih with rfl | ⟨_, h⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd h (by decide)

/-- Every word `rA` accepts is a word of `r` (the soundness side condition). -/
theorem rA_sound_aux {q q₂ : ℕ} {w : List (Fin 2)} (h : AccW rRb rA q w q₂) : q₂ = 1 →
    (q = 0 → Gen rRb 1 w) ∧ (q = 2 → Gen rRb 1 w) ∧ (q = 4 → Gen rRb 0 w) ∧
      (q = 5 → w = [] ∨ Gen rRb 0 w) ∧ (q = 3 → w = []) ∧ (q = 1 → w = []) := by
  induction h with
  | nil q =>
    intro h; subst h
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩ <;> intro h <;> exact absurd h (by decide)
  | @eps q q' q₂ w hq _ ih =>
    intro h2; obtain ⟨i0, i2, i4, i5, i3, i1⟩ := ih h2
    simp only [rA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => i2 rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => i1 rfl, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => Gen.sub (S := 0) (by simp [rRb]) (i4 rfl), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inl (i3 rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => Or.inr (i4 rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | @move q q' q₂ S U w hq hU _ ih =>
    intro h2; obtain ⟨i0, i2, i4, i5, i3, i1⟩ := ih h2
    simp only [rA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [i3 rfl]
      rcases rRb_subR hU with rfl | ⟨rfl, -⟩
      · exact Gen.base _
      · exact Gen.sub (by simp [rRb]) (Gen.base _)
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      have hU0 : U = 0 := by
        rcases rRb_subR hU with h | ⟨_, h⟩
        · exact h
        · exact absurd h (by decide)
      subst hU0
      rcases i5 rfl with rfl | hw
      · exact Gen.base _
      · exact Gen.chain (w₁ := [0]) (by simp [rRb]) (Gen.base _) hw

theorem rA_sound : ∀ w, AccW rRb rA 0 w 1 → Gen rRb 1 w :=
  fun _ h => (rA_sound_aux h rfl).1 rfl

/-- The empty interpretation over one point (a model of the RBox and the
consumer). -/
def rI : Interp (Fin 2) ℕ (Fin 2) Unit := ⟨fun _ _ => False, fun _ _ _ => False, fun _ d => d⟩

/-- `ria_marker_sound` applies (KM's automaton for probe `t1`, fresh markers). -/
theorem nv_ria_sound :
    Model (updR rI rmk (mset rI rRb rA [2]))
      ((⟨onX [2], [.cx (rmk 1)]⟩ : OClause (Fin 2) ℕ (Fin 2)) :: markerMv rA rmk ++
        [⟨onX [] ++ [.cx (rmk 0)], onX [3]⟩]) :=
  (ria_marker_sound (I := rI) (Gs := []) (Ds := [3]) (R := 1)
    (fun a b h => by simpa [rmk] using h)
    (fun q => by simp [rmk]; omega) ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩ rA_sound
    (fun _ _ _ h => h.elim)).2

end RIANV

end ContextCalculus.CBAlg.NonVacuity
