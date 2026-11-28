import ContextCalculus.CBAlg.Deviations
import ContextCalculus.CBAlg.Equality
import ContextCalculus.CBAlg.Rename
import ContextCalculus.CBAlg.NoOffer
import ContextCalculus.CBAlg.EqLayer
import ContextCalculus.CBAlg.EqFlat
import ContextCalculus.CBAlg.EqPred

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
    exact ⟨⟨∅, {.p 0 0}⟩, by simp [pS], by simp, by decide⟩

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

end ContextCalculus.CBAlg.NonVacuity
