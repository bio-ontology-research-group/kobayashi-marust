import ContextCalculus.CBAlg.GroundReal
import ContextCalculus.CBAlg.NVGroundSk

/-!
# Non-vacuity of `GroundReal`

One individual `o` (concept `0` is `{o}`), the ontology clause `A(x) → D(x)`
(`A = 1`, `D = 2`), two elements: the query element (`false`, with `A`
asserted, so its clauses hold `→ A(x)`, `A(x) → D(x)` and the Hyper conclusion
`→ D(x)`) and the individual (`true`, with `→ {o}(x)`).  Each element's copy
of the ground context holds the r-Succ hypotheses `B(x) → B(x)` and the ground
instance `A(o) → D(o)`, which r-Pred copies back into both elements.  Every
hypothesis of `realOK_of_forest` holds (`nv_realOK`), and `forest_sat` gives a
model of the clause with `{o}^I = {o}` in which the query element is in `A`
(`nv_forest_sat`).
-/

namespace ContextCalculus.CBAlg.NVGroundReal

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.GroundReal

abbrev XBr := XB Unit (Fin 3) Unit Unit

abbrev x0 : XBr := .a (.l (.cx 0))
abbrev x1 : XBr := .a (.l (.cx 1))
abbrev x2 : XBr := .a (.l (.cx 2))
abbrev g1 : XBr := .a (.g 1 ())
abbrev g2 : XBr := .a (.g 2 ())
abbrev g0 : XBr := .a (.g 0 ())

abbrev oc : OClause Unit (Fin 3) Unit := ⟨[.cx 1], [.cx 2]⟩
abbrev O : List (OClause Unit (Fin 3) Unit) := [oc]

def VB : Bool → XBr → Prop
  | false => fun a => a = x1 ∨ a = x2 ∨ a = g0
  | true => fun a => a = x0 ∨ a = g0

def r : Real Unit (Fin 3) Unit Unit Bool where
  V e a := VB e (.a a)
  ρ _ _ := none
  next _ _ := false
  ind _ := true
  gc B _ := B = 0
  gr _ _ _ := False

abbrev gAD : PClause XBr := ⟨{g1}, {g2}⟩

def SE : Bool → Finset (PClause XBr)
  | false => {⟨∅, {x1}⟩, ⟨{x1}, {x2}⟩, ⟨∅, {x2}⟩, gAD}
  | true => {⟨∅, {x0}⟩, gAD}

def Sr : Bool → Finset (PClause XBr) := fun _ => {hypA x0, hypA x1, hypA x2, gAD}

def lt : Bool → XBr → XBr → Prop := fun _ _ _ => False

theorem supp1 {e : Bool} {a : XBr} (h : (⟨∅, {a}⟩ : PClause XBr) ∈ SE e) :
    SuppA (lt e) (SE e) (VB e) a :=
  ⟨_, h, ⟨by simp, fun _ _ h => h⟩, by simp, by simp⟩

theorem good : ∀ e, GoodG IsGB (lt e) (SE e) (VB e) := by
  intro e
  cases e
  · refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
    · simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> intro hb <;> simp_all [VB]
    · simp only [VB] at ha
      rcases ha with rfl | rfl | rfl
      · exact supp1 (by simp [SE])
      · exact supp1 (by simp [SE])
      · exact absurd trivial hg
  · refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
    · simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> intro hb <;> simp_all [VB]
    · simp only [VB] at ha
      rcases ha with rfl | rfl
      · exact supp1 (by simp [SE])
      · exact absurd trivial hg

/-- r-Pred of a hypothesis `a → a` against a premise with `a` in its head is
subsumed by the premise. -/
theorem rpred_hyp {S : Finset (PClause XBr)} {a : XBr} {prem : XBr → PClause XBr}
    (hm : prem a ∈ S) (ha : a ∈ (prem a).pos) (hg : ¬ IsGB a) :
    SubX' (resA IsGB {a} {a} prem) S := by
  refine ⟨prem a, hm, fun b hb => ?_, fun b hb => ?_⟩
  · simp only [resA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_singleton]
    exact Or.inr ⟨a, ⟨rfl, hg⟩, hb⟩
  · simp only [resA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_singleton, Finset.mem_erase]
    by_cases hba : b = a
    · exact Or.inr hba
    · exact Or.inl ⟨a, ⟨rfl, hg⟩, hba, hb⟩

theorem nv_realOK : RealOK O (fun _ => (0 : Fin 3)) r := by
  refine realOK_of_forest r VB (fun _ _ => Iff.rfl) (fun _ => none) (fun B _ => B = 0) SE Sr lt lt
    (fun _ => False) good ?hG (fun _ _ _ h => by simp at h) ?hpar (fun _ _ => Iff.rfl)
    ?hrootC ?hrootRo ?hrootRi (fun _ _ _ => rfl) (fun _ _ _ _ => by simp [r])
    (fun _ _ => by simp [r]) ?hnonRoot ?hloc (fun _ _ h => h) ?hrs ?hhy ?hrp
    (fun _ _ h => h.elim)
  case hG => intro e B o; cases e <;> simp [VB]
  case hpar =>
    rintro e i - ⟨a, ha, hV⟩
    cases e <;> simp only [r, VB] at hV <;> (try rcases hV with h | h | h) <;>
      simp_all [LA.isF]
  case hrootC => intro o B; simp [r, VB]
  case hrootRo => intro o R o'; simp [r, VB]
  case hrootRi => intro o R o'; simp [r, VB]
  case hnonRoot =>
    intro e he o
    cases e
    · simp [r, VB]
    · exact absurd rfl (he ())
  case hloc =>
    intro e oc' hoc t _ prem hp
    simp only [O, List.mem_singleton] at hoc; subst hoc
    have hx1 : x1 ∈ ([OA.cx 1].map (fun a => XB.a (instX (r.ρ e) (fun _ => t) a))).toFinset := by
      simp [instX]
    obtain ⟨hm, hmax⟩ := hp x1 hx1 (by simp [IsGB])
    cases e
    · refine ⟨⟨∅, {x2}⟩, by simp [SE], by simp, ?_⟩
      intro b hb
      simp only [Finset.mem_singleton] at hb; subst hb
      exact Finset.mem_union_right _ (by simp [instX])
    · exfalso
      simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hm
      have h2 := hmax.1
      rcases hm with h | h <;> rw [h] at h2 <;> simp at h2
  case hrs =>
    intro e c hc a ht hmax _
    have hpos := hmax.1
    cases e <;> simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc <;>
      rcases hc with rfl | rfl | rfl | rfl <;> simp at hpos <;> subst hpos <;>
      simp_all [Sr, TrigB, TrigX]
  case hhy =>
    intro e oc' hoc o prem _
    simp only [O, List.mem_singleton] at hoc; subst hoc
    refine ⟨gAD, by simp [Sr], ?_, ?_⟩
    · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
      simp [resA, invX, IsGB]
    · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
      simp [resA, invX]
  case hrp =>
    intro e d hd prem hp
    simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · obtain ⟨hm, hmax, -⟩ := hp x0 (by simp [hypA]) (by simp [IsGB])
      exact rpred_hyp hm hmax.1 (by simp [IsGB])
    · obtain ⟨hm, hmax, -⟩ := hp x1 (by simp [hypA]) (by simp [IsGB])
      exact rpred_hyp hm hmax.1 (by simp [IsGB])
    · obtain ⟨hm, hmax, -⟩ := hp x2 (by simp [hypA]) (by simp [IsGB])
      exact rpred_hyp hm hmax.1 (by simp [IsGB])
    · refine ⟨gAD, by cases e <;> simp [SE], ?_, ?_⟩
      · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
        simp [resA, IsGB]
      · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
        simp [resA]

theorem rshape_oc : RShape oc where
  guarded := ⟨by simp [OA.hasF, OA.term?], by simp [OA.term?]⟩
  zero := by simp [OA.term?]
  oneRole := by simp [OA.guards]
  noF := by simp [OA.guards]

/-- The composed model: `A(x) → D(x)` holds, `{o}` is exactly the
individual, and the query element is in `A`. -/
theorem nv_forest_sat :
    Model r.interp O ∧ (∀ o e, r.interp.conc ((fun _ => (0 : Fin 3)) o) e ↔ e = r.ind o) ∧
      r.interp.conc 1 false :=
  forest_sat (fun c hc => by simp only [O, List.mem_singleton] at hc; subst hc; exact rshape_oc)
    nv_realOK (VB := VB) (fun _ _ => Iff.rfl) (by simp [VB])

/-- `posnom_model` on the same instance (no children, so the forest
hypotheses are those of the two roots). -/
theorem nv_posnom_model :
    Model r.interp O ∧ (∀ o e, r.interp.conc ((fun _ => (0 : Fin 3)) o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc 1 false := by
  have h := nv_realOK
  exact posnom_model (fun c hc => by simp only [O, List.mem_singleton] at hc; subst hc; exact rshape_oc)
    r VB (fun _ _ => Iff.rfl) (fun _ => 0) (fun _ => none) (fun _ _ _ h => by simp at h)
    SE Sr (fun _ => ∅) lt lt (fun _ _ => 0) (fun _ => False) (fun B _ => B = 0)
    (fun _ _ h => h) (fun _ _ h => h)
    (fun e _ => ⟨good e, fun B o => by cases e <;> simp [VB]⟩)
    (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun e i _ hF => absurd hF (by
      rintro ⟨a, ha, hV⟩
      cases e <;> simp only [r, VB] at hV <;> (try rcases hV with h | h | h) <;>
        simp_all [LA.isF]))
    (fun _ _ => Iff.rfl) h.rootC h.rootRo h.rootRi h.indInj h.childNR h.nomExact h.nonRoot
    (by
      intro e oc' hoc t _ prem hp
      simp only [O, List.mem_singleton] at hoc; subst hoc
      have hx1 : x1 ∈ ([OA.cx 1].map (fun a => XB.a (instX (r.ρ e) (fun _ => t) a))).toFinset := by
        simp [instX]
      obtain ⟨hm, hmax⟩ := hp x1 hx1 (by simp [IsGB])
      cases e
      · refine ⟨⟨∅, {x2}⟩, by simp [SE], by simp, ?_⟩
        intro b hb
        simp only [Finset.mem_singleton] at hb; subst hb
        exact Finset.mem_union_right _ (by simp [instX])
      · exfalso
        simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hm
        have h2 := hmax.1
        rcases hm with h | h <;> rw [h] at h2 <;> simp at h2)
    (by
      intro e c hc a ht hmax _
      have hpos := hmax.1
      cases e <;> simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc <;>
        rcases hc with rfl | rfl | rfl | rfl <;> simp at hpos <;> subst hpos <;>
        simp_all [Sr, TrigB, TrigX])
    (by
      intro e oc' hoc o prem _
      simp only [O, List.mem_singleton] at hoc; subst hoc
      refine ⟨gAD, by simp [Sr], ?_, ?_⟩
      · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
        simp [resA, invX, IsGB]
      · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
        simp [resA, invX])
    (by
      intro e d hd prem hp
      simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · obtain ⟨hm, hmax, -⟩ := hp x0 (by simp [hypA]) (by simp [IsGB])
        exact rpred_hyp hm hmax.1 (by simp [IsGB])
      · obtain ⟨hm, hmax, -⟩ := hp x1 (by simp [hypA]) (by simp [IsGB])
        exact rpred_hyp hm hmax.1 (by simp [IsGB])
      · obtain ⟨hm, hmax, -⟩ := hp x2 (by simp [hypA]) (by simp [IsGB])
        exact rpred_hyp hm hmax.1 (by simp [IsGB])
      · refine ⟨gAD, by cases e <;> simp [SE], ?_, ?_⟩
        · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
          simp [resA, IsGB]
        · intro b hb; simp only [Finset.mem_singleton] at hb; subst hb
          simp [resA])
    (fun _ _ h => h.elim) (Q := 1) (e0 := false) (by simp [VB])

/-! ## Delivery on the instance of `NVGroundSk` -/

/-- The child of `NVGroundSk` meets `DeliverCl`: its clause `→ r(x, o)`
covers every parent clause with `r(f(x), o)` maximal. -/
theorem nv_deliverCl :
    DeliverCl IsGB (upB ()) IfcB NVGroundSk.lt NVGroundSk.lt NVGroundSk.SEp NVGroundSk.SEc := by
  intro c hc a hI hg hmax
  have hm := hmax.1
  have ha : a = NVGroundSk.ro0 := by
    simp only [NVGroundSk.SEp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    · rcases hm with h | h
      · exact NVGroundSk.upB_so0 a hI h
      · exfalso; apply hg
        rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ |
          ⟨_, a⟩ | ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;> simp_all [upB, up, IsGB]
    · exact NVGroundSk.upB_so0 a hI hm
    · simp at hm
  subst ha
  exact Or.inl ⟨NVGroundSk.c2, by simp [NVGroundSk.SEc], by simp, by simp, by simp⟩

/-- `deliverG` derives the child's support of `r(x, o)` from the parent's
support of `r(f(x), o)`. -/
theorem nv_deliver :
    SuppA NVGroundSk.lt NVGroundSk.SEc (NVGroundSk.V true) NVGroundSk.ro0 := by
  obtain ⟨hall, hro, -⟩ := NVGroundSk.nv_root_forestB
  have hp := (hall false).1
  have hc := (hall true).1
  simp only [NVGroundSk.SE, NVGroundSk.V, if_true, if_false, Bool.false_eq_true] at hp hc hro ⊢
  exact deliverG (fun a => lt_irrefl (NVGroundSk.rk a)) nv_deliverCl hp hc.1
    (fun b hb => ItrueOver_of_V _ _ _ _ hb) trivial (by simp [IsGB]) (by simp [IsGB, upB]) hro

/-- The same delivery from Pred provenance: each parent clause with
`r(f(x), o)` maximal (`→ r(f(x), o) ∨ B(o')`, `→ r(f(x), o)`) weakens the Pred
image of the child's `→ r(x, o)` (the Join result), in which `r(x, o)` is
maximal; `deliverCl_of_pred` gives `DeliverCl`. -/
theorem nv_deliverCl_pred :
    DeliverCl IsGB (upB ()) IfcB NVGroundSk.lt NVGroundSk.lt NVGroundSk.SEp NVGroundSk.SEc := by
  refine deliverCl_of_pred (upB_injOn ()) (fun c hc a hI hg hmax => Or.inl ?_)
  have hm := hmax.1
  have ha : a = NVGroundSk.ro0 := by
    simp only [NVGroundSk.SEp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    · rcases hm with h | h
      · exact NVGroundSk.upB_so0 a hI h
      · exfalso; apply hg
        rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ |
          ⟨_, a⟩ | ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;> simp_all [upB, up, IsGB]
    · exact NVGroundSk.upB_so0 a hI hm
    · simp at hm
  subst ha
  have hso : NVGroundSk.so0 ∈ c.pos := by simpa [upB] using hm
  refine ⟨NVGroundSk.c2, by simp [NVGroundSk.SEc], by simp, fun b hb => ?_, by simp,
    fun _ => ⟨∅, ∅⟩, by simp, ?_⟩
  · simp only [mem_lits, Finset.notMem_empty, Finset.mem_singleton, false_or] at hb
    subst hb; trivial
  · refine ⟨by simp [resA], ?_⟩
    simp [resA, upB, hso]

end ContextCalculus.CBAlg.NVGroundReal
