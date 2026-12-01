import ContextCalculus.CBAlg.PredK
import ContextCalculus.CBAlg.NVGroundReal

/-!
# Non-vacuity of KM's Pred (`PredK`)

Atoms `0 = A(x)`, `1 = B(o)` (ground), `2 = D(f(x))` in the parent and
`3 = D(x)` in the child (the Pred substitution maps `3 ↦ 2`).  The child
holds `B(o) → D(x)`.

* `nv_predK_not_predG`: with the parent `{A(x) → B(o), A(x) → D(f(x))}` KM's
  closure `PredKCl` holds (the provider `A(x) → B(o)` resolves `B(o)` away),
  and the verbatim closure `PredGClG` fails (`B(o) → D(f(x))` is not
  derived).  This is the modelling gap of section 4.35.
* `nv_provSupp_needed`: on that parent, with `B(o)` true and `A(x)` false,
  the valuation is good, `ProvSupp` fails, and the child's clause does not
  hold in the parent's view: `ifc_of_predK` needs `ProvSupp`.
* `nv_ifc_predK`: the parent `{A(x) → B(o), → B(o), → D(f(x))}` with the
  ground support `→ B(o)` delivered from the ground context:
  `provSupp_of_deliv` gives `ProvSupp`, and `ifc_of_predK` gives the child's
  clause in the parent's view.
* `nv_posnom_model_fullK`: every hypothesis of `posnom_model_fullK` on the
  instance of `NVGroundReal` with the ground fact `→ {o}(o)` added to both
  elements and the ground context (so `ProvSupp` and `GSupp` are not
  vacuous, and r-Pred copies the unprovided `A(o)` of `A(o) → D(o)`).
-/

namespace ContextCalculus.CBAlg.NVPredK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.PredK

abbrev isG : Fin 4 → Prop := fun a => a = 1
instance : DecidablePred isG := fun a => inferInstanceAs (Decidable (a = 1))

def upf : Fin 4 → Fin 4 := fun a => if a = 3 then 2 else a
abbrev Ifc : Fin 4 → Prop := fun a => a = 1 ∨ a = 3
def lt : Fin 4 → Fin 4 → Prop := fun _ _ => False

def cC : PClause (Fin 4) := ⟨{1}, {3}⟩
def SEc : Finset (PClause (Fin 4)) := {cC}

def pAB : PClause (Fin 4) := ⟨{0}, {1}⟩
def pAD : PClause (Fin 4) := ⟨{0}, {2}⟩
def SEp : Finset (PClause (Fin 4)) := {pAB, pAD}

theorem maxA_iff {c : PClause (Fin 4)} {a : Fin 4} : MaxA lt c a ↔ a ∈ c.pos :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ h => h⟩⟩

theorem not_freeK_1 {S : Finset (PClause (Fin 4))} (h : pAB ∈ S) : ¬ FreeK isG lt S 1 :=
  fun hf => hf.2 pAB h (maxA_iff.2 (by simp [pAB]))

theorem body_img : (cC.neg ∪ (∅ : Finset (Fin 4))).image upf = {1} := by decide

theorem head_img : cC.pos.image upf = {2} := by decide

/-- The resolvent of `B(o) → D(f(x))` against a provider `p` of `B(o)`. -/
theorem res_sub {S : Finset (PClause (Fin 4))} (h1 : pAB ∈ S) {prem : Fin 4 → PClause (Fin 4)}
    (_hp : prem 1 ∈ S ∧ MaxA lt (prem 1) 1) {d : PClause (Fin 4)} (hd : d ∈ S)
    (hdn : d.neg ⊆ (prem 1).neg) (hdp : d.pos ⊆ {2}) :
    SubX' (resA (FreeK isG lt S) {1} {2} prem) S := by
  refine ⟨d, hd, fun x hx => ?_, fun x hx => ?_⟩
  · have := hdn hx
    simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_singleton]
    exact Or.inr ⟨1, ⟨rfl, not_freeK_1 h1⟩, this⟩
  · rw [Finset.mem_singleton.1 (hdp hx)]
    exact Finset.mem_union_right _ (by simp)

theorem nv_predK_not_predG :
    PredKCl isG upf Ifc lt ∅ SEc SEp ∧ ¬ PredGClG isG upf Ifc lt ∅ SEc SEp := by
  constructor
  · intro c hc _ prem hp
    simp only [SEc, Finset.mem_singleton] at hc; subst hc
    rw [body_img, head_img]
    rw [body_img] at hp
    have h1 := hp 1 (by simp) (not_freeK_1 (by simp [SEp]))
    have hm : prem 1 = pAB := by
      have h := h1.1
      simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact h
      · have := h1.2.1; rw [h] at this; simp [pAD] at this
    exact res_sub (by simp [SEp]) h1 (d := pAD) (by simp [SEp]) (by rw [hm]; simp [pAB, pAD])
      (by simp [pAD])
  · intro h
    have := h cC (by simp [SEc]) (by decide) (fun _ => PClause.bot) (fun a ha hg => by
      rw [body_img] at ha
      exact absurd (Finset.mem_singleton.1 ha) hg)
    obtain ⟨d, hd, hdn, -⟩ := this
    simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at hd
    have h0 : (0 : Fin 4) ∈ d.neg := by rcases hd with rfl | rfl <;> simp [pAB, pAD]
    have h0' := hdn h0
    rw [body_img] at h0'
    simp [resA] at h0'

abbrev Vp : Fin 4 → Prop := fun a => a = 1

theorem nv_provSupp_needed :
    PredKCl isG upf Ifc lt ∅ SEc SEp ∧ GoodG isG lt SEp Vp ∧ ¬ ProvSupp isG lt SEp Vp ∧
      ¬ cC.sat (fun a => Vp (upf a)) := by
  refine ⟨nv_predK_not_predG.1, ⟨fun c hc hb => ?_, fun a ha hg => absurd ha hg⟩, fun h => ?_, ?_⟩
  · simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact absurd (hb 0 (by simp [pAB])) (by decide)
    · exact absurd (hb 0 (by simp [pAD])) (by decide)
  · obtain ⟨d, hd, -, hn, -⟩ := h 1 rfl rfl ⟨pAB, by simp [SEp], maxA_iff.2 (by simp [pAB])⟩
    simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact absurd (hn 0 (by simp [pAB])) (by decide)
    · exact absurd (hn 0 (by simp [pAD])) (by decide)
  · intro h
    obtain ⟨a, ha, hVa⟩ := h (fun b hb => by simp only [cC, Finset.mem_singleton] at hb; subst hb; rfl)
    simp only [cC, Finset.mem_singleton] at ha; subst ha
    revert hVa; decide

def pB : PClause (Fin 4) := ⟨∅, {1}⟩
def pD : PClause (Fin 4) := ⟨∅, {2}⟩
def SEp' : Finset (PClause (Fin 4)) := {pAB, pB, pD}
def Sr : Finset (PClause (Fin 4)) := {pB}
abbrev Vp' : Fin 4 → Prop := fun a => a = 1 ∨ a = 2

theorem predK' : PredKCl isG upf Ifc lt ∅ SEc SEp' := by
  intro c hc _ prem hp
  simp only [SEc, Finset.mem_singleton] at hc; subst hc
  rw [body_img, head_img]
  rw [body_img] at hp
  have h1 := hp 1 (by simp) (not_freeK_1 (by simp [SEp']))
  exact res_sub (by simp [SEp']) h1 (d := pD) (by simp [SEp']) (by simp [pD]) (by simp [pD])

theorem good' : GoodG isG lt SEp' Vp' := by
  refine ⟨fun c hc _ => ?_, fun a ha hg => ?_⟩
  · simp only [SEp', Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨1, by simp [pAB], Or.inl rfl⟩
    · exact ⟨1, by simp [pB], Or.inl rfl⟩
    · exact ⟨2, by simp [pD], Or.inr rfl⟩
  · rcases ha with rfl | rfl
    · exact absurd rfl hg
    · exact ⟨pD, by simp [SEp'], maxA_iff.2 (by simp [pD]), by simp [pD], by simp [pD]⟩

theorem provSupp' : ProvSupp isG lt SEp' Vp' := by
  refine provSupp_of_deliv (ltr := lt) (Sr := Sr) good'.1 (fun _ _ _ _ h => h) ?_
  intro a ha _ _
  subst ha
  refine ⟨pB, by simp [Sr], maxA_iff.2 (by simp [pB]), fun b hb => ?_, by simp [pB],
    fun b hb hba => ?_, pB, by simp [SEp'], fun _ h => h, fun _ h => h⟩
  · simp only [lits, pB, Finset.empty_union, Finset.mem_singleton] at hb; exact hb
  · simp only [pB, Finset.mem_singleton] at hb; exact absurd hb hba

theorem nv_ifc_predK : cC.sat (fun a => Vp' (upf a)) :=
  ifc_of_predK predK' good' provSupp' (by simp) cC (by simp [SEc]) (by decide)



/-! ## `posnom_model_fullK` on the instance of `NVGroundReal` -/

section Full

open ContextCalculus.CBAlg.GroundReal ContextCalculus.CBAlg.NVGroundReal

abbrev fg0 : PClause XBr := ⟨∅, {g0}⟩

def SE2 (e : Bool) : Finset (PClause XBr) := insert fg0 (NVGroundReal.SE e)
def Sr2 (e : Bool) : Finset (PClause XBr) := insert fg0 (NVGroundReal.Sr e)

theorem good2 : ∀ e, GoodG IsGB (NVGroundReal.lt e) (SE2 e) (VB e) := by
  intro e
  refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · intro _; exact ⟨g0, by simp, by cases e <;> simp [VB]⟩
    · exact (good e).1 c hc
  · obtain ⟨c, hc, hm, hn, hp⟩ := (good e).2 a ha hg
    exact ⟨c, Finset.mem_insert_of_mem hc, hm, hn, hp⟩

theorem g0_of {e : Bool} {a : XBr} (ha : IsGB a) (hV : VB e a) : a = g0 := by
  cases e <;> simp only [VB] at hV
  · rcases hV with rfl | rfl | rfl <;> simp_all [IsGB]
  · rcases hV with rfl | rfl <;> simp_all [IsGB]

/-- r-Pred of a hypothesis `a → a` (any set of copied atoms not containing `a`). -/
theorem rpred_hyp_gen (free : XBr → Prop) [DecidablePred free] {S : Finset (PClause XBr)}
    {a : XBr} {prem : XBr → PClause XBr}
    (hm : prem a ∈ S) (_ha : a ∈ (prem a).pos) (hg : ¬ free a) :
    SubX' (resA free {a} {a} prem) S := by
  refine ⟨prem a, hm, fun b hb => ?_, fun b hb => ?_⟩
  · simp only [resA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_singleton]
    exact Or.inr ⟨a, ⟨rfl, hg⟩, hb⟩
  · simp only [resA, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_singleton, Finset.mem_erase]
    by_cases hba : b = a
    · exact Or.inr hba
    · exact Or.inl ⟨a, ⟨rfl, hg⟩, hba, hb⟩

theorem freeK_g1 (e : Bool) : FreeK IsGB (NVGroundReal.lt e) (SE2 e) g1 := by
  refine ⟨trivial, fun d hd hm => ?_⟩
  have h := hm.1
  cases e <;> simp only [SE2, NVGroundReal.SE, Finset.mem_insert, Finset.mem_singleton] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at h

theorem nv_hps : ∀ e, ProvSupp IsGB (NVGroundReal.lt e) (SE2 e) (VB e) := by
  intro e a ha hV _
  rw [g0_of ha hV]
  exact ⟨fg0, by simp [SE2], ⟨by simp, fun _ _ h => h⟩, by simp, by simp⟩

theorem nv_hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (NVGroundReal.lt e) (Sr2 e) (VB e) a := by
  intro e a ha hV
  rw [g0_of ha hV]
  refine ⟨fg0, by simp [Sr2], ⟨by simp, fun _ _ h => h⟩, fun b hb => ?_, by simp, by simp⟩
  simp only [lits, Finset.empty_union, Finset.mem_singleton] at hb; subst hb; trivial

theorem nv_hloc : ∀ e, LocClB O (NVGroundReal.lt e) (r.ρ e) (SE2 e) := by
  intro e oc' hoc t _ prem hp
  simp only [O, List.mem_singleton] at hoc; subst hoc
  have hx1 : x1 ∈ ([OA.cx 1].map (fun a => XB.a (instX (r.ρ e) (fun _ => t) a))).toFinset := by
    simp [instX]
  obtain ⟨hm, hmax⟩ := hp x1 hx1 (by simp [IsGB])
  cases e
  · refine ⟨⟨∅, {x2}⟩, by simp [SE2, NVGroundReal.SE], by simp, ?_⟩
    intro b hb
    simp only [Finset.mem_singleton] at hb; subst hb
    exact Finset.mem_union_right _ (by simp [instX])
  · exfalso
    simp only [SE2, NVGroundReal.SE, Finset.mem_insert, Finset.mem_singleton] at hm
    have h2 := hmax.1
    rcases hm with h | h | h <;> rw [h] at h2 <;> simp at h2

theorem nv_hrs : ∀ e, RSuccClS (NVGroundReal.lt e) (fun _ => False) TrigB (SE2 e) (Sr2 e) := by
  intro e c hc a ht hmax _
  have hpos := hmax.1
  refine subX_refl ?_
  cases e <;> simp only [SE2, NVGroundReal.SE, Finset.mem_insert, Finset.mem_singleton] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at hpos <;> subst hpos <;>
    simp_all [Sr2, NVGroundReal.Sr, TrigB, TrigX]

theorem nv_hhy : ∀ e, ∀ oc ∈ O, ∀ o : Unit, HyperFull (NVGroundReal.lt e) (Sr2 e)
    (oc.body.map (fun a => XB.a (invX o a))).toFinset
    (oc.head.map (fun a => XB.a (invX o a))).toFinset := by
  intro e oc' hoc o prem hp
  simp only [O, List.mem_singleton] at hoc; subst hoc
  cases o
  exfalso
  obtain ⟨hm, hmax⟩ := hp g1 (by simp [invX])
  have h2 := hmax.1
  simp only [Sr2, NVGroundReal.Sr, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h <;> rw [h] at h2 <;> simp [hypA] at h2

theorem nv_hrp : ∀ e, RPredCl (FreeK IsGB (NVGroundReal.lt e) (SE2 e)) (NVGroundReal.lt e)
    (fun _ => False) (SE2 e) (Sr2 e) := by
  intro e d hd prem hp
  simp only [Sr2, NVGroundReal.Sr, Finset.mem_insert, Finset.mem_singleton] at hd
  have hng : ∀ a : XBr, ¬ IsGB a → ¬ FreeK IsGB (NVGroundReal.lt e) (SE2 e) a :=
    fun a h hf => h hf.1
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fg0, by simp [SE2], by simp, fun b hb => ?_⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    simp [resA]
  · obtain ⟨hm, hmax, -⟩ := hp x0 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · obtain ⟨hm, hmax, -⟩ := hp x1 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · obtain ⟨hm, hmax, -⟩ := hp x2 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · refine ⟨gAD, by cases e <;> simp [SE2, NVGroundReal.SE], fun b hb => ?_, fun b hb => ?_⟩
    · simp only [Finset.mem_singleton] at hb; subst hb
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by simp, freeK_g1 e⟩)
    · simp only [Finset.mem_singleton] at hb; subst hb
      simp [resA]

theorem nv_posnom_model_fullK :
    Model r.interp O ∧ (∀ o e, r.interp.conc ((fun _ => (0 : Fin 3)) o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc 1 false := by
  have h := nv_realOK
  exact posnom_model_fullK (fun c hc => by simp only [O, List.mem_singleton] at hc; subst hc; exact rshape_oc)
    r VB (fun _ _ => Iff.rfl) (fun _ => 0) (fun _ => none) (fun _ _ _ h => by simp at h)
    SE2 Sr2 (fun _ => ∅) NVGroundReal.lt NVGroundReal.lt (fun _ _ => 0) (fun _ => False)
    (fun B _ => B = 0)
    (fun _ _ h => h) (fun _ _ h => h)
    (fun e _ => ⟨good2 e, fun B o => by cases e <;> simp [VB]⟩)
    (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun _ _ _ _ _ _ _ h => False.elim h) (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    nv_hps (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun e i _ hF => absurd hF (by
      rintro ⟨a, ha, hV⟩
      cases e <;> simp only [r, VB] at hV <;> (try rcases hV with h | h | h) <;>
        simp_all [LA.isF]))
    (fun _ _ => Iff.rfl) h.rootC h.rootRo h.rootRi h.indInj h.childNR h.nomExact h.nonRoot
    nv_hloc nv_hrs nv_hhy nv_hrp (fun _ _ h => h.elim) nv_hgs (Q := 1) (e0 := false) (by simp [VB])

end Full

end ContextCalculus.CBAlg.NVPredK
