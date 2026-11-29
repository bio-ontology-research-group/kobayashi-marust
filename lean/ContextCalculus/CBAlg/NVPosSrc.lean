import ContextCalculus.CBAlg.ReadoutK
import ContextCalculus.CBAlg.NVFrontPos

/-!
# A bundled run state over the source-level clause types

`NVFrontPos.nv_posRunOK` showed the bundle `PosRunOK` non-vacuous on
hand-written clauses over `Fin 3`.  Here the same run is stated over KM's
source-level clause types (`FSym`, `CSym`, `RSym` of `Front`) for the
clauses `Front.tr` gives for a real source: the TBox `A ⊑ D` (class names
`1 = A`, `2 = D`) with one individual `o` whose nominal is the class
`0 = {o}` (`nom o = 0`, KM's `__nom__o`).  Two roots: the query element of
`A` (clauses `→ A(x)`, `A(x) → D(x)`, `→ D(x)`) and the individual
(`→ {o}(x)`); both elements and the ground context hold `→ {o}(o)` and the
ground instance `A(o) → D(o)`, and the ground context the r-Succ hypotheses.

* `tr_src`: `Front.tr` of the source is the one clause `A(x) → D(x)`.
* `nv_posRunOK_src`: every field of `PosRunOK` holds.
* `nv_km_posnom_entails`: `km_posnom_entails` on it: the query context reads
  off `A ⊑ D`, and the source entails it (`SEntailsP`).
-/

namespace ContextCalculus.CBAlg.NVPosSrc

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.GroundReal ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.SoundB ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.Front ContextCalculus.CBAlg.FrontPos

abbrev CS := CSym (Fin 3) Unit
abbrev FS := FSym (Fin 3) Unit
abbrev RS := RSym Unit
abbrev XBr := XB FS CS RS Unit

instance instDXBr : DecidableEq XBr := instDecidableEqXB
instance instDPXBr : DecidableEq (PClause XBr) := inferInstance

abbrev c0 : CS := .inl 0
abbrev c1 : CS := .inl 1
abbrev c2 : CS := .inl 2

abbrev x0 : XBr := .a (.l (.cx c0))
abbrev x1 : XBr := .a (.l (.cx c1))
abbrev x2 : XBr := .a (.l (.cx c2))
abbrev g0 : XBr := .a (.g c0 ())
abbrev g1 : XBr := .a (.g c1 ())
abbrev g2 : XBr := .a (.g c2 ())

/-- The source: `A ⊑ D`. -/
def Osrc : List (Axiom (Fin 3) Unit) := [.sub (.atom 1) (.atom 2)]

abbrev intro : Concept (Fin 3) Unit → Bool := fun _ => false
abbrev nom : Unit → Fin 3 := fun _ => 0

abbrev oc : OClause FS CS RS := ⟨[.cx c1], [.cx c2]⟩
abbrev O : List (OClause FS CS RS) := [oc]

theorem tr_src : Front.tr intro Osrc [] = O := by
  simp [Front.tr, Osrc, axClauses, nnf, defs, qn, cx']

def VB : Bool → XBr → Prop
  | false => fun a => a = x1 ∨ a = x2 ∨ a = g0
  | true => fun a => a = x0 ∨ a = g0

def r : Real FS CS RS Unit Bool where
  V e a := VB e (.a a)
  ρ _ _ := none
  next _ _ := false
  ind _ := true
  gc B _ := B = c0
  gr _ _ _ := False

abbrev gAD : PClause XBr := ⟨{g1}, {g2}⟩
abbrev fg0 : PClause XBr := ⟨∅, {g0}⟩

def SE : Bool → Finset (PClause XBr)
  | false => {fg0, ⟨∅, {x1}⟩, ⟨{x1}, {x2}⟩, ⟨∅, {x2}⟩, gAD}
  | true => {fg0, ⟨∅, {x0}⟩, gAD}

def Sr : Bool → Finset (PClause XBr) := fun _ => {fg0, hypA x0, hypA x1, hypA x2, gAD}

def lt : Bool → XBr → XBr → Prop := fun _ _ _ => False

theorem supp1 {e : Bool} {a : XBr} (h : (⟨∅, {a}⟩ : PClause XBr) ∈ SE e) :
    SuppA (lt e) (SE e) (VB e) a :=
  ⟨_, h, ⟨by simp, fun _ _ h => h⟩, by simp, by simp⟩

theorem good : ∀ e, GoodG IsGB (lt e) (SE e) (VB e) := by
  intro e
  cases e
  · refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
    · simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> intro hb <;> simp_all [VB]
    · simp only [VB] at ha
      rcases ha with rfl | rfl | rfl
      · exact supp1 (by simp [SE])
      · exact supp1 (by simp [SE])
      · exact absurd trivial hg
  · refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
    · simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> intro hb <;> simp_all [VB]
    · simp only [VB] at ha
      rcases ha with rfl | rfl
      · exact supp1 (by simp [SE])
      · exact absurd trivial hg

theorem g0_of {e : Bool} {a : XBr} (ha : IsGB a) (hV : VB e a) : a = g0 := by
  cases e <;> simp only [VB] at hV
  · rcases hV with rfl | rfl | rfl <;> simp_all [IsGB]
  · rcases hV with rfl | rfl <;> simp_all [IsGB]

theorem freeK_g1 (e : Bool) : FreeK IsGB (lt e) (SE e) g1 := by
  refine ⟨trivial, fun d hd hm => ?_⟩
  have h := hm.1
  cases e <;> simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at h

theorem hps : ∀ e, ProvSupp IsGB (lt e) (SE e) (VB e) := by
  intro e a ha hV _
  rw [g0_of ha hV]
  exact ⟨fg0, by cases e <;> simp [SE], ⟨by simp, fun _ _ h => h⟩, by simp, by simp⟩

theorem hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (lt e) (Sr e) (VB e) a := by
  intro e a ha hV
  rw [g0_of ha hV]
  refine ⟨fg0, by simp [Sr], ⟨by simp, fun _ _ h => h⟩, fun b hb => ?_, by simp, by simp⟩
  simp only [lits, Finset.empty_union, Finset.mem_singleton] at hb; subst hb; trivial

theorem hloc : ∀ e, LocClB O (lt e) (r.ρ e) (SE e) := by
  intro e oc' hoc t _ prem hp
  simp only [O, List.mem_singleton] at hoc; subst hoc
  have hx1 : x1 ∈ ([OA.cx c1].map (fun a => XB.a (instX (r.ρ e) (fun _ => t) a))).toFinset := by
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
    rcases hm with h | h | h <;> rw [h] at h2 <;> simp at h2

theorem hrs : ∀ e, RSuccClS (lt e) (fun _ => False) TrigB (SE e) (Sr e) := by
  intro e c hc a ht hmax _
  have hpos := hmax.1
  refine subX_refl ?_
  cases e <;> simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at hpos <;> subst hpos <;>
    simp_all [Sr, TrigB, TrigX]

theorem hhy : ∀ e, ∀ oc ∈ O, ∀ o : Unit, HyperFull (lt e) (Sr e)
    (oc.body.map (fun a => XB.a (invX o a))).toFinset
    (oc.head.map (fun a => XB.a (invX o a))).toFinset := by
  intro e oc' hoc o prem hp
  simp only [O, List.mem_singleton] at hoc; subst hoc
  cases o
  exfalso
  obtain ⟨hm, hmax⟩ := hp g1 (by simp [invX])
  have h2 := hmax.1
  simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h <;> rw [h] at h2 <;> simp [hypA] at h2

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

theorem hrp : ∀ e, RPredCl (FreeK IsGB (lt e) (SE e)) (lt e) (fun _ => False) (SE e) (Sr e) := by
  intro e d hd prem hp
  simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
  have hng : ∀ a : XBr, ¬ IsGB a → ¬ FreeK IsGB (lt e) (SE e) a :=
    fun a h hf => h hf.1
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fg0, by cases e <;> simp [SE], by simp, fun b hb => ?_⟩
    simp only [Finset.mem_singleton] at hb; subst hb
    simp [resA]
  · obtain ⟨hm, hmax, -⟩ := hp x0 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · obtain ⟨hm, hmax, -⟩ := hp x1 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · obtain ⟨hm, hmax, -⟩ := hp x2 (by simp [hypA]) (hng _ (by simp [IsGB]))
    exact rpred_hyp_gen _ hm hmax.1 (hng _ (by simp [IsGB]))
  · refine ⟨gAD, by cases e <;> simp [SE], fun b hb => ?_, fun b hb => ?_⟩
    · simp only [Finset.mem_singleton] at hb; subst hb
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨by simp, freeK_g1 e⟩)
    · simp only [Finset.mem_singleton] at hb; subst hb
      simp [resA]

def R : PosRun FS CS RS Unit Bool :=
  ⟨r, VB, fun _ => 0, fun _ => none, SE, Sr, fun _ => ∅, lt, lt,
    fun _ _ => 0, fun _ => False, fun B _ => B = c0⟩

/-- **The bundle over the source-level clause types.** -/
theorem nv_posRunOK_src : PosRunOK O (nomC nom) R := by
  exact
  { hVr := fun _ _ => Iff.rfl
    hdep := fun _ _ _ h => by simp [R] at h
    hirr := fun _ _ h => h
    hirrr := fun _ _ h => h
    hroot := fun e _ => ⟨good e, fun B o => by cases e <;> simp [R, VB]⟩
    hV := fun _ _ _ h => by simp [R] at h
    hinj := fun _ _ _ h => by simp [R] at h
    htm := fun _ _ _ h => by simp [R] at h
    hord := fun _ _ _ _ _ _ _ h => False.elim h
    hbody := fun _ _ _ h => by simp [R] at h
    hcl := fun _ _ _ h => by simp [R] at h
    hps := hps
    hcore := fun _ _ _ h => by simp [R] at h
    hdel := fun _ _ _ h => by simp [R] at h
    hpar := fun e i _ hF => absurd hF (by
      rintro ⟨a, ha, hV⟩
      cases e <;> simp only [R, r, VB] at hV <;> (try rcases hV with h | h | h) <;>
        simp_all [LA.isF])
    hgc := fun _ _ => by simp [R, r]
    hrootC := fun o B => by simp [R, r, VB]
    hrootRo := fun o Q o' => by simp [R, r, VB]
    hrootRi := fun o Q o' => by simp [R, r, VB]
    hindInj := fun _ _ _ => rfl
    hchildNR := fun _ _ _ _ => by simp [R, r]
    hnomExact := fun _ _ => by simp [R, r, nomC]
    hnonRoot := fun e he o => by
      cases e
      · simp [R, r, VB, nomC, nom]
      · exact absurd rfl (he ())
    hloc := hloc
    hrs := hrs
    hhy := hhy
    hrp := hrp
    hneq := fun _ _ h => h.elim
    hgs := hgs }

theorem sound_false : ∀ c ∈ SE false, ValidB O (nomC nom) {x1} c := by
  have hA : ValidB O (nomC nom) {x1} ⟨∅, {x1}⟩ :=
    validB_unit (Finset.mem_singleton_self _)
  have hAD : ValidB O (nomC nom) {x1} ⟨{x1}, {x2}⟩ :=
    validB_weaken (inst_validB (oc := oc) (by simp) (fun _ => .y)) (by decide) (by decide)
  intro c hc
  simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact nomSelf_validB (O := O) (nom := nomC nom) ()
  · exact hA
  · exact hAD
  · exact validB_cut x1 hA hAD (by decide) (by decide)
  · exact validB_weaken (inv_validB (oc := oc) (by simp) (by decide) ()) (by decide) (by decide)

/-- **`km_posnom_entails` on a real source**: the query context of `A` reads
off `A ⊑ D` from `→ D(x)`, and the source with the individual `o` entails
it. -/
theorem nv_km_posnom_entails :
    ((∃ c ∈ R.SE false, c.neg ⊆ {x1} ∧ c.pos ⊆ {x2}) ↔ SEntailsP nom Osrc 1 2) ∧
      SEntailsP nom Osrc 1 2 := by
  have hcov : Covers Osrc [] := by
    intro ax hax; simp only [Osrc, List.mem_singleton] at hax; subst hax
    simp [nnf, ConOK]
  have hneg : NegCover intro Osrc := by
    intro ax hax; simp only [Osrc, List.mem_singleton] at hax; subst hax
    simp [nnf, NegOK]
  have h0 : PosRunOK (Front.tr intro Osrc []) (nomC nom) R := tr_src ▸ nv_posRunOK_src
  have hh := km_posnom_entails intro hcov hneg (A := 1) (B := 2) h0 (e0 := false) rfl
    (show VB false x1 from Or.inl rfl) (tr_src ▸ sound_false) (by
      intro c hc hm
      simp only [R, SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp_all [MaxA])
  exact ⟨hh, hh.1 ⟨⟨∅, {x2}⟩, by simp [R, SE], by simp, by simp⟩⟩

end ContextCalculus.CBAlg.NVPosSrc
