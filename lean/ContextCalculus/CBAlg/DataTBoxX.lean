import ContextCalculus.CBAlg.DataRealX

/-!
# Forced data without individuals: KM's unsorted abstraction (`docs/CB-ALGORITHM-PROOF.md` section 4.72)

On an input without individuals KM runs the **unsorted** abstraction `s` of
the data (`DataInertX`): a data property is a role, a datatype or literal a
class name, and `⊤` ranges over the data nodes too, so every class axiom of
`s` is also read at data nodes. Section 4.63 (`DataRealX`) compares KM's
*sorted* source with the real semantics; this file compares the unsorted
source itself with the real semantics (`FModelR`: objects and real values
kept apart, class axioms over objects only).

The two have the same subsumptions between object class names and the same
consistency (`fentailsX_tbox_real_iff`, `fconsistentX_tbox_real_iff`) when
(`TBoxR`)

* `s` has no individuals (no assertions, nominals, identities);
* the conditions of section 4.63 on counting and polarity hold (`ShapeOK`,
  read with a class name `Dm` that does not occur in `s`);
* every class axiom is **object-pure** (`OP`: datatype names only inside a
  forward data role, data roles never inverted) or a **datatype clause**
  (`DOnly`: role-free, datatype names only); the datatype clauses are the
  list `DT`, and each is true at a point with no label (`dt0`: each has a
  datatype name in its body);
* `Realize` and `DtSound` for `DT` (section 4.63; for KM's XSD map sections
  4.66 and 4.70).

* **`fmodelX_copy`**: a real model gives a model of `s` in which every data
  value `v` is a *copy* of one object `e₀`: the domain is `Obj × Option V`,
  `(x, none)` the objects, `(x, some v)` a copy of the whole object part
  for each value, and `(e₀, some v)` the data node of `v` (it carries the
  labels of `e₀` and the datatype names of `v`). So the class axioms hold at
  data nodes as they hold at `e₀`, inverse roles and counting included.
* **`fmodelR_split`**: a model `M` of `s` gives a real model: `splitI`
  puts the objects on the left and a copy of every element as a data node on
  the right (`MSorts`), and section 4.63's `realR` replaces each data node by
  a value realizing its labels.
-/

namespace ContextCalculus.CBAlg.DataTBoxX

open ContextCalculus.CBAlg FrontRIA Front FrontQG FrontSRIQG FrontSRIQ FrontABox AboxSep Composed
  ComposedI ComposedX FrontSelf NomNeg DataInertX DataSortX DataRealX

set_option linter.unusedSectionVars false

variable {CN RN Ind V : Type}

/-! ## The conditions -/

section Defs

variable (Dm : CN) (U : RN → Prop) (Dn : CN → Prop)

/-- Role-free, datatype names only. -/
def DOnly : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => Dn A
  | .not C => DOnly C
  | .and C E => DOnly C ∧ DOnly E
  | .or C E => DOnly C ∧ DOnly E
  | _ => False

/-- Object-pure: datatype names only under a forward data role, whose filler
is a data range; no `Dm`. -/
def OP : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => ¬ Dn A ∧ A ≠ Dm
  | .not C => OP C
  | .and C E => OP C ∧ OP E
  | .or C E => OP C ∧ OP E
  | .ex R C => (¬ U (rb R) ∧ OP C) ∨ (∃ u, R = .name u ∧ U u ∧ DOnly Dn C)
  | .all R C => (¬ U (rb R) ∧ OP C) ∨ (∃ u, R = .name u ∧ U u ∧ DOnly Dn C)

/-- A datatype clause. -/
def DOnlyAx : Axiom CN RN → Prop
  | .sub C E => DOnly Dn C ∧ DOnly Dn E
  | .rsub _ _ => False

/-- Every class axiom is object-pure or a datatype clause. -/
def AxCl : Axiom CN RN → Prop
  | .sub C E => (OP Dm U Dn C ∧ OP Dm U Dn E) ∨ (DOnly Dn C ∧ DOnly Dn E)
  | .rsub _ _ => True

/-- The point with no label. -/
def pt0 : DInterp CN RN Unit := ⟨fun _ _ => False, fun _ _ _ => False⟩

/-- **The unsorted TBox source with forced data.** -/
structure TBoxR (Neg : CN → Prop) (DT : List (Axiom CN RN)) (s : SrcX CN RN Ind) : Prop where
  shape : ShapeOK Dm U Dn Neg s
  cls : ∀ ax ∈ s.src.base.O, AxCl Dm U Dn ax
  xno : ∀ ax ∈ s.src.base.X, XNo Dm ax
  dt : ∀ ax ∈ DT, ax ∈ s.src.base.O ∧ DOnlyAx Dn ax
  dtc : ∀ ax ∈ s.src.base.O, DOnlyAx Dn ax → ax ∈ DT
  dt0 : ∀ ax ∈ DT, PtHolds (fun _ => False) ax
  dm : ¬ Dn Dm
  cas : s.src.base.Ab.cas = []
  ras : s.src.base.Ab.ras = []
  S : s.src.base.S = []
  negs : s.src.base.negs = []
  diffs : s.src.base.diffs = []
  sames : s.src.sames = []

end Defs

/-! ## Labels at a point -/

theorem gext_dOnly_pt {D : Type} (M : DInterp CN RN D) (d : D) {Dn : CN → Prop} (L : CN → Prop)
    (hL : ∀ A, Dn A → (M.conc A d ↔ L A)) :
    ∀ C : GConcept CN RN, DOnly Dn C →
      (gext M C d ↔ gext (⟨fun A _ => L A, fun _ _ _ => False⟩ : DInterp CN RN Unit) C ()) := by
  intro C
  induction C with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom A => intro h; exact hL A h
  | not C ih => intro h; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

/-- Concepts in NNF built from datatype names: data ranges. -/
theorem ext_dpol_pt {D D' : Type} (M : DInterp CN RN D) (M' : DInterp CN RN D') (d : D) (d' : D')
    {Dn Neg : CN → Prop} (hL : ∀ A, Dn A → (M.conc A d ↔ M'.conc A d')) :
    ∀ (C : Concept CN RN) (p : Bool), DPolC Dn Neg p C → (ext M C d ↔ ext M' C d') := by
  intro C
  induction C with
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | atom A => intro _ h; exact hL A h.1
  | natom A => intro _ h; simp only [ext]; rw [hL A h.1]
  | and C E ih1 ih2 => intro p h; simp only [ext]; rw [ih1 p h.1, ih2 p h.2]
  | or C E ih1 ih2 => intro p h; simp only [ext]; rw [ih1 p h.1, ih2 p h.2]
  | ex R C _ => intro _ h; exact h.elim
  | all R C _ => intro _ h; exact h.elim

/-! ## A real model gives a model of the unsorted source: copies -/

section Copy

variable {Obj : Type} {U : RN → Prop} {Dn : CN → Prop} {dtI : CN → V → Prop}

/-- Every value a copy of the object `e0`, inside its own copy of the object part. -/
def copyI (U : RN → Prop) (Dn : CN → Prop) (R : DInterp CN RN (Obj ⊕ V)) (e0 : Obj) :
    DInterp CN RN (Obj × Option V) :=
  ⟨fun A p => (Dn A ∧ p.1 = e0 ∧ ∃ v, p.2 = some v ∧ R.conc A (.inr v)) ∨
      (¬ Dn A ∧ R.conc A (.inl p.1)),
   fun r p q => (¬ U r ∧ p.2 = q.2 ∧ R.role r (.inl p.1) (.inl q.1)) ∨
      (U r ∧ q.1 = e0 ∧ ∃ v, q.2 = some v ∧ R.role r (.inl p.1) (.inr v))⟩

variable {R : DInterp CN RN (Obj ⊕ V)} {e0 : Obj}

theorem copy_conc_dn {A : CN} (hA : Dn A) (v : V) :
    (copyI U Dn R e0).conc A (e0, some v) ↔ R.conc A (.inr v) := by
  constructor
  · rintro (⟨-, -, w, hw, h⟩ | ⟨h, -⟩)
    · cases hw; exact h
    · exact (h hA).elim
  · intro h; exact Or.inl ⟨hA, rfl, v, rfl, h⟩

theorem copy_conc_ob {A : CN} (hA : ¬ Dn A) (p : Obj × Option V) :
    (copyI U Dn R e0).conc A p ↔ R.conc A (.inl p.1) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact (hA h).elim
    · exact h
  · intro h; exact Or.inr ⟨hA, h⟩

theorem copy_dOnly (C : GConcept CN RN) (hC : DOnly Dn C) (v : V) :
    gext (copyI U Dn R e0) C (e0, some v) ↔ gext R C (.inr v) := by
  induction C with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | atom A => exact copy_conc_dn (U := U) (R := R) (e0 := e0) (Dn := Dn) hC v
  | not C ih => simp only [gext]; rw [ih hC]
  | and C E ih1 ih2 => simp only [gext]; rw [ih1 hC.1, ih2 hC.2]
  | or C E ih1 ih2 => simp only [gext]; rw [ih1 hC.1, ih2 hC.2]
  | ex R C _ => exact hC.elim
  | all R C _ => exact hC.elim

/-- Object roles of the copy stay inside one copy. -/
theorem copy_evalR_ob (hR : RealI U Dn dtI R) {S : Role RN} (hS : ¬ U (rb S)) (p : Obj × Option V)
    (q : Obj × Option V) :
    evalR (copyI U Dn R e0) S p q ↔ p.2 = q.2 ∧ evalR R S (.inl p.1) (.inl q.1) := by
  cases S with
  | name r =>
    show (_ ∨ _) ↔ _
    constructor
    · rintro (⟨-, h1, h2⟩ | ⟨hU, -⟩)
      · exact ⟨h1, h2⟩
      · exact (hS hU).elim
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨hS, h1, h2⟩
  | inv r =>
    show (_ ∨ _) ↔ _
    constructor
    · rintro (⟨-, h1, h2⟩ | ⟨hU, -⟩)
      · exact ⟨h1.symm, h2⟩
      · exact (hS hU).elim
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨hS, h1.symm, h2⟩

/-- An object role of a real model joins objects. -/
theorem real_ob (hR : RealI U Dn dtI R) {S : Role RN} (hS : ¬ U (rb S)) {d e : Obj ⊕ V}
    (h : evalR R S d e) : ∃ x y, d = .inl x ∧ e = .inl y := by
  cases S with
  | name r => exact (hR.2.2 r d e h).1 hS
  | inv r =>
    obtain ⟨y, x, h1, h2⟩ := (hR.2.2 r e d h).1 hS
    exact ⟨x, y, h2, h1⟩

theorem copy_op (hR : RealI U Dn dtI R) {Dm : CN} :
    ∀ C : GConcept CN RN, OP Dm U Dn C → ∀ p : Obj × Option V,
      (gext (copyI U Dn R e0) C p ↔ gext R C (.inl p.1)) := by
  intro C
  induction C with
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | atom A => intro h p; exact copy_conc_ob h.1 p
  | not C ih => intro h p; simp only [gext]; rw [ih h p]
  | and C E ih1 ih2 => intro h p; simp only [gext]; rw [ih1 h.1 p, ih2 h.2 p]
  | or C E ih1 ih2 => intro h p; simp only [gext]; rw [ih1 h.1 p, ih2 h.2 p]
  | ex S C ih =>
    intro h p
    simp only [gext]
    rcases h with ⟨hS, hC⟩ | ⟨u, rfl, hU, hC⟩
    · constructor
      · rintro ⟨q, hq, hc⟩
        exact ⟨.inl q.1, ((copy_evalR_ob hR hS p q).1 hq).2, (ih hC q).1 hc⟩
      · rintro ⟨e, he, hc⟩
        obtain ⟨x, y, hx, rfl⟩ := real_ob hR hS he
        cases hx
        exact ⟨(y, p.2), (copy_evalR_ob hR hS p _).2 ⟨rfl, he⟩, (ih hC (y, p.2)).2 hc⟩
    · constructor
      · rintro ⟨q, hq, hc⟩
        rcases hq with ⟨hU', -⟩ | ⟨-, hq1, v, hq2, hv⟩
        · exact (hU' hU).elim
        · obtain ⟨q1, q2⟩ := q
          simp only at hq1 hq2
          subst hq1 hq2
          exact ⟨.inr v, hv, (copy_dOnly C hC v).1 hc⟩
      · rintro ⟨e, he, hc⟩
        obtain ⟨x, v, hx, rfl⟩ := (hR.2.2 u _ e he).2 hU
        cases hx
        exact ⟨(e0, some v), Or.inr ⟨hU, rfl, v, rfl, he⟩, (copy_dOnly C hC v).2 hc⟩
  | all S C ih =>
    intro h p
    simp only [gext]
    rcases h with ⟨hS, hC⟩ | ⟨u, rfl, hU, hC⟩
    · constructor
      · intro hA e he
        obtain ⟨x, y, hx, rfl⟩ := real_ob hR hS he
        cases hx
        exact (ih hC (y, p.2)).1 (hA _ ((copy_evalR_ob hR hS p _).2 ⟨rfl, he⟩))
      · intro hA q hq
        exact (ih hC q).2 (hA _ ((copy_evalR_ob hR hS p q).1 hq).2)
    · constructor
      · intro hA e he
        obtain ⟨x, v, hx, rfl⟩ := (hR.2.2 u _ e he).2 hU
        cases hx
        exact (copy_dOnly C hC v).1 (hA _ (Or.inr ⟨hU, rfl, v, rfl, he⟩))
      · intro hA q hq
        rcases hq with ⟨hU', -⟩ | ⟨-, hq1, v, hq2, hv⟩
        · exact (hU' hU).elim
        · obtain ⟨q1, q2⟩ := q
          simp only at hq1 hq2
          subst hq1 hq2
          exact (copy_dOnly C hC v).2 (hA _ hv)

/-- NNF concepts without data, at every point. -/
theorem copy_cfree (hR : RealI U Dn dtI R) :
    ∀ C : Concept CN RN, CFree U Dn C → ∀ p : Obj × Option V,
      (ext (copyI U Dn R e0) C p ↔ ext R C (.inl p.1)) := by
  intro C
  induction C with
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | atom A => intro h p; exact copy_conc_ob h p
  | natom A => intro h p; simp only [ext]; rw [copy_conc_ob h p]
  | and C E ih1 ih2 => intro h p; simp only [ext]; rw [ih1 h.1 p, ih2 h.2 p]
  | or C E ih1 ih2 => intro h p; simp only [ext]; rw [ih1 h.1 p, ih2 h.2 p]
  | ex S C ih =>
    intro h p
    simp only [ext]
    constructor
    · rintro ⟨q, hq, hc⟩
      exact ⟨.inl q.1, ((copy_evalR_ob hR h.1 p q).1 hq).2, (ih h.2 q).1 hc⟩
    · rintro ⟨e, he, hc⟩
      obtain ⟨x, y, hx, rfl⟩ := real_ob hR h.1 he
      cases hx
      exact ⟨(y, p.2), (copy_evalR_ob hR h.1 p _).2 ⟨rfl, he⟩, (ih h.2 (y, p.2)).2 hc⟩
  | all S C ih =>
    intro h p
    simp only [ext]
    constructor
    · intro hA e he
      obtain ⟨x, y, hx, rfl⟩ := real_ob hR h.1 he
      cases hx
      exact (ih h.2 (y, p.2)).1 (hA _ ((copy_evalR_ob hR h.1 p _).2 ⟨rfl, he⟩))
    · intro hA q hq
      exact (ih h.2 q).2 (hA _ ((copy_evalR_ob hR h.1 p q).1 hq).2)

theorem copy_dpol {Neg : CN → Prop} (C : Concept CN RN) (pol : Bool) (hC : DPolC Dn Neg pol C) (v : V) :
    ext (copyI U Dn R e0) C (e0, some v) ↔ ext R C (.inr v) :=
  ext_dpol_pt _ _ _ _ (fun A hA => copy_conc_dn hA v) C pol hC

/-- Counting along an object role. -/
theorem copy_als_ob (hR : RealI U Dn dtI R) {n : ℕ} {S : Role RN} {C : Concept CN RN}
    (hS : ¬ U (rb S)) (hC : CFree U Dn C) (p : Obj × Option V) :
    ALS (copyI U Dn R e0) n S C p ↔ ALS R n S C (.inl p.1) := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => .inl (f i).1, fun i j hij => hf ?_, fun i =>
      ⟨((copy_evalR_ob hR hS p (f i)).1 (h i).1).2, (copy_cfree hR C hC (f i)).1 (h i).2⟩⟩
    have h1 := ((copy_evalR_ob hR hS p (f i)).1 (h i).1).1
    have h2 := ((copy_evalR_ob hR hS p (f j)).1 (h j).1).1
    exact Prod.ext (Sum.inl.inj hij) (h1.symm.trans h2)
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ y, f i = .inl y := fun i => by
      obtain ⟨x, y, -, hy⟩ := real_ob hR hS (h i).1
      exact ⟨y, hy⟩
    choose g hg using this
    refine ⟨fun i => (g i, p.2), fun i j hij => hf ?_, fun i => ⟨?_, ?_⟩⟩
    · have h1 : g i = g j := (Prod.ext_iff.1 hij).1
      rw [hg i, hg j, h1]
    · exact (copy_evalR_ob hR hS p _).2 ⟨rfl, hg i ▸ (h i).1⟩
    · exact (copy_cfree hR C hC _).2 (hg i ▸ (h i).2)

/-- Counting along a data role. -/
theorem copy_als_dat (hR : RealI U Dn dtI R) {Neg : CN → Prop} {n : ℕ} {u : RN} {C : Concept CN RN}
    {pol : Bool} (hU : U u) (hC : DPolC Dn Neg pol C) (p : Obj × Option V) :
    ALS (copyI U Dn R e0) n (.name u) C p ↔ ALS R n (.name u) C (.inl p.1) := by
  have key : ∀ q, (copyI U Dn R e0).role u p q ↔
      ∃ v, q = (e0, some v) ∧ R.role u (.inl p.1) (.inr v) := by
    intro q
    constructor
    · rintro (⟨hU', -⟩ | ⟨-, hq1, v, hq2, hv⟩)
      · exact (hU' hU).elim
      · obtain ⟨q1, q2⟩ := q
        simp only at hq1 hq2
        subst hq1 hq2
        exact ⟨v, rfl, hv⟩
    · rintro ⟨v, rfl, hv⟩; exact Or.inr ⟨hU, rfl, v, rfl, hv⟩
  constructor
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ v, f i = (e0, some v) ∧ R.role u (.inl p.1) (.inr v) := fun i => (key _).1 (h i).1
    choose g hg using this
    refine ⟨fun i => .inr (g i), fun i j hij => hf ?_, fun i => ⟨(hg i).2, ?_⟩⟩
    · rw [(hg i).1, (hg j).1, Sum.inr.inj hij]
    · have hc := (h i).2
      rw [(hg i).1] at hc
      exact (copy_dpol C pol hC (g i)).1 hc
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ v, f i = .inr v := fun i => by
      obtain ⟨x, v, -, hv⟩ := (hR.2.2 u _ _ (h i).1).2 hU
      exact ⟨v, hv⟩
    choose g hg using this
    refine ⟨fun i => (e0, some (g i)), fun i j hij => hf ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [hg i, hg j, Option.some.inj (Prod.ext_iff.1 hij).2]
    · exact (key _).2 ⟨g i, rfl, hg i ▸ (h i).1⟩
    · exact (copy_dpol C pol hC (g i)).2 (hg i ▸ (h i).2)

/-- The role symbols of the copy. -/
theorem copy_sk_ob (hR : RealI U Dn dtI R) {q : RSym RN} (hq : ¬ U (rbS q)) (p p' : Obj × Option V) :
    (rI (copyI U Dn R e0)).role q p p' ↔ p.2 = p'.2 ∧ (rI R).role q (.inl p.1) (.inl p'.1) := by
  cases q with
  | inl r => exact copy_evalR_ob hR (S := .name r) hq p p'
  | inr r => exact copy_evalR_ob hR (S := .inv r) hq p p'

end Copy

/-! ## A model of the unsorted source gives a real model: the split -/

section Split

variable {D : Type} {Dm : CN} {U : RN → Prop} {Dn : CN → Prop}

/-- Objects on the left, every element again as a data node on the right. -/
def splitI (Dm : CN) (U : RN → Prop) (Dn : CN → Prop) (M : DInterp CN RN D) : DInterp CN RN (D ⊕ D) :=
  ⟨fun A e => match e with
    | .inl x => ¬ Dn A ∧ A ≠ Dm ∧ M.conc A x
    | .inr y => (Dn A ∧ M.conc A y) ∨ A = Dm,
   fun r d e => match d, e with
    | .inl x, .inl y => ¬ U r ∧ M.role r x y
    | .inl x, .inr y => U r ∧ M.role r x y
    | _, _ => False⟩

variable {M : DInterp CN RN D}

theorem split_msorts (hdm : ¬ Dn Dm) : MSorts Dm U Dn (splitI Dm U Dn M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr d e h
    rcases d with x | y <;> rcases e with x' | y'
    · exact ⟨fun h' => h'.2.1 rfl, fun h' => h'.2.1 rfl⟩
    · exact (hr h.1).elim
    · exact h.elim
    · exact h.elim
  · intro r d e h
    rcases d with x | y <;> rcases e with x' | y'
    · exact fun h' => h'.2.1 rfl
    · exact fun h' => h'.2.1 rfl
    · exact h.elim
    · exact h.elim
  · intro r hU d e h
    rcases d with x | y <;> rcases e with x' | y'
    · exact (h.1 hU).elim
    · exact Or.inr rfl
    · exact h.elim
    · exact h.elim
  · intro N d hN h
    rcases d with x | y
    · exact (h.1 hN).elim
    · exact Or.inr rfl

theorem split_obj (x : ObjD Dm (splitI Dm U Dn M)) : ∃ x', x.1 = .inl x' := by
  obtain ⟨e, he⟩ := x
  rcases e with x' | y
  · exact ⟨x', rfl⟩
  · exact (he (Or.inr rfl)).elim

theorem split_dat (hdm : ¬ Dn Dm) (y : D) :
    ∀ C : GConcept CN RN, DOnly Dn C → (gext (splitI Dm U Dn M) C (.inr y) ↔ gext M C y) := by
  intro C
  induction C with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom A =>
    intro h
    show (Dn A ∧ M.conc A y) ∨ A = Dm ↔ _
    constructor
    · rintro (⟨-, h'⟩ | rfl)
      · exact h'
      · exact (hdm h).elim
    · intro h'; exact Or.inl ⟨h, h'⟩
  | not C ih => intro h; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

theorem split_ob0 (x : D) :
    ∀ C : GConcept CN RN, DOnly Dn C → (gext (splitI Dm U Dn M) C (.inl x) ↔ gext (pt0 (CN := CN) (RN := RN)) C ()) := by
  intro C
  induction C with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom A =>
    intro h
    show ¬ Dn A ∧ A ≠ Dm ∧ M.conc A x ↔ False
    exact ⟨fun h' => h'.1 h, False.elim⟩
  | not C ih => intro h; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

/-- Roles from an object of the split. -/
theorem split_evalR_ob {S : Role RN} (hS : ¬ U (rb S)) (x : D) (e : D ⊕ D) :
    evalR (splitI Dm U Dn M) S (.inl x) e ↔ ∃ y, e = .inl y ∧ evalR M S x y := by
  cases S with
  | name r =>
    rcases e with y | y
    · exact ⟨fun h => ⟨y, rfl, h.2⟩, fun ⟨y', hy, h⟩ => by cases hy; exact ⟨hS, h⟩⟩
    · exact ⟨fun h => (hS h.1).elim, fun ⟨y', hy, _⟩ => by cases hy⟩
  | inv r =>
    rcases e with y | y
    · exact ⟨fun h => ⟨y, rfl, h.2⟩, fun ⟨y', hy, h⟩ => by cases hy; exact ⟨hS, h⟩⟩
    · exact ⟨fun h => h.elim, fun ⟨y', hy, _⟩ => by cases hy⟩

theorem split_evalR_dat {u : RN} (hU : U u) (x : D) (e : D ⊕ D) :
    evalR (splitI Dm U Dn M) (.name u) (.inl x) e ↔ ∃ y, e = .inr y ∧ M.role u x y := by
  rcases e with y | y
  · exact ⟨fun h => (h.1 hU).elim, fun ⟨y', hy, _⟩ => by cases hy⟩
  · exact ⟨fun h => ⟨y, rfl, h.2⟩, fun ⟨y', hy, h⟩ => by cases hy; exact ⟨hU, h⟩⟩

theorem split_op (hdm : ¬ Dn Dm) :
    ∀ C : GConcept CN RN, OP Dm U Dn C → ∀ x : D,
      (gext (splitI Dm U Dn M) C (.inl x) ↔ gext M C x) := by
  intro C
  induction C with
  | top => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | atom A =>
    intro h x
    show ¬ Dn A ∧ A ≠ Dm ∧ M.conc A x ↔ _
    exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩
  | not C ih => intro h x; simp only [gext]; rw [ih h x]
  | and C E ih1 ih2 => intro h x; simp only [gext]; rw [ih1 h.1 x, ih2 h.2 x]
  | or C E ih1 ih2 => intro h x; simp only [gext]; rw [ih1 h.1 x, ih2 h.2 x]
  | ex S C ih =>
    intro h x
    simp only [gext]
    rcases h with ⟨hS, hC⟩ | ⟨u, rfl, hU, hC⟩
    · constructor
      · rintro ⟨e, he, hc⟩
        obtain ⟨y, rfl, hy⟩ := (split_evalR_ob hS x e).1 he
        exact ⟨y, hy, (ih hC y).1 hc⟩
      · rintro ⟨y, hy, hc⟩
        exact ⟨.inl y, (split_evalR_ob hS x _).2 ⟨y, rfl, hy⟩, (ih hC y).2 hc⟩
    · constructor
      · rintro ⟨e, he, hc⟩
        obtain ⟨y, rfl, hy⟩ := (split_evalR_dat hU x e).1 he
        exact ⟨y, hy, (split_dat hdm y C hC).1 hc⟩
      · rintro ⟨y, hy, hc⟩
        exact ⟨.inr y, (split_evalR_dat hU x _).2 ⟨y, rfl, hy⟩, (split_dat hdm y C hC).2 hc⟩
  | all S C ih =>
    intro h x
    simp only [gext]
    rcases h with ⟨hS, hC⟩ | ⟨u, rfl, hU, hC⟩
    · constructor
      · intro hA y hy
        exact (ih hC y).1 (hA _ ((split_evalR_ob hS x _).2 ⟨y, rfl, hy⟩))
      · intro hA e he
        obtain ⟨y, rfl, hy⟩ := (split_evalR_ob hS x e).1 he
        exact (ih hC y).2 (hA y hy)
    · constructor
      · intro hA y hy
        exact (split_dat hdm y C hC).1 (hA _ ((split_evalR_dat hU x _).2 ⟨y, rfl, hy⟩))
      · intro hA e he
        obtain ⟨y, rfl, hy⟩ := (split_evalR_dat hU x e).1 he
        exact (split_dat hdm y C hC).2 (hA y hy)

theorem split_cfree :
    ∀ C : Concept CN RN, CFree U Dn C → CNo Dm C → ∀ x : D,
      (ext (splitI Dm U Dn M) C (.inl x) ↔ ext M C x) := by
  intro C
  induction C with
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | atom A =>
    intro h h' x
    show ¬ Dn A ∧ A ≠ Dm ∧ M.conc A x ↔ _
    exact ⟨fun h'' => h''.2.2, fun h'' => ⟨h, h', h''⟩⟩
  | natom A =>
    intro h h' x
    show ¬ (¬ Dn A ∧ A ≠ Dm ∧ M.conc A x) ↔ _
    exact ⟨fun h'' h3 => h'' ⟨h, h', h3⟩, fun h'' h3 => h'' h3.2.2⟩
  | and C E ih1 ih2 => intro h h' x; simp only [ext]; rw [ih1 h.1 h'.1 x, ih2 h.2 h'.2 x]
  | or C E ih1 ih2 => intro h h' x; simp only [ext]; rw [ih1 h.1 h'.1 x, ih2 h.2 h'.2 x]
  | ex S C ih =>
    intro h h' x
    simp only [ext]
    constructor
    · rintro ⟨e, he, hc⟩
      obtain ⟨y, rfl, hy⟩ := (split_evalR_ob h.1 x e).1 he
      exact ⟨y, hy, (ih h.2 h' y).1 hc⟩
    · rintro ⟨y, hy, hc⟩
      exact ⟨.inl y, (split_evalR_ob h.1 x _).2 ⟨y, rfl, hy⟩, (ih h.2 h' y).2 hc⟩
  | all S C ih =>
    intro h h' x
    simp only [ext]
    constructor
    · intro hA y hy
      exact (ih h.2 h' y).1 (hA _ ((split_evalR_ob h.1 x _).2 ⟨y, rfl, hy⟩))
    · intro hA e he
      obtain ⟨y, rfl, hy⟩ := (split_evalR_ob h.1 x e).1 he
      exact (ih h.2 h' y).2 (hA y hy)

theorem split_als_ob {n : ℕ} {S : Role RN} {C : Concept CN RN} (hS : ¬ U (rb S)) (hC : CFree U Dn C)
    (hC' : CNo Dm C) (x : D) : ALS (splitI Dm U Dn M) n S C (.inl x) ↔ ALS M n S C x := by
  constructor
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ y, f i = .inl y ∧ evalR M S x y := fun i => (split_evalR_ob hS x _).1 (h i).1
    choose g hg using this
    refine ⟨g, fun i j hij => hf (by rw [(hg i).1, (hg j).1, hij]), fun i => ⟨(hg i).2, ?_⟩⟩
    have hc := (h i).2
    rw [(hg i).1] at hc
    exact (split_cfree C hC hC' (g i)).1 hc
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => .inl (f i), fun i j hij => hf (Sum.inl.inj hij), fun i =>
      ⟨(split_evalR_ob hS x _).2 ⟨f i, rfl, (h i).1⟩, (split_cfree C hC hC' (f i)).2 (h i).2⟩⟩

theorem split_als_dat (hdm : ¬ Dn Dm) {Neg : CN → Prop} {n : ℕ} {u : RN} {C : Concept CN RN}
    {pol : Bool} (hU : U u) (hC : DPolC Dn Neg pol C) (x : D) :
    ALS (splitI Dm U Dn M) n (.name u) C (.inl x) ↔ ALS M n (.name u) C x := by
  have hy : ∀ y, ext (splitI Dm U Dn M) C (.inr y) ↔ ext M C y := fun y =>
    ext_dpol_pt _ _ _ _ (fun A hA => by
      show (Dn A ∧ M.conc A y) ∨ A = Dm ↔ _
      exact ⟨fun h => h.elim (fun h => h.2) (fun h => (hdm (h ▸ hA)).elim), fun h => Or.inl ⟨hA, h⟩⟩)
      C pol hC
  constructor
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ y, f i = .inr y ∧ M.role u x y := fun i => (split_evalR_dat hU x _).1 (h i).1
    choose g hg using this
    refine ⟨g, fun i j hij => hf (by rw [(hg i).1, (hg j).1, hij]), fun i => ⟨(hg i).2, ?_⟩⟩
    have hc := (h i).2
    rw [(hg i).1] at hc
    exact (hy (g i)).1 hc
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => .inr (f i), fun i j hij => hf (Sum.inr.inj hij), fun i =>
      ⟨(split_evalR_dat hU x _).2 ⟨f i, rfl, (h i).1⟩, (hy (f i)).2 (h i).2⟩⟩

end Split

theorem dOnly_roleFree {Dn : CN → Prop} : ∀ C : GConcept CN RN, DOnly Dn C → RoleFree C := by
  intro C
  induction C with
  | top => intro _; trivial
  | bot => intro _; trivial
  | atom A => intro _; trivial
  | not C ih => intro h; exact ih h
  | and C E ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or C E ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

section SplitRoles

variable {D : Type} {Dm : CN} {U : RN → Prop} {Dn : CN → Prop} {M : DInterp CN RN D}

theorem split_sk_ob {q : RSym RN} (hq : ¬ U (rbS q)) (d e : D ⊕ D) :
    (rI (splitI Dm U Dn M)).role q d e ↔ ∃ x y, d = .inl x ∧ e = .inl y ∧ (rI M).role q x y := by
  cases q with
  | inl r =>
    rcases d with x | x <;> rcases e with y | y
    · exact ⟨fun h => ⟨x, y, rfl, rfl, h.2⟩, fun ⟨_, _, h1, h2, h⟩ => by cases h1; cases h2; exact ⟨hq, h⟩⟩
    · exact ⟨fun h => (hq h.1).elim, fun ⟨_, _, _, h2, _⟩ => by cases h2⟩
    · exact ⟨fun h => h.elim, fun ⟨_, _, h1, _, _⟩ => by cases h1⟩
    · exact ⟨fun h => h.elim, fun ⟨_, _, h1, _, _⟩ => by cases h1⟩
  | inr r =>
    rcases d with x | x <;> rcases e with y | y
    · exact ⟨fun h => ⟨x, y, rfl, rfl, h.2⟩, fun ⟨_, _, h1, h2, h⟩ => by cases h1; cases h2; exact ⟨hq, h⟩⟩
    · exact ⟨fun h => h.elim, fun ⟨_, _, _, h2, _⟩ => by cases h2⟩
    · exact ⟨fun h => (hq h.1).elim, fun ⟨_, _, h1, _, _⟩ => by cases h1⟩
    · exact ⟨fun h => h.elim, fun ⟨_, _, h1, _, _⟩ => by cases h1⟩

/-- A role inclusion of the split. -/
theorem split_rb {p : RSym RN × RSym RN} (hp : RbPair U p)
    (hMp : ∀ d e, (rI M).role p.1 d e → (rI M).role p.2 d e) :
    ∀ d e, (rI (splitI Dm U Dn M)).role p.1 d e → (rI (splitI Dm U Dn M)).role p.2 d e := by
  obtain ⟨p1, p2⟩ := p
  rcases hp with ⟨h1, h2⟩ | ⟨a, b, ha, hb, hpe | hpe⟩
  · intro d e h
    obtain ⟨x, y, rfl, rfl, hxy⟩ := (split_sk_ob h1 d e).1 h
    exact (split_sk_ob h2 _ _).2 ⟨x, y, rfl, rfl, hMp x y hxy⟩
  · cases hpe
    intro d e h
    rcases d with x | x <;> rcases e with y | y
    · exact (h.1 ha).elim
    · exact ⟨hb, hMp x y h.2⟩
    · exact h.elim
    · exact h.elim
  · cases hpe
    intro d e h
    rcases d with x | x <;> rcases e with y | y
    · exact (h.1 ha).elim
    · exact h.elim
    · exact ⟨hb, hMp x y h.2⟩
    · exact h.elim

end SplitRoles

/-! ## The two model constructions and the answers -/

section Answers

variable {Dm : CN} {U : RN → Prop} {Dn Neg : CN → Prop} {dtI : CN → V → Prop} (nom : Ind → CN)
  {DT : List (Axiom CN RN)} {s : SrcX CN RN Ind}

/-- **A real model gives a model of the unsorted source** (every value a copy of `e0`). -/
theorem fmodelX_copy (h : TBoxR Dm U Dn Neg DT s) (hds : DtSound Dn dtI DT) {Obj : Type}
    {R : DInterp CN RN (Obj ⊕ V)} {ind : Ind → Obj} (hR : RealI U Dn dtI R)
    (hm : FModelR nom R ind s) (e0 : Obj) :
    FModelX nom (copyI U Dn R e0) (fun _ => (e0, none)) s := by
  obtain ⟨hO, hX, hRb, -, -, -, -, -, -, -⟩ := hm
  obtain ⟨hsO, hsX, hsRb, hsch, -, -, hss⟩ := h.shape
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, fun t ht => by simp at ht⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro ax hax
    have hO1 := hO ax hax
    have hsh := hsO ax hax
    cases ax with
    | sub C E =>
      intro p hC
      rcases h.cls _ hax with ⟨hOC, hOE⟩ | ⟨hDC, hDE⟩
      · exact (copy_op hR E hOE p).2 (hO1 p.1 ((copy_op hR C hOC p).1 hC))
      · have hdt := h.dtc _ hax ⟨hDC, hDE⟩
        by_cases hp : ∃ v, p = (e0, some v)
        · obtain ⟨v, rfl⟩ := hp
          have hL : ∀ A, Dn A → (R.conc A (.inr v) ↔ (fun N => Dn N ∧ dtI N v) A) :=
            fun A _ => hR.2.1 A v
          have hC' := (gext_dOnly_pt R (.inr v) _ hL C hDC).1 ((copy_dOnly C hDC v).1 hC)
          exact (copy_dOnly E hDE v).2 ((gext_dOnly_pt R (.inr v) _ hL E hDE).2 (hds _ hdt v hC'))
        · have hL : ∀ A, Dn A → ((copyI U Dn R e0).conc A p ↔ (fun _ => False) A) := by
            intro A hA
            refine ⟨?_, False.elim⟩
            rintro (⟨-, h1, v, h2, -⟩ | ⟨h', -⟩)
            · exact hp ⟨v, Prod.ext h1 h2⟩
            · exact h' hA
          exact (gext_dOnly_pt _ p _ hL E hDE).2 (h.dt0 _ hdt ((gext_dOnly_pt _ p _ hL C hDC).1 hC))
    | rsub P Q =>
      intro p q hP
      have hPq := (copy_evalR_ob hR hsh.1 p q).1 hP
      exact (copy_evalR_ob hR hsh.2 p q).2 ⟨hPq.1, hO1 _ _ hPq.2⟩
  · intro ax hax
    have hx := hX ax hax
    have hxr := hsX ax hax
    cases ax with
    | atLeast n A r C =>
      intro p hA
      have hs := hx p.1 ((copy_cfree hR A hxr.1 p).1 hA)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, -, hF⟩
      · exact (copy_als_ob hR hr hC p).2 hs
      · exact (copy_als_dat hR hU hF p).2 hs
    | atMost n A r C =>
      intro p hA hc
      refine hx p.1 ((copy_cfree hR A hxr.1 p).1 hA) ?_
      rcases hxr.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · exact (copy_als_ob hR hr hC p).1 hc
      · exact (copy_als_dat hR hU hF p).1 hc
    | atLeastRec n r C A =>
      intro p hc
      refine (copy_cfree hR A hxr.1 p).2 (hx p.1 ?_)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · exact (copy_als_ob hR hr hC p).1 hc
      · exact (copy_als_dat hR hU hF p).1 hc
    | func r =>
      intro p q1 q2 h1 h2
      rcases hxr with hr | ⟨u, rfl, hU⟩
      · have c1 := (copy_evalR_ob hR hr p q1).1 h1
        have c2 := (copy_evalR_ob hR hr p q2).1 h2
        exact Prod.ext (Sum.inl.inj (hx p.1 _ _ c1.2 c2.2)) (c1.1.symm.trans c2.1)
      · rcases h1 with ⟨hU', -⟩ | ⟨-, e1, v1, f1, hv1⟩
        · exact (hU' hU).elim
        rcases h2 with ⟨hU', -⟩ | ⟨-, e2, v2, f2, hv2⟩
        · exact (hU' hU).elim
        have hv := Sum.inr.inj (hx p.1 _ _ hv1 hv2)
        exact Prod.ext (e1.trans e2.symm) (by rw [f1, f2, hv])
  · intro p hp d e hd
    have hMp := hRb.1 p hp
    obtain ⟨p1, p2⟩ := p
    rcases hsRb _ hp with ⟨h1, h2⟩ | ⟨a, b, ha, hb, hpe | hpe⟩
    · have c := (copy_sk_ob hR h1 d e).1 hd
      exact (copy_sk_ob hR h2 d e).2 ⟨c.1, hMp _ _ c.2⟩
    · cases hpe
      rcases hd with ⟨hU', -⟩ | ⟨-, e1, v, f1, hv⟩
      · exact (hU' ha).elim
      · exact Or.inr ⟨hb, e1, v, f1, hMp _ _ hv⟩
    · cases hpe
      rcases hd with ⟨hU', -⟩ | ⟨-, e1, v, f1, hv⟩
      · exact (hU' ha).elim
      · exact Or.inr ⟨hb, e1, v, f1, hMp _ _ hv⟩
  · intro p hp d m e h1 h2
    obtain ⟨u1, u2, u3⟩ := hsch p hp
    have c1 := (copy_sk_ob hR u1 d m).1 h1
    have c2 := (copy_sk_ob hR u2 m e).1 h2
    exact (copy_sk_ob hR u3 d e).2 ⟨c1.1.trans c2.1, hRb.2 p hp _ _ _ c1.2 c2.2⟩
  · intro p hp; rw [h.cas] at hp; simp at hp
  · intro p hp; rw [h.ras] at hp; simp at hp
  · intro o ho; rw [h.S] at ho; simp at ho
  · intro p hp; rw [h.negs] at hp; simp at hp
  · intro p hp; rw [h.diffs] at hp; simp at hp
  · exact fun p _ => rfl
  · intro x hx; rw [hss] at hx; simp at hx

/-- The values of the split's data nodes. -/
theorem realizes_split (h : TBoxR Dm U Dn Neg DT s) (hre : Realize Dn Neg dtI DT) {D : Type}
    {M : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom M ind s) :
    ∃ val : DatD Dm (splitI Dm U Dn M) → V, Realizes Dn Neg dtI (splitI Dm U Dn M) val := by
  have hD := hm.1.1.1.1.1.1
  have : ∀ d : DatD Dm (splitI Dm U Dn M), ∃ v, (∀ N, Dn N → (splitI Dm U Dn M).conc N d.1 → dtI N v) ∧
      ∀ N, Neg N → dtI N v → (splitI Dm U Dn M).conc N d.1 := by
    intro d
    obtain ⟨e, he⟩ := d
    rcases e with x | y
    · exact (he.2.1 rfl).elim
    apply hre (fun N => (splitI Dm U Dn M).conc N (.inr y))
    intro ax hax
    obtain ⟨hax0, hdo⟩ := h.dt ax hax
    cases ax with
    | sub C E =>
      intro hC
      have hC1 := (gext_ptM _ _ C (dOnly_roleFree C hdo.1)).2 hC
      have hE := hD _ hax0 y ((split_dat h.dm y C hdo.1).1 hC1)
      exact (gext_ptM _ _ E (dOnly_roleFree E hdo.2)).1 ((split_dat h.dm y E hdo.2).2 hE)
    | rsub P Q => exact hdo.elim
  choose val hval using this
  exact ⟨val, fun d => hval d⟩

/-- **A model of the unsorted source gives a real model** (objects on the
left, each element again as a data node, the data nodes replaced by values). -/
theorem fmodelR_split (h : TBoxR Dm U Dn Neg DT s) {D : Type} {M : DInterp CN RN D} {ind : Ind → D}
    (hm : FModelX nom M ind s) {val : DatD Dm (splitI Dm U Dn M) → V}
    (hv : Realizes Dn Neg dtI (splitI Dm U Dn M) val) (ind' : Ind → ObjD Dm (splitI Dm U Dn M)) :
    FModelR nom (realR dtI (splitI Dm U Dn M) Dm U Dn val) ind' s := by
  have hM : MSorts Dm U Dn (splitI Dm U Dn M) := split_msorts h.dm
  obtain ⟨hsO, hsX, hsRb, hsch, -, -, hss⟩ := h.shape
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, -, -, -⟩, -, -, -⟩, -⟩, -⟩ := hm
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hss⟩
  · intro ax hax
    have hsh := hsO ax hax
    have hD1 := hD ax hax
    cases ax with
    | sub C E =>
      intro x hC
      obtain ⟨x', hx'⟩ := split_obj x
      have hCM := (obj_mono dtI hM hv C false hsh.1 x).2 rfl hC
      rw [hx'] at hCM
      have hE : gext (splitI Dm U Dn M) E (.inl x') := by
        rcases h.cls _ hax with ⟨hOC, hOE⟩ | ⟨hDC, hDE⟩
        · exact (split_op h.dm E hOE x').2 (hD1 x' ((split_op h.dm C hOC x').1 hCM))
        · have hdt := h.dtc _ hax ⟨hDC, hDE⟩
          exact (split_ob0 x' E hDE).2 (h.dt0 _ hdt ((split_ob0 x' C hDC).1 hCM))
      refine (obj_mono dtI hM hv E true hsh.2 x).1 rfl ?_
      rw [hx']; exact hE
    | rsub P Q =>
      intro d e hPe
      obtain ⟨x, y, rfl, rfl, hxy⟩ := evalR_ob_any dtI hsh.1 hPe
      obtain ⟨x', hx'⟩ := split_obj x
      obtain ⟨y', hy'⟩ := split_obj y
      rw [hx', hy'] at hxy
      obtain ⟨z, hz, hz'⟩ := (split_evalR_ob hsh.1 x' _).1 hxy
      cases hz
      refine (evalR_ob dtI (hM := hM) hsh.2 x _).2 ⟨y, rfl, ?_⟩
      rw [hx', hy']
      exact (split_evalR_ob hsh.2 x' _).2 ⟨_, rfl, hD1 _ _ hz'⟩
  · intro ax hax
    have hx := hX ax hax
    have hxr := hsX ax hax
    have hno := h.xno ax hax
    cases ax with
    | atLeast n A r C =>
      intro x hA
      obtain ⟨x', hx'⟩ := split_obj x
      have hA1 := (ext_real dtI hM A hxr.1 x).1 hA
      rw [hx'] at hA1
      have hs := hx x' ((split_cfree A hxr.1 hno.1 x').1 hA1)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hn, hF⟩
      · refine (als_real dtI hM hr hC x).2 ?_
        rw [hx']; exact (split_als_ob hr hC hno.2 x').2 hs
      · refine als_dat_up dtI hM hv hU hn hF x ?_
        rw [hx']; exact (split_als_dat h.dm hU hF x').2 hs
    | atMost n A r C =>
      intro x hA hc'
      obtain ⟨x', hx'⟩ := split_obj x
      have hA1 := (ext_real dtI hM A hxr.1 x).1 hA
      rw [hx'] at hA1
      refine hx x' ((split_cfree A hxr.1 hno.1 x').1 hA1) ?_
      rcases hxr.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · have := (als_real dtI hM hr hC x).1 hc'
        rw [hx'] at this
        exact (split_als_ob hr hC hno.2 x').1 this
      · have := als_dat_down dtI hv hU hF x hc'
        rw [hx'] at this
        exact (split_als_dat h.dm hU hF x').1 this
    | atLeastRec n r C A =>
      intro x hc'
      obtain ⟨x', hx'⟩ := split_obj x
      refine (ext_real dtI hM A hxr.1 x).2 ?_
      rw [hx']
      refine (split_cfree A hxr.1 hno.1 x').2 (hx x' ?_)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · have := (als_real dtI hM hr hC x).1 hc'
        rw [hx'] at this
        exact (split_als_ob hr hC hno.2 x').1 this
      · have := als_dat_down dtI hv hU hF x hc'
        rw [hx'] at this
        exact (split_als_dat h.dm hU hF x').1 this
    | func r =>
      intro x e₁ e₂ h₁ h₂
      obtain ⟨x', hx'⟩ := split_obj x
      rcases hxr with hr | ⟨u, rfl, hU⟩
      · obtain ⟨y₁, rfl, hy₁⟩ := (evalR_ob dtI (hM := hM) hr x e₁).1 h₁
        obtain ⟨y₂, rfl, hy₂⟩ := (evalR_ob dtI (hM := hM) hr x e₂).1 h₂
        rw [hx'] at hy₁ hy₂
        obtain ⟨z₁, hz₁, hr₁⟩ := (split_evalR_ob hr x' _).1 hy₁
        obtain ⟨z₂, hz₂, hr₂⟩ := (split_evalR_ob hr x' _).1 hy₂
        have := hx x' z₁ z₂ hr₁ hr₂
        exact congrArg Sum.inl (Subtype.ext (by rw [hz₁, hz₂, this]))
      · rcases rR_cases h₁ with ⟨-, -, -, -, hU', -⟩ | ⟨x₁, d₁, hx₁, rfl, -, hr₁⟩
        · exact (hU' hU).elim
        rcases rR_cases h₂ with ⟨-, -, -, -, hU', -⟩ | ⟨x₂, d₂, hx₂, rfl, -, hr₂⟩
        · exact (hU' hU).elim
        cases hx₁; cases hx₂
        rw [hx'] at hr₁ hr₂
        obtain ⟨z₁, hz₁, hm₁⟩ := (split_evalR_dat hU x' _).1 hr₁
        obtain ⟨z₂, hz₂, hm₂⟩ := (split_evalR_dat hU x' _).1 hr₂
        have := hx x' z₁ z₂ hm₁ hm₂
        rw [Subtype.ext (show d₁.1 = d₂.1 by rw [hz₁, hz₂, this])]
  · intro p hp
    exact rbPair_real dtI (hsRb p hp) (split_rb (hsRb p hp) (hR.1 p hp))
  · intro p hp d m e h1 h2
    obtain ⟨u1, u2, u3⟩ := hsch p hp
    obtain ⟨x, y, rfl, rfl, hxy⟩ := sk_ob dtI u1 h1
    obtain ⟨y', z, hy, rfl, hyz⟩ := sk_ob dtI u2 h2
    cases hy
    obtain ⟨a, b, ha, hb, hab⟩ := (split_sk_ob u1 _ _).1 hxy
    obtain ⟨b', c, hb', hc, hbc⟩ := (split_sk_ob u2 _ _).1 hyz
    rw [hb] at hb'; cases hb'
    refine sk_ob' dtI u3 ?_
    rw [ha, hc]
    exact (split_sk_ob u3 _ _).2 ⟨a, c, rfl, rfl, hR.2 p hp a b c hab hbc⟩
  · intro p hp; rw [h.cas] at hp; simp at hp
  · intro p hp; rw [h.ras] at hp; simp at hp
  · intro o ho; rw [h.S] at ho; simp at ho
  · intro p hp; rw [h.negs] at hp; simp at hp
  · intro p hp; rw [h.diffs] at hp; simp at hp
  · intro p hp; rw [h.sames] at hp; simp at hp

/-- **Subsumption between object class names**: KM's unsorted source and the
real semantics agree on an input without individuals. -/
theorem fentailsX_tbox_real_iff (h : TBoxR Dm U Dn Neg DT s) (hre : Realize Dn Neg dtI DT)
    (hds : DtSound Dn dtI DT) {A B : CN} (hA : ¬ Dn A) (hAD : A ≠ Dm) (hB : ¬ Dn B) :
    FEntailsX nom s A B ↔ FEntailsR U Dn dtI nom s A B := by
  constructor
  · intro hE Obj R ind hR hm x hx
    have hm' := fmodelX_copy nom h hds hR hm x
    exact (copy_conc_ob hB _).1 (hE _ _ _ hm' (x, none) ((copy_conc_ob hA _).2 hx))
  · intro hE D M ind hm d hd
    obtain ⟨val, hv⟩ := realizes_split nom h hre hm
    let x : ObjD Dm (splitI Dm U Dn M) := ⟨.inl d, fun h' => h'.2.1 rfl⟩
    have hB' := hE _ _ (fun _ => x) (realR_isReal dtI (split_msorts h.dm)) (fmodelR_split nom h hm hv _)
      x (show ¬ Dn A ∧ A ≠ Dm ∧ M.conc A d from ⟨hA, hAD, hd⟩)
    exact (show ¬ Dn B ∧ B ≠ Dm ∧ M.conc B d from hB').2.2

/-- **Consistency.** -/
theorem fconsistentX_tbox_real_iff (h : TBoxR Dm U Dn Neg DT s) (hre : Realize Dn Neg dtI DT)
    (hds : DtSound Dn dtI DT) : FConsistentX nom s ↔ FConsistentR U Dn dtI nom s := by
  constructor
  · rintro ⟨D, M, ind, ⟨d⟩, hm⟩
    obtain ⟨val, hv⟩ := realizes_split nom h hre hm
    let x : ObjD Dm (splitI Dm U Dn M) := ⟨.inl d, fun h' => h'.2.1 rfl⟩
    exact ⟨_, _, fun _ => x, ⟨x⟩, realR_isReal dtI (split_msorts h.dm), fmodelR_split nom h hm hv _⟩
  · rintro ⟨Obj, R, ind, ⟨x⟩, hR, hm⟩
    exact ⟨_, _, _, ⟨(x, none)⟩, fmodelX_copy nom h hds hR hm x⟩

end Answers

/-! ## Non-vacuity: an input without individuals that forces a value -/

namespace NV

abbrev Ud : Bool → Prop := DataRealX.NV.U
abbrev Dnd : Fin 8 → Prop := DataRealX.NV.Dn
abbrev Negd : Fin 8 → Prop := DataRealX.NV.Neg
abbrev dtId : Fin 8 → ℤ ⊕ Unit → Prop := DataRealX.NV.dtI
abbrev DTd : List (Axiom (Fin 8) Bool) := DataRealX.NV.DT

/-- The names of `DataRealX.NV` (`0 = A`, `1 = B`, `2 = C`, `3 = integer`,
`4 = {1}`, `5 = {2}`, `6` unused here, the marker of `ShapeOK`); roles
`false = r`, `true = u` (data); no individuals. The unsorted abstraction:
`∃u.⊤ ⊑ B`, `⊤ ⊑ ∀u.integer`, `∃u.integer ⊑ C`, `A ⊑ ∃u.{1}`,
`⊤ ⊑ ∃r.⊤` (read at the data nodes too), `∃r⁻.⊤ ⊑ B`, the datatype
clauses, and `Functional(u)`. -/
def s : SrcX (Fin 8) Bool Empty :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.all (.name true) (.atom 3)),
      .sub (.ex (.name true) (.atom 3)) (.atom 2), .sub (.atom 0) (.ex (.name true) (.atom 4)),
      .sub .top (.ex (.name false) .top), .sub (.ex (.inv false) .top) (.atom 1),
      .sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot],
    [.func (.name true)], ⟨[], []⟩, ⟨[], []⟩, [], [], []⟩, []⟩, []⟩

abbrev nom : Empty → Fin 8 := fun e => e.elim

theorem nv_tboxR : TBoxR (6 : Fin 8) Ud Dnd Negd DTd s := by
  refine ⟨⟨?_, ?_, fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp,
    fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp, rfl⟩, ?_, ?_, ?_, ?_, ?_, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [DataRealX.Shape, DataRealX.DPol, rb, Dnd, Negd, Ud, DataRealX.NV.Dn, DataRealX.NV.Neg, DataRealX.NV.U]
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax
    exact Or.inr ⟨true, rfl, rfl⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [AxCl, OP, DOnly, rb, Dnd, Ud, DataRealX.NV.Dn, DataRealX.NV.U]
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    subst hax
    trivial
  · intro ax hax
    simp only [DTd, DataRealX.NV.DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s, DOnlyAx, DOnly, Dnd, DataRealX.NV.Dn]
  · intro ax hax hdo
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [DOnlyAx, DOnly, Dnd, DataRealX.NV.Dn, DTd, DataRealX.NV.DT]
  · intro ax hax
    simp only [DTd, DataRealX.NV.DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [PtHolds, gext]

/-- `A ⊑ C` in KM's unsorted source: `A ⊑ ∃u.{1}`, `{1} ⊑ integer`,
`∃u.integer ⊑ C`. -/
theorem nv_entails_km : FEntailsX nom s 0 2 := by
  intro D M ind hm d hA
  have hD := hm.1.1.1.1.1.1
  obtain ⟨e, he, h1⟩ := hD (.sub (.atom 0) (.ex (.name true) (.atom 4))) (by simp [s]) d hA
  have hi := hD (.sub (.atom 4) (.atom 3)) (by simp [s]) e h1
  exact hD (.sub (.ex (.name true) (.atom 3)) (.atom 2)) (by simp [s]) d ⟨e, he, hi⟩

/-- **`A ⊑ C` holds in the real semantics**, read off the unsorted source. -/
theorem nv_entails_real : FEntailsR Ud Dnd dtId nom s 0 2 :=
  (fentailsX_tbox_real_iff nom nv_tboxR DataRealX.NV.nv_realize DataRealX.NV.nv_dtSound (by decide) (by decide) (by decide)).1
    nv_entails_km

/-- The source is consistent in the real semantics (one object with an
`r`-loop), so by `fconsistentX_tbox_real_iff` KM's unsorted source is too. -/
theorem nv_consistent_real : FConsistentR Ud Dnd dtId nom s := by
  refine ⟨Unit, ⟨fun A e => match e with
      | .inl _ => A = 1
      | .inr v => Dnd A ∧ dtId A v,
    fun r d e => r = false ∧ d = .inl () ∧ e = .inl ()⟩, fun e => e.elim, ⟨()⟩, ?_, ?_⟩
  · refine ⟨fun A x hA h => ?_, fun A v => Iff.rfl, fun r d e h => ?_⟩
    · simp only at h; subst h; exact absurd hA (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨(), (), rfl, rfl⟩, fun h => absurd h (by decide)⟩
  · refine ⟨?_, ?_, ⟨fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp⟩,
      fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp, fun o => o.elim,
      fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp, fun p hp => by simp [s] at hp, rfl⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [gext, evalR]
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      subst hax
      intro x e₁ e₂ h₁ _
      exact absurd h₁.1 (by decide)

theorem nv_consistent_km : FConsistentX nom s :=
  (fconsistentX_tbox_real_iff nom nv_tboxR DataRealX.NV.nv_realize DataRealX.NV.nv_dtSound).2 nv_consistent_real

end NV

end ContextCalculus.CBAlg.DataTBoxX
