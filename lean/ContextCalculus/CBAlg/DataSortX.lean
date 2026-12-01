import ContextCalculus.CBAlg.DataInertX

/-!
# KM's object and data sorts for inert data with individuals
(`docs/CB-ALGORITHM-PROOF.md` section 4.62)

Under nominal clausification (inputs with individuals or nominals) KM's
frontend does not hand the CB engine the unsorted `__dt__` abstraction `s` of
`DataInertX` but a sorted one `s'` (`frontend/sorts.rs`): a fresh marker `Dm`
(`__data__`, the data domain), and

* sort axioms: `A ⊓ Dm ⊑ ⊥` for object-sorted names, `R ⊑ Dm` for data
  ranges, `Dm ⊓ ∃r.⊤ ⊑ ⊥` and `Dm ⊓ ∃r⁻.⊤ ⊑ ⊥` for object roles,
  `Dm ⊓ ∃u.⊤ ⊑ ⊥` and `⊤ ⊑ ∀u.Dm` for data roles (`SortAx`: every one has
  a head `¬Dm`, a body that is empty once `Dm`, the datatype names and the
  data roles are, or a head `∀u._` on a data role);
* some axioms relativized: `C ⊑ E` becomes `C ⊑ E ⊔ Dm` (`relax`; KM does
  this for `⊤ ⊑ C` facts and for clauses whose body is sort-polymorphic);
* individuals pinned to the object sort: each by a class assertion of a name
  with a sort axiom, a role assertion, its nominal proxy, or the fresh marker
  `Om` (`__object__`, `→ Om(a)`, `Om ⊓ Dm ⊑ ⊥`).

`SortedOf` states this relation between `s` and `s'`.

* **`fmodelX_sorted`**: from a model of `s` (data roles, datatype names and
  `Dm` emptied, `Om` filled) a model of `s'`.
* **`fmodelX_restrict`**: a model of `s'` restricted to its `¬Dm` elements is
  a model of `eraseS s`; with `DataInertX.fmodelX_of_erase`, a model of `s`.
* **`fentailsX_sorted_iff`**, **`fconsistentX_sorted_iff`**: `s'` and `s` have
  the same subsumptions between object-sorted class names and the same
  consistency (with at least one individual).
* Non-vacuity `NV`: KM's sorted clause set of the probe `s48_probes/e1`
  (data domain and range, `∀u.string`, a negative `hasValue`, a relativized
  `⊤ ⊑ E`, an ABox) is `SortedOf` its unsorted abstraction, which is inert,
  and `A ⊑ C` follows from it.
-/

namespace ContextCalculus.CBAlg.DataSortX

open ContextCalculus.CBAlg FrontRIA Front FrontQG FrontSRIQG FrontSRIQ FrontABox AboxSep Composed
  ComposedI ComposedX FrontSelf NomNeg DataInertX

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type}

section Defs

variable (Dm Om : CN) (U : RN → Prop) (Dn : CN → Prop)

/-- The datatype names together with the data-sort marker. -/
def DnD : CN → Prop := fun A => Dn A ∨ A = Dm

/-- `C ⊑ E` relativized to `C ⊑ E ⊔ Dm`. -/
def relax : Axiom CN RN → Axiom CN RN
  | .sub C E => .sub C (.or E (.atom Dm))
  | ax => ax

/-- The sort axioms of `sorts.rs`, by shape. -/
def SortAx : Axiom CN RN → Prop
  | .sub C E => E = .not (.atom Dm) ∨ Kill U (DnD Dm Dn) C ∨ ∃ R F, E = .all R F ∧ U (rb R)
  | .rsub _ _ => False

/-- `Om` does not occur. -/
def GNo : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => A ≠ Om
  | .not C => GNo C
  | .and C E => GNo C ∧ GNo E
  | .or C E => GNo C ∧ GNo E
  | .ex _ C => GNo C
  | .all _ C => GNo C

def CNo : Concept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => A ≠ Om
  | .natom A => A ≠ Om
  | .and C E => CNo C ∧ CNo E
  | .or C E => CNo C ∧ CNo E
  | .ex _ C => CNo C
  | .all _ C => CNo C

def AxNo : Axiom CN RN → Prop
  | .sub C E => GNo Om C ∧ GNo Om E
  | .rsub _ _ => True

def XNo : CAxG CN RN → Prop
  | .atLeast _ A _ C => CNo Om A ∧ CNo Om C
  | .atMost _ A _ C => CNo Om A ∧ CNo Om C
  | .atLeastRec _ _ C A => CNo Om A ∧ CNo Om C
  | .func _ => True

def SelfNo : SelfAx CN RN → Prop
  | .sub A _ => A ≠ Om
  | .sup _ A => A ≠ Om
  | .neg A _ => A ≠ Om
  | .refl _ => True
  | .irr _ => True

/-- `Om` does not occur in the source. -/
def FreshS (nom : Ind → CN) (s : SrcX CN RN Ind) : Prop :=
  (∀ ax ∈ s.src.base.O, AxNo Om ax) ∧ (∀ ax ∈ s.src.base.X, XNo Om ax) ∧
    (∀ p ∈ s.src.base.Ab.cas, GNo Om p.1) ∧ (∀ o ∈ s.src.base.S, nom o ≠ Om) ∧
    ∀ x ∈ s.selfs, SelfNo Om x

/-- An individual the sorted source puts outside `Dm`. -/
def Pinned (nom : Ind → CN) (s' : SrcX CN RN Ind) (a : Ind) : Prop :=
  (∃ C, (C, a) ∈ s'.src.base.Ab.cas ∧ (Axiom.sub (.and C (.atom Dm)) .bot ∈ s'.src.base.O ∨
      Axiom.sub C (.not (.atom Dm)) ∈ s'.src.base.O)) ∨
    (∃ p ∈ s'.src.base.Ab.ras, p.2.1 = a ∨ p.2.2 = a) ∨
    (a ∈ s'.src.base.S ∧ Axiom.sub (.and (.atom (nom a)) (.atom Dm)) .bot ∈ s'.src.base.O)

/-- **`s'` is KM's sorted form of `s`.** -/
structure SortedOf (nom : Ind → CN) (s s' : SrcX CN RN Ind) : Prop where
  o1 : ∀ ax ∈ s.src.base.O, ax ∈ s'.src.base.O ∨ relax Dm ax ∈ s'.src.base.O
  o2 : ∀ ax ∈ s'.src.base.O, ax ∈ s.src.base.O ∨ (∃ ax0 ∈ s.src.base.O, ax = relax Dm ax0) ∨
    SortAx Dm U Dn ax
  x : s'.src.base.X = s.src.base.X
  rb : s'.src.base.Rb = s.src.base.Rb
  cas1 : ∀ p ∈ s.src.base.Ab.cas, p ∈ s'.src.base.Ab.cas
  cas2 : ∀ p ∈ s'.src.base.Ab.cas, p ∈ s.src.base.Ab.cas ∨ p.1 = .atom Om
  ras : s'.src.base.Ab.ras = s.src.base.Ab.ras
  S : s'.src.base.S = s.src.base.S
  negs : s'.src.base.negs = s.src.base.negs
  diffs : s'.src.base.diffs = s.src.base.diffs
  sames : s'.src.sames = s.src.sames
  selfs : s'.selfs = s.selfs
  roles : ∀ r : RN, ¬ U r → Axiom.sub (.and (.atom Dm) (.ex (.name r) .top)) .bot ∈ s'.src.base.O ∧
    Axiom.sub (.and (.atom Dm) (.ex (.inv r) .top)) .bot ∈ s'.src.base.O
  pin : ∀ a : Ind, Pinned Dm nom s' a
  inert : InertOK U (DnD Dm Dn) nom s
  fresh : FreshS Om nom s
  om : ¬ Dn Om ∧ Om ≠ Dm

end Defs

/-! ## From a model of `s` to a model of `s'` -/

section Fill

variable {D : Type}

/-- `Om` interpreted as `P`. -/
def setC (Om : CN) (P : D → Prop) (I : DInterp CN RN D) : DInterp CN RN D :=
  ⟨fun A d => (A = Om ∧ P d) ∨ (A ≠ Om ∧ I.conc A d), I.role⟩

theorem setC_conc {Om A : CN} {P : D → Prop} {I : DInterp CN RN D} (h : A ≠ Om) (d : D) :
    (setC Om P I).conc A d ↔ I.conc A d := by
  simp only [setC]
  exact ⟨fun h' => h'.elim (fun h'' => absurd h''.1 h) (fun h'' => h''.2), fun h' => Or.inr ⟨h, h'⟩⟩

theorem evalR_set {Om : CN} {P : D → Prop} (I : DInterp CN RN D) (R : Role RN) (d e : D) :
    evalR (setC Om P I) R d e ↔ evalR I R d e := by
  cases R <;> rfl

theorem gext_set {Om : CN} {P : D → Prop} (I : DInterp CN RN D) :
    ∀ C : GConcept CN RN, GNo Om C → ∀ d, gext (setC Om P I) C d ↔ gext I C d := by
  intro C
  induction C with
  | top => intro _ d; exact Iff.rfl
  | bot => intro _ d; exact Iff.rfl
  | atom A => intro h d; exact setC_conc h d
  | not C ih => intro h d; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h d; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h d; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h d; simp only [gext]
    exact ⟨fun ⟨e, he, hc⟩ => ⟨e, (evalR_set I R d e).1 he, (ih h e).1 hc⟩,
      fun ⟨e, he, hc⟩ => ⟨e, (evalR_set I R d e).2 he, (ih h e).2 hc⟩⟩
  | all R C ih =>
    intro h d; simp only [gext]
    exact ⟨fun hA e he => (ih h e).1 (hA e ((evalR_set I R d e).2 he)),
      fun hA e he => (ih h e).2 (hA e ((evalR_set I R d e).1 he))⟩

theorem ext_set {Om : CN} {P : D → Prop} (I : DInterp CN RN D) :
    ∀ C : Concept CN RN, CNo Om C → ∀ d, ext (setC Om P I) C d ↔ ext I C d := by
  intro C
  induction C with
  | top => intro _ d; exact Iff.rfl
  | bot => intro _ d; exact Iff.rfl
  | atom A => intro h d; exact setC_conc h d
  | natom A => intro h d; simp only [ext]; rw [setC_conc h d]
  | and C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h d; simp only [ext]
    exact ⟨fun ⟨e, he, hc⟩ => ⟨e, (evalR_set I R d e).1 he, (ih h e).1 hc⟩,
      fun ⟨e, he, hc⟩ => ⟨e, (evalR_set I R d e).2 he, (ih h e).2 hc⟩⟩
  | all R C ih =>
    intro h d; simp only [ext]
    exact ⟨fun hA e he => (ih h e).1 (hA e ((evalR_set I R d e).2 he)),
      fun hA e he => (ih h e).2 (hA e ((evalR_set I R d e).1 he))⟩

theorem als_set {Om : CN} {P : D → Prop} (I : DInterp CN RN D) {n : ℕ} {r : Role RN}
    {C : Concept CN RN} (hC : CNo Om C) (d : D) : ALS (setC Om P I) n r C d ↔ ALS I n r C d := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun i => ⟨(evalR_set I r d _).1 (h i).1, (ext_set I C hC _).1 (h i).2⟩⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun i => ⟨(evalR_set I r d _).2 (h i).1, (ext_set I C hC _).2 (h i).2⟩⟩

theorem gholds_set {Om : CN} {P : D → Prop} {I : DInterp CN RN D} {ax : CAxG CN RN}
    (hx : XNo Om ax) (h : GHolds I ax) : GHolds (setC Om P I) ax := by
  cases ax with
  | atLeast n A r C =>
    intro d hA; exact (als_set I hx.2 d).2 (h d ((ext_set I A hx.1 d).1 hA))
  | atMost n A r C =>
    intro d hA hc; exact h d ((ext_set I A hx.1 d).1 hA) ((als_set I hx.2 d).1 hc)
  | atLeastRec n r C A =>
    intro d hc; exact (ext_set I A hx.1 d).2 (h d ((als_set I hx.2 d).1 hc))
  | func r => exact h

theorem selfHolds_set {Om : CN} {P : D → Prop} {I : DInterp CN RN D} {x : SelfAx CN RN}
    (hx : SelfNo Om x) (h : SelfHolds I x) : SelfHolds (setC Om P I) x := by
  cases x with
  | sub A R => intro d hA; exact h d ((setC_conc hx d).1 hA)
  | sup R A => intro d hR; exact (setC_conc hx d).2 (h d hR)
  | neg A R => intro d hA; exact h d ((setC_conc hx d).1 hA)
  | refl R => exact h
  | irr R => exact h

variable (nom : Ind → CN)

/-- **A fresh name can be reinterpreted.** -/
theorem fmodelX_set {Om : CN} {P : D → Prop} {s : SrcX CN RN Ind} (hf : FreshS Om nom s)
    {I : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom I ind s) :
    FModelX nom (setC Om P I) ind s := by
  obtain ⟨hO, hXf, hcf, hSf, hsf⟩ := hf
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩ := hm
  refine ⟨⟨⟨⟨⟨⟨?_, fun ax hax => gholds_set (hXf ax hax) (hX ax hax)⟩, hR⟩, ?_, hr, hid⟩, ?_, hn,
    hd⟩, hsa⟩, fun x hx => selfHolds_set (hsf x hx) (hs x hx)⟩
  · intro ax hax
    have h1 := hD ax hax
    have h2 := hO ax hax
    cases ax with
    | sub C E =>
      intro d hC
      exact (gext_set I E h2.2 d).2 (h1 d ((gext_set I C h2.1 d).1 hC))
    | rsub R S => exact h1
  · intro p hp; exact (gext_set I p.1 (hcf p hp) _).2 (hc p hp)
  · intro o ho d; rw [setC_conc (hSf o ho) d]; exact hN o ho d

/-- A datatype-clause body is empty wherever the datatype names and data
roles are. -/
theorem kill_empty {U : RN → Prop} {Dn : CN → Prop} {K : DInterp CN RN D}
    (hc : ∀ A d, Dn A → ¬ K.conc A d) (hr : ∀ r d e, U r → ¬ K.role r d e) :
    ∀ C : GConcept CN RN, Kill U Dn C → ∀ d, ¬ gext K C d := by
  intro C
  induction C with
  | bot => intro _ d h; exact h
  | atom A => intro h d; exact hc A d h
  | and C E ih1 ih2 =>
    intro h d hC
    rcases h with h | h
    · exact ih1 h d hC.1
    · exact ih2 h d hC.2
  | or C E ih1 ih2 =>
    intro h d hC
    rcases hC with hC | hC
    · exact ih1 h.1 d hC
    · exact ih2 h.2 d hC
  | ex R C ih =>
    intro h d hC
    obtain ⟨e, he, hce⟩ := hC
    rcases h with h | h
    · cases R with
      | name r => exact hr r d e h he
      | inv r => exact hr r e d h he
    · exact ih h e hce
  | top => intro h; exact h.elim
  | not C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

variable {Dm Om : CN} {U : RN → Prop} {Dn : CN → Prop}

/-- The model of `s'` built from a model of `s`. -/
def fillI (Dm Om : CN) (U : RN → Prop) (Dn : CN → Prop) (I : DInterp CN RN D) : DInterp CN RN D :=
  setC Om (fun _ => True) (emptyU U (DnD Dm Dn) I)

/-- **From a model of the unsorted source, a model of the sorted one.** -/
theorem fmodelX_sorted {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s')
    {I : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom I ind s) :
    FModelX nom (fillI Dm Om U Dn I) ind s' := by
  have hm0 : FModelX nom (fillI Dm Om U Dn I) ind s :=
    fmodelX_set nom h.fresh (fmodelX_of_erase nom h.inert (fmodelX_erase nom h.inert hm))
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩ := hm0
  have hDm : ∀ d, ¬ (fillI Dm Om U Dn I).conc Dm d := by
    intro d hd'
    have := (setC_conc (Ne.symm h.om.2) d).1 hd'
    exact this.1 (Or.inr rfl)
  have hcK : ∀ A d, DnD Dm Dn A → ¬ (fillI Dm Om U Dn I).conc A d := by
    intro A d hA hd'
    have hAO : A ≠ Om := by
      rintro rfl
      rcases hA with hA | hA
      · exact h.om.1 hA
      · exact h.om.2 hA
    exact ((setC_conc hAO d).1 hd').1 hA
  have hrK : ∀ r d e, U r → ¬ (fillI Dm Om U Dn I).role r d e := fun r d e hU he => he.1 hU
  refine ⟨⟨⟨⟨⟨⟨?_, by rw [h.x]; exact hX⟩, by rw [h.rb]; exact hR⟩, ?_, by rw [h.ras]; exact hr,
    hid⟩, by rw [h.S]; exact hN, by rw [h.negs]; exact hn, by rw [h.diffs]; exact hd⟩,
    by rw [h.sames]; exact hsa⟩, by rw [h.selfs]; exact hs⟩
  · intro ax hax
    rcases h.o2 ax hax with h0 | ⟨ax0, h0, rfl⟩ | hso
    · exact hD ax h0
    · have h1 := hD ax0 h0
      cases ax0 with
      | sub C E => intro d hC; exact Or.inl (h1 d hC)
      | rsub R S => exact h1
    · cases ax with
      | sub C E =>
        intro d hC
        rcases hso with rfl | hk | ⟨R, F, rfl, hU⟩
        · exact hDm d
        · exact (kill_empty hcK hrK C hk d hC).elim
        · intro e he
          cases R with
          | name r => exact (hrK r d e hU he).elim
          | inv r => exact (hrK r e d hU he).elim
      | rsub R S => exact hso.elim
  · intro p hp
    rcases h.cas2 p hp with h0 | h0
    · exact hc p h0
    · rw [h0]; exact Or.inl ⟨rfl, trivial⟩

end Fill

/-! ## From a model of `s'` to a model of `s`: the `¬Dm` elements -/

section Restrict

variable {D : Type} (Dm : CN) (I : DInterp CN RN D)

/-- The elements outside `Dm`. -/
abbrev ObjD := {d : D // ¬ I.conc Dm d}

/-- The model restricted to its `¬Dm` elements. -/
def resI : DInterp CN RN (ObjD Dm I) :=
  ⟨fun A x => I.conc A x.1, fun r x y => I.role r x.1 y.1⟩

variable {Dm I}

theorem evalR_res (R : Role RN) (x y : ObjD Dm I) : evalR (resI Dm I) R x y ↔ evalR I R x.1 y.1 := by
  cases R <;> rfl

/-- All roles of the concept are object roles. -/
def GNoU (U : RN → Prop) : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .not C => GNoU U C
  | .and C E => GNoU U C ∧ GNoU U E
  | .or C E => GNoU U C ∧ GNoU U E
  | .ex R C => ¬ U (rb R) ∧ GNoU U C
  | .all R C => ¬ U (rb R) ∧ GNoU U C

theorem gnoU_erase {U : RN → Prop} {Dn : CN → Prop} : ∀ C : GConcept CN RN, GNoU U (gerase U Dn C) := by
  classical
  intro C
  induction C with
  | top => trivial
  | bot => trivial
  | atom A => by_cases h : Dn A <;> simp [gerase, h, GNoU]
  | not C ih => exact ih
  | and C E ih1 ih2 => exact ⟨ih1, ih2⟩
  | or C E ih1 ih2 => exact ⟨ih1, ih2⟩
  | ex R C ih => by_cases h : U (rb R) <;> simp [gerase, h, GNoU, ih]
  | all R C ih => by_cases h : U (rb R) <;> simp [gerase, h, GNoU, ih]

variable {U : RN → Prop}

/-- Object roles stay outside `Dm`. -/
def Closed (U : RN → Prop) (Dm : CN) (I : DInterp CN RN D) : Prop :=
  ∀ r, ¬ U r → ∀ d e, I.role r d e → ¬ I.conc Dm d ∧ ¬ I.conc Dm e

theorem closed_evalR (hcl : Closed U Dm I) {R : Role RN} (hR : ¬ U (rb R)) {d e : D}
    (h : evalR I R d e) : ¬ I.conc Dm e := by
  cases R with
  | name r => exact (hcl r hR d e h).2
  | inv r => exact (hcl r hR e d h).1

theorem gext_res (hcl : Closed U Dm I) :
    ∀ C : GConcept CN RN, GNoU U C → ∀ x : ObjD Dm I, gext (resI Dm I) C x ↔ gext I C x.1 := by
  intro C
  induction C with
  | top => intro _ x; exact Iff.rfl
  | bot => intro _ x; exact Iff.rfl
  | atom A => intro _ x; exact Iff.rfl
  | not C ih => intro h x; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h x; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h x; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h x; simp only [gext]
    constructor
    · rintro ⟨y, hy, hc⟩; exact ⟨y.1, (evalR_res R x y).1 hy, (ih h.2 y).1 hc⟩
    · rintro ⟨e, he, hc⟩
      exact ⟨⟨e, closed_evalR hcl h.1 he⟩, (evalR_res R x _).2 he, (ih h.2 ⟨e, _⟩).2 hc⟩
  | all R C ih =>
    intro h x; simp only [gext]
    constructor
    · intro hA e he
      exact (ih h.2 ⟨e, closed_evalR hcl h.1 he⟩).1 (hA _ ((evalR_res R x _).2 he))
    · intro hA y hy; exact (ih h.2 y).2 (hA y.1 ((evalR_res R x y).1 hy))

variable {Dn : CN → Prop}

theorem ext_res (hcl : Closed U Dm I) :
    ∀ C : Concept CN RN, CFree U Dn C → ∀ x : ObjD Dm I, ext (resI Dm I) C x ↔ ext I C x.1 := by
  intro C
  induction C with
  | top => intro _ x; exact Iff.rfl
  | bot => intro _ x; exact Iff.rfl
  | atom A => intro _ x; exact Iff.rfl
  | natom A => intro _ x; exact Iff.rfl
  | and C E ih1 ih2 => intro h x; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h x; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h x; simp only [ext]
    constructor
    · rintro ⟨y, hy, hc⟩; exact ⟨y.1, (evalR_res R x y).1 hy, (ih h.2 y).1 hc⟩
    · rintro ⟨e, he, hc⟩
      exact ⟨⟨e, closed_evalR hcl h.1 he⟩, (evalR_res R x _).2 he, (ih h.2 ⟨e, _⟩).2 hc⟩
  | all R C ih =>
    intro h x; simp only [ext]
    constructor
    · intro hA e he
      exact (ih h.2 ⟨e, closed_evalR hcl h.1 he⟩).1 (hA _ ((evalR_res R x _).2 he))
    · intro hA y hy; exact (ih h.2 y).2 (hA y.1 ((evalR_res R x y).1 hy))

theorem als_res (hcl : Closed U Dm I) {n : ℕ} {r : Role RN} {C : Concept CN RN} (hr : ¬ U (rb r))
    (hC : CFree U Dn C) (x : ObjD Dm I) : ALS (resI Dm I) n r C x ↔ ALS I n r C x.1 := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => (f i).1, fun i j hij => hf (Subtype.ext hij), fun i => ?_⟩
    exact ⟨(evalR_res r x (f i)).1 (h i).1, (ext_res hcl C hC (f i)).1 (h i).2⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨fun i => ⟨f i, closed_evalR hcl hr (h i).1⟩, fun i j hij => hf (congrArg Subtype.val hij),
      fun i => ?_⟩
    exact ⟨(evalR_res r x _).2 (h i).1, (ext_res hcl C hC ⟨f i, _⟩).2 (h i).2⟩

theorem gholds_res (hcl : Closed U Dm I) {ax : CAxG CN RN} (hx : XOK U Dn ax) (hU : ¬ OnU U ax)
    (h : GHolds I ax) : GHolds (resI Dm I) ax := by
  cases ax with
  | atLeast n A r C =>
    intro x hA
    exact (als_res hcl hx.1 hx.2.2 x).2 (h x.1 ((ext_res hcl A hx.2.1 x).1 hA))
  | atMost n A r C =>
    intro x hA hc
    have hx' := hx.resolve_left hU
    exact h x.1 ((ext_res hcl A hx'.1 x).1 hA) ((als_res hcl hU hx'.2 x).1 hc)
  | atLeastRec n r C A =>
    intro x hc
    rcases hx with ⟨hU', -⟩ | ⟨-, hAf, hCf⟩
    · exact absurd hU' hU
    · exact (ext_res hcl A hAf x).2 (h x.1 ((als_res hcl hU hCf x).1 hc))
  | func r =>
    intro x e₁ e₂ h₁ h₂
    exact Subtype.ext (h x.1 e₁.1 e₂.1 ((evalR_res r x e₁).1 h₁) ((evalR_res r x e₂).1 h₂))

theorem skRole_res (p : RSym RN) (x y : ObjD Dm I) : (rI (resI Dm I)).role p x y ↔ (rI I).role p x.1 y.1 := by
  cases p <;> rfl

theorem selfHolds_res {x : SelfAx CN RN} (h : SelfHolds I x) : SelfHolds (resI Dm I) x := by
  cases x with
  | sub A R => intro y hA; exact (evalR_res R y y).2 (h y.1 hA)
  | sup R A => intro y hR; exact h y.1 ((evalR_res R y y).1 hR)
  | neg A R => intro y hA hR; exact h y.1 hA ((evalR_res R y y).1 hR)
  | refl R => intro y; exact (evalR_res R y y).2 (h y.1)
  | irr R => intro y hR; exact h y.1 ((evalR_res R y y).1 hR)

variable (nom : Ind → CN) {Om : CN}

theorem closed_of {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {ind : Ind → D}
    (hm : FModelX nom I ind s') : Closed U Dm I := by
  have hD := hm.1.1.1.1.1.1
  intro r hr d e hde
  obtain ⟨h1, h2⟩ := h.roles r hr
  refine ⟨fun hd => hD _ h1 d ⟨hd, e, hde, trivial⟩, fun he => hD _ h2 e ⟨he, d, hde, trivial⟩⟩

theorem pinned_obj {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {ind : Ind → D}
    (hm : FModelX nom I ind s') (a : Ind) : ¬ I.conc Dm (ind a) := by
  have hcl := closed_of nom h hm
  obtain ⟨⟨⟨⟨⟨⟨hD, -⟩, -⟩, hc, hr, -⟩, hN, -, -⟩, -⟩, -⟩ := hm
  intro hDa
  rcases h.pin a with ⟨C, hC, hs | hs⟩ | ⟨p, hp, hpa⟩ | ⟨hS, hs⟩
  · exact hD _ hs (ind a) ⟨hc _ hC, hDa⟩
  · exact hD _ hs (ind a) (hc _ hC) hDa
  · have hpr := hr p hp
    have hU : ¬ U (rb p.1) := by
      have := h.inert.2.2.2.2.2.1 p (by rw [← h.ras]; exact hp)
      exact this
    rcases hpa with rfl | rfl
    · cases hq : p.1 with
      | name r =>
        rw [hq] at hpr hU; exact (hcl r hU _ _ hpr).1 hDa
      | inv r =>
        rw [hq] at hpr hU; exact (hcl r hU _ _ hpr).2 hDa
    · exact closed_evalR hcl hU hpr hDa
  · exact hD _ hs (ind a) ⟨(hN a hS (ind a)).2 rfl, hDa⟩

/-- The individuals in the restricted model. -/
def indR {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {ind : Ind → D}
    (hm : FModelX nom I ind s') (a : Ind) : ObjD Dm I :=
  ⟨ind a, pinned_obj nom h hm a⟩

/-- **The `¬Dm` part of a model of `s'` is a model of the erasure of `s`.** -/
theorem fmodelX_restrict {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {ind : Ind → D}
    (hm : FModelX nom I ind s') : FModelX nom (resI Dm I) (indR nom h hm) (eraseS U (DnD Dm Dn) s) := by
  classical
  have hcl := closed_of nom h hm
  obtain ⟨hO, hXo, -, -, hcas, -, -, -⟩ := h.inert
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, hid⟩, hN, hn, hd⟩, hsa⟩, hs⟩ := hm
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro ax hax
    obtain ⟨ax, hax0, rfl⟩ := List.mem_map.1 hax
    have hi := hO ax hax0
    cases ax with
    | sub C E =>
      intro x hC
      have hC' := (gext_res hcl _ (gnoU_erase C) x).1 hC
      rcases hi with ⟨h1, h2⟩ | hk
      · have hC0 := (gext_erase_mono I C false h1 x.1).2 rfl hC'
        have hE : gext I E x.1 := by
          rcases h.o1 _ hax0 with h0 | h0
          · exact hD _ h0 x.1 hC0
          · rcases hD _ h0 x.1 hC0 with hE | hE
            · exact hE
            · exact (x.2 hE).elim
        exact (gext_res hcl _ (gnoU_erase E) x).2 ((gext_erase_mono I E true h2 x.1).1 rfl hE)
      · exact (gext_kill I C hk x.1 hC').elim
    | rsub R S =>
      by_cases hU : U (rb R)
      · simp only [eraseAx, if_pos hU]; intro _ _; trivial
      · simp only [eraseAx, if_neg hU]
        intro x y hxy
        have h0 : Axiom.rsub R S ∈ s'.src.base.O := by
          rcases h.o1 _ hax0 with h0 | h0
          · exact h0
          · exact h0
        exact (evalR_res S x y).2 (hD _ h0 x.1 y.1 ((evalR_res R x y).1 hxy))
  · intro ax hax
    obtain ⟨hax0, hU⟩ := List.mem_filter.1 hax
    have hU' : ¬ OnU U ax := by simpa using hU
    exact gholds_res hcl (hXo ax hax0) hU' (hX ax (by rw [h.x]; exact hax0))
  · intro p hp x y hxy
    have hp0 := (List.mem_filter.1 hp).1
    exact (skRole_res p.2 x y).2 (hR.1 p (by rw [h.rb]; exact hp0) x.1 y.1 ((skRole_res p.1 x y).1 hxy))
  · intro p hp x m y h1 h2
    exact (skRole_res p.2.2 x y).2 (hR.2 p (by rw [h.rb]; exact hp) x.1 m.1 y.1
      ((skRole_res p.1 x m).1 h1) ((skRole_res p.2.1 m y).1 h2))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (gext_res hcl _ (gnoU_erase q.1) _).2
      ((gext_erase_mono I q.1 true (hcas q hq) _).1 rfl (hc q (h.cas1 q hq)))
  · intro p hp
    exact (evalR_res p.1 _ _).2 (hr p (by rw [h.ras]; exact hp))
  · intro t ht; simp at ht
  · intro o ho x
    show I.conc (nom o) x.1 ↔ x = _
    rw [hN o (by rw [h.S]; exact ho) x.1, Subtype.ext_iff]
    rfl
  · intro p hp; exact hn p (by rw [h.negs]; exact hp)
  · intro p hp heq; exact hd p (by rw [h.diffs]; exact hp) (congrArg Subtype.val heq)
  · intro p hp; exact Subtype.ext (hsa p (by rw [h.sames]; exact hp))
  · intro x hx; exact selfHolds_res (hs x (by rw [h.selfs]; exact hx))

end Restrict

/-! ## The sorted source has the answers of the unsorted one -/

section Answers

variable (nom : Ind → CN) {Dm Om : CN} {U : RN → Prop} {Dn : CN → Prop}

/-- **Subsumption between object-sorted class names.** `A` carries KM's sort
axiom `A ⊓ Dm ⊑ ⊥`; neither name is a datatype name, `Dm` or `Om`. -/
theorem fentailsX_sorted_iff {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {A B : CN}
    (hA : ¬ DnD Dm Dn A) (hAO : A ≠ Om) (hBO : B ≠ Om)
    (hAs : Axiom.sub (.and (.atom A) (.atom Dm)) .bot ∈ s'.src.base.O) :
    FEntailsX nom s' A B ↔ FEntailsX nom s A B := by
  constructor
  · intro hE D I ind hm d hd
    have hm' := fmodelX_sorted nom h hm
    have hd' : (fillI Dm Om U Dn I).conc A d := (setC_conc hAO d).2 ⟨hA, hd⟩
    exact ((setC_conc hBO d).1 (hE D _ ind hm' d hd')).2
  · intro hE D I ind hm d hd
    have hdo : ¬ I.conc Dm d := fun hdm => hm.1.1.1.1.1.1 _ hAs d ⟨hd, hdm⟩
    have hm1 := fmodelX_of_erase nom h.inert (fmodelX_restrict nom h hm)
    have := hE _ _ _ hm1 ⟨d, hdo⟩ ⟨hA, hd⟩
    exact this.2

/-- **Consistency**, for a source with at least one individual. -/
theorem fconsistentX_sorted_iff [Nonempty Ind] {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') :
    FConsistentX nom s' ↔ FConsistentX nom s := by
  constructor
  · rintro ⟨D, I, ind, -, hm⟩
    obtain ⟨a⟩ := ‹Nonempty Ind›
    exact ⟨_, _, _, ⟨indR nom h hm a⟩, fmodelX_of_erase nom h.inert (fmodelX_restrict nom h hm)⟩
  · rintro ⟨D, I, ind, hn, hm⟩
    exact ⟨D, _, ind, hn, fmodelX_sorted nom h hm⟩

/-- **The chain to the data-free source**: KM's sorted source has the answers
of the erasure of the unsorted one (`DataInertX`). -/
theorem fentailsX_sorted_erase_iff {s s' : SrcX CN RN Ind} (h : SortedOf Dm Om U Dn nom s s') {A B : CN}
    (hA : ¬ DnD Dm Dn A) (hB : ¬ DnD Dm Dn B) (hAO : A ≠ Om) (hBO : B ≠ Om)
    (hAs : Axiom.sub (.and (.atom A) (.atom Dm)) .bot ∈ s'.src.base.O) :
    FEntailsX nom s' A B ↔ FEntailsX nom (eraseS U (DnD Dm Dn) s) A B :=
  (fentailsX_sorted_iff nom h hA hAO hBO hAs).trans (fentailsX_erase_iff nom h.inert hA hB)

theorem fconsistentX_sorted_erase_iff [Nonempty Ind] {s s' : SrcX CN RN Ind}
    (h : SortedOf Dm Om U Dn nom s s') :
    FConsistentX nom s' ↔ FConsistentX nom (eraseS U (DnD Dm Dn) s) :=
  (fconsistentX_sorted_iff nom h).trans (fconsistentX_erase_iff nom h.inert)

end Answers

/-! ## Non-vacuity: KM's sorted clause set of `s48_probes/e1` -/

namespace NV

/-- Class names `0 = A`, `1 = B`, `2 = C`, `3 = E`, `4 = __dt__integer`,
`5 = __dt__string`, `6 = __dt__val__"1"`, `7 = __data__`, `8 = __object__`;
roles `false = r`, `true = u` (the data property); individuals
`false = a`, `true = b`. The unsorted abstraction of `e1`:
`∃u.⊤ ⊑ B`, `⊤ ⊑ ∀u.integer`, `A ⊑ ∀u.string`, `∃u.val1 ⊔ A ⊑ C`,
`⊤ ⊑ E`, `C ⊑ ∃r.B`, the datatype clauses, `A(a)`, `r(a, b)`. -/
def s : SrcX (Fin 9) Bool Bool :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.all (.name true) (.atom 4)),
      .sub (.atom 0) (.all (.name true) (.atom 5)),
      .sub (.or (.ex (.name true) (.atom 6)) (.atom 0)) (.atom 2),
      .sub .top (.atom 3), .sub (.atom 2) (.ex (.name false) (.atom 1)),
      .sub (.and (.atom 4) (.atom 5)) .bot, .sub (.atom 6) (.atom 4),
      .sub (.and (.atom 5) (.atom 6)) .bot],
    [], ⟨[], []⟩, ⟨[(.atom 0, false)], [(.name false, false, true)]⟩, [], [], []⟩, []⟩, []⟩

/-- KM's sorted clause set (`KM_NOMINALS=1 km ofn e1.ofn`, log
`s48/logs/e1_clauses.txt`): the range and `⊤ ⊑ E` relativized
(`Q_1(x) → Q_2(x) ∨ D(x)`, `Q_1(x) → E(x) ∨ D(x)`), `A ⊓ D ⊑ ⊥` for the
source classes and for the definers of `∃u.⊤`, `∃u.val1 ⊔ A` and `∃r.B`,
`R ⊑ D` for the three data ranges, the domain and range sort clauses of
`r`, the domain sort clause of `u` and `⊤ ⊑ ∀u.D`. -/
def s' : SrcX (Fin 9) Bool Bool :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.or (.all (.name true) (.atom 4)) (.atom 7)),
      .sub (.atom 0) (.all (.name true) (.atom 5)),
      .sub (.or (.ex (.name true) (.atom 6)) (.atom 0)) (.atom 2),
      .sub .top (.or (.atom 3) (.atom 7)), .sub (.atom 2) (.ex (.name false) (.atom 1)),
      .sub (.and (.atom 4) (.atom 5)) .bot, .sub (.atom 6) (.atom 4),
      .sub (.and (.atom 5) (.atom 6)) .bot,
      .sub (.and (.atom 0) (.atom 7)) .bot, .sub (.and (.atom 1) (.atom 7)) .bot,
      .sub (.and (.atom 2) (.atom 7)) .bot, .sub (.and (.atom 3) (.atom 7)) .bot,
      .sub (.and (.ex (.name true) .top) (.atom 7)) .bot,
      .sub (.and (.or (.ex (.name true) (.atom 6)) (.atom 0)) (.atom 7)) .bot,
      .sub (.and (.ex (.name false) (.atom 1)) (.atom 7)) .bot,
      .sub (.atom 4) (.atom 7), .sub (.atom 5) (.atom 7), .sub (.atom 6) (.atom 7),
      .sub (.and (.atom 7) (.ex (.name false) .top)) .bot,
      .sub (.and (.atom 7) (.ex (.inv false) .top)) .bot,
      .sub (.and (.atom 7) (.ex (.name true) .top)) .bot,
      .sub .top (.all (.name true) (.atom 7))],
    [], ⟨[], []⟩, ⟨[(.atom 0, false)], [(.name false, false, true)]⟩, [], [], []⟩, []⟩, []⟩

abbrev U : Bool → Prop := fun b => b = true
abbrev Dn : Fin 9 → Prop := fun A => 4 ≤ A.val ∧ A.val ≤ 6
abbrev nom : Bool → Fin 9 := fun _ => 0

theorem nv_sorted : SortedOf (7 : Fin 9) 8 U Dn nom s s' := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by decide⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s', relax]
  · intro ax hax
    simp only [s', List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (left; simp [s]; done)
      | (right; left; exact ⟨.sub .top (.all (.name true) (.atom 4)), by simp [s], rfl⟩)
      | (right; left; exact ⟨.sub .top (.atom 3), by simp [s], rfl⟩)
      | (right; right; simp [SortAx, Kill, DnD, rb, Dn])
  · intro p hp; simpa [s, s'] using hp
  · intro p hp; left; simpa [s, s'] using hp
  · intro r hr
    cases r
    · simp [s']
    · exact absurd rfl hr
  · intro a
    cases a
    · exact Or.inl ⟨.atom 0, by simp [s'], Or.inl (by simp [s'])⟩
    · exact Or.inr (Or.inl ⟨(.name false, false, true), by simp [s'], Or.inr rfl⟩)
  · refine ⟨?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h,
      ?_, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [AxInert, Inert, Kill, rb, DnD, Dn]
    · intro p hp; simp [s] at hp; subst hp; simp [Inert, DnD]
    · intro p hp; simp [s] at hp; subst hp; simp [rb]
  · refine ⟨?_, fun _ h => by simp [s] at h, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AxNo, GNo]
    · intro p hp; simp [s] at hp; subst hp; simp [GNo]

/-- **`A ⊑ C` holds in KM's sorted clause set**, read off the erasure of the
unsorted abstraction. -/
theorem nv_entails : FEntailsX nom s' 0 2 := by
  refine (fentailsX_sorted_erase_iff nom nv_sorted (by simp [DnD]) (by simp [DnD]) (by decide)
    (by decide) (by simp [s'])).2 ?_
  intro D I ind hm d hA
  have hD := hm.1.1.1.1.1.1
  have h4 := hD _ (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl⟩) d
  simp only [gerase, rb, gext, DnD] at h4
  have h5 := h4 (Or.inr (by simpa using hA))
  simpa using h5

/-- The sorted clause set is consistent, as the unsorted one is: one object
`a = b` in `A`, `C`, `E`, `B` with an `r`-loop, no data. -/
theorem nv_consistent : FConsistentX nom s' := by
  refine (fconsistentX_sorted_iff nom nv_sorted).2 ⟨Unit, ⟨fun A _ => A = 0 ∨ A = 1 ∨ A = 2 ∨ A = 3,
    fun r _ _ => r = false⟩, fun _ => (), ⟨()⟩, ?_⟩
  refine ⟨⟨⟨⟨⟨⟨?_, fun _ h => by simp [s] at h⟩, ⟨fun _ h => by simp [s] at h,
    fun _ h => by simp [s] at h⟩⟩, ?_, ?_, fun _ h => by simp at h⟩, fun _ h => by simp [s] at h,
    fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩, fun _ h => by simp [s] at h⟩,
    fun _ h => by simp [s] at h⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gext, evalR]
  · intro p hp; simp [s] at hp; subst hp; simp [gext]
  · intro p hp; simp [s] at hp; subst hp; simp [evalR]

end NV

end ContextCalculus.CBAlg.DataSortX
