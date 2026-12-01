import ContextCalculus.CBAlg.DataSortX

/-!
# Data that forces values, without counting (`docs/CB-ALGORITHM-PROOF.md` section 4.63)

KM's abstraction of data (`DataInertX`, `DataSortX`): a data property is a
role, a datatype or literal a class name, a data assertion `u(a, "1")` the
class assertion `(∃u.val1)(a)` (`KM_DATA_ASSERTION_AS_CLASS`), the datatype
map the clauses `val → D`, `D ∧ E → ⊥`, `D → ⋁ vals` among those names, and,
with individuals, the sort encoding of `sorts.rs` (marker `Dm`). This file
compares KM's sorted source `s'` with the **real** semantics of the
unsorted abstraction `s`: interpretations over `Obj ⊕ V`, objects and real
data values `V`, datatype names read through a fixed datatype map `dtI`,
object roles between objects, data roles from objects to values, and every
class axiom read over objects only (OWL 2 direct semantics, `FModelR`).

The two have the same subsumptions between object class names and the same
consistency when

* data roles are counted only where collapsing data nodes onto values is
  harmless (`ShapeOK`, `XR`: `Functional(u)`, `≤ n u.F`, `≥ n u.F ⊑ A`, and
  `≥ n u.F` with `n ≤ 1`; no data role in chains, role assertions or Self
  axioms) — so data nodes of a clause model may be collapsed onto values;
* every datatype name at negative polarity under a data role is in `Neg`;
* **`Realize`**: every label set that satisfies the datatype clauses `DT`
  has a real value carrying every label, and carrying a name of `Neg` only
  when it is a label;
* **`DtSound`**: the datatype clauses hold of every real value.

* **`fmodelX_of_real`**: a real model of `s` is a model of `s'` (`Dm` the
  values, `Om` the objects).
* **`fmodelR_of_sorted`**: a model of `s'` gives a real model of `s`: its
  `¬Dm` elements, each `Dm` element replaced by a value realizing its labels.
* **`fentailsX_real_iff`**, **`fconsistentX_real_iff`**.
* Non-vacuity `NV`: KM's clause set of `s48_probes/e5` (a data assertion, a
  data range, `A ⊑ ∃u.{1}`, `∃u.integer ⊑ C`) with the datatype map on
  `ℤ ⊕ String ⊕ Unit`; `A ⊑ C` holds in the real semantics, read off KM's
  clause set.
-/

namespace ContextCalculus.CBAlg.DataRealX

open ContextCalculus.CBAlg FrontRIA Front FrontQG FrontSRIQG FrontSRIQ FrontABox AboxSep Composed
  ComposedI ComposedX FrontSelf NomNeg DataInertX DataSortX

set_option linter.unusedSectionVars false

variable {CN RN Ind V : Type}

/-! ## The real semantics of the abstraction -/

section RealSem

variable (U : RN → Prop) (Dn : CN → Prop) (dtI : CN → V → Prop)

/-- Objects and values kept apart, datatype names read through `dtI`. -/
def RealI {Obj : Type} (R : DInterp CN RN (Obj ⊕ V)) : Prop :=
  (∀ A x, Dn A → ¬ R.conc A (.inl x)) ∧ (∀ A v, R.conc A (.inr v) ↔ Dn A ∧ dtI A v) ∧
    (∀ r d e, R.role r d e → (¬ U r → ∃ x y, d = .inl x ∧ e = .inl y) ∧
      (U r → ∃ x v, d = .inl x ∧ e = .inr v))

/-- Number restrictions read over objects. -/
def GHoldsO {Obj : Type} (R : DInterp CN RN (Obj ⊕ V)) : CAxG CN RN → Prop
  | .atLeast n A r C => ∀ x, ext R A (.inl x) → ALS R n r C (.inl x)
  | .atMost n A r C => ∀ x, ext R A (.inl x) → ¬ ALS R (n + 1) r C (.inl x)
  | .atLeastRec n r C A => ∀ x, ALS R n r C (.inl x) → ext R A (.inl x)
  | .func r => ∀ x e₁ e₂, evalR R r (.inl x) e₁ → evalR R r (.inl x) e₂ → e₁ = e₂

variable (nom : Ind → CN)

/-- **The OWL reading of the abstraction**: class axioms over objects. -/
def FModelR {Obj : Type} (R : DInterp CN RN (Obj ⊕ V)) (ind : Ind → Obj) (s : SrcX CN RN Ind) : Prop :=
  (∀ ax ∈ s.src.base.O, match ax with
    | .sub C E => ∀ x, gext R C (.inl x) → gext R E (.inl x)
    | .rsub P Q => ∀ d e, evalR R P d e → evalR R Q d e) ∧
  (∀ ax ∈ s.src.base.X, GHoldsO R ax) ∧ RModel (rI R) s.src.base.Rb ∧
  (∀ p ∈ s.src.base.Ab.cas, gext R p.1 (.inl (ind p.2))) ∧
  (∀ p ∈ s.src.base.Ab.ras, evalR R p.1 (.inl (ind p.2.1)) (.inl (ind p.2.2))) ∧
  (∀ o ∈ s.src.base.S, ∀ x, R.conc (nom o) (.inl x) ↔ x = ind o) ∧
  (∀ p ∈ s.src.base.negs, ¬ R.role p.1 (.inl (ind p.2.1)) (.inl (ind p.2.2))) ∧
  (∀ p ∈ s.src.base.diffs, ind p.1 ≠ ind p.2) ∧ (∀ p ∈ s.src.sames, ind p.1 = ind p.2) ∧
  s.selfs = []

def FEntailsR (s : SrcX CN RN Ind) (A B : CN) : Prop :=
  ∀ (Obj : Type) (R : DInterp CN RN (Obj ⊕ V)) (ind : Ind → Obj), RealI U Dn dtI R →
    FModelR nom R ind s → ∀ x, R.conc A (.inl x) → R.conc B (.inl x)

def FConsistentR (s : SrcX CN RN Ind) : Prop :=
  ∃ (Obj : Type) (R : DInterp CN RN (Obj ⊕ V)) (ind : Ind → Obj), Nonempty Obj ∧
    RealI U Dn dtI R ∧ FModelR nom R ind s

end RealSem

/-! ## The conditions -/

section Defs

variable (Dm : CN) (U : RN → Prop) (Dn : CN → Prop) (Neg : CN → Prop)

/-- False at every value. -/
def ObjC : GConcept CN RN → Prop
  | .bot => True
  | .atom A => ¬ Dn A ∧ A ≠ Dm
  | .and C E => ObjC C ∨ ObjC E
  | .or C E => ObjC C ∧ ObjC E
  | .ex (.name _) _ => True
  | .ex (.inv r) _ => ¬ U r
  | _ => False

/-- False at every object. -/
def DatC : GConcept CN RN → Prop
  | .bot => True
  | .atom A => Dn A ∨ A = Dm
  | .and C E => DatC C ∨ DatC E
  | .or C E => DatC C ∧ DatC E
  | .ex (.inv r) _ => U r
  | _ => False

def ObjCC : Concept CN RN → Prop
  | .bot => True
  | .atom A => ¬ Dn A ∧ A ≠ Dm
  | .and C E => ObjCC C ∨ ObjCC E
  | .or C E => ObjCC C ∧ ObjCC E
  | .ex (.name _) _ => True
  | .ex (.inv r) _ => ¬ U r
  | _ => False

/-- The sort axioms of `sorts.rs`, by shape, for forced data. -/
def SortAxR : Axiom CN RN → Prop
  | .sub C E => (E = .not (.atom Dm) ∧ ObjC Dm U Dn C) ∨
      (E = .bot ∧ ∃ C', (C = .and C' (.atom Dm) ∨ C = .and (.atom Dm) C') ∧ ObjC Dm U Dn C') ∨
      (E = .atom Dm ∧ DatC Dm U Dn C) ∨ (C = .top ∧ ∃ u, U u ∧ E = .all (.name u) (.atom Dm))
  | .rsub _ _ => False

/-- No role. -/
def RoleFree : GConcept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .not C => RoleFree C
  | .and C E => RoleFree C ∧ RoleFree E
  | .or C E => RoleFree C ∧ RoleFree E
  | _ => False

/-- A datatype clause: a role-free inclusion. -/
def DtAx : Axiom CN RN → Prop
  | .sub C E => RoleFree C ∧ RoleFree E
  | .rsub _ _ => False

/-- The clause holds at a point labelled `L`. -/
def PtHolds (L : CN → Prop) : Axiom CN RN → Prop
  | .sub C E => gext (⟨fun A _ => L A, fun _ _ _ => False⟩ : DInterp CN RN Unit) C () →
      gext (⟨fun A _ => L A, fun _ _ _ => False⟩ : DInterp CN RN Unit) E ()
  | .rsub _ _ => True

/-- A data range at polarity `p`: datatype names only, those at negative
polarity in `Neg`. -/
def DPol : Bool → GConcept CN RN → Prop
  | _, .top => True
  | _, .bot => True
  | p, .atom A => Dn A ∧ (p = false → Neg A)
  | p, .not C => DPol (!p) C
  | p, .and C E => DPol p C ∧ DPol p E
  | p, .or C E => DPol p C ∧ DPol p E
  | _, .ex _ _ => False
  | _, .all _ _ => False

/-- An object concept at polarity `p`: under a data role only data ranges. -/
def Shape : Bool → GConcept CN RN → Prop
  | _, .top => True
  | _, .bot => True
  | _, .atom _ => True
  | p, .not C => Shape (!p) C
  | p, .and C E => Shape p C ∧ Shape p E
  | p, .or C E => Shape p C ∧ Shape p E
  | p, .ex R C => (U (rb R) → ∀ u, R = .name u → DPol Dn Neg p C) ∧ (¬ U (rb R) → Shape p C)
  | p, .all R C => (U (rb R) → ∀ u, R = .name u → DPol Dn Neg p C) ∧ (¬ U (rb R) → Shape p C)

/-- A data range (NNF) at polarity `p`: datatype names, those at negative
polarity in `Neg`. -/
def DPolC : Bool → Concept CN RN → Prop
  | _, .top => True
  | _, .bot => True
  | p, .atom A => Dn A ∧ (p = false → Neg A)
  | p, .natom A => Dn A ∧ (p = true → Neg A)
  | p, .and C E => DPolC p C ∧ DPolC p E
  | p, .or C E => DPolC p C ∧ DPolC p E
  | _, .ex _ _ => False
  | _, .all _ _ => False

/-- Number restrictions: on object roles over data-free concepts, or (since
the fiftieth session) **counted data roles**: `Functional(u)`, `≤ n u.F` and
`≥ n u.F ⊑ A` with `F` a data range at negative polarity, `≥ n u.F` with
`n ≤ 1` (collapsing data nodes onto values never raises a count of values
above the count of nodes, and an at-least of at most one needs no two
distinct values). -/
def XR : CAxG CN RN → Prop
  | .atLeast n A r C => CFree U Dn A ∧ ObjCC Dm U Dn A ∧
      ((¬ U (rb r) ∧ CFree U Dn C) ∨ (∃ u, r = .name u ∧ U u ∧ n ≤ 1 ∧ DPolC Dn Neg true C))
  | .atMost _ A r C => CFree U Dn A ∧
      ((¬ U (rb r) ∧ CFree U Dn C) ∨ (∃ u, r = .name u ∧ U u ∧ DPolC Dn Neg false C))
  | .atLeastRec n r C A => CFree U Dn A ∧ 1 ≤ n ∧
      ((¬ U (rb r) ∧ CFree U Dn C) ∨ (∃ u, r = .name u ∧ U u ∧ DPolC Dn Neg false C))
  | .func r => ¬ U (rb r) ∨ ∃ u, r = .name u ∧ U u

/-- Role inclusions between object roles, or between data roles in the same
direction. -/
def RbPair (p : RSym RN × RSym RN) : Prop :=
  (¬ U (rbS p.1) ∧ ¬ U (rbS p.2)) ∨ (∃ a b, U a ∧ U b ∧ (p = (.inl a, .inl b) ∨ p = (.inr a, .inr b)))

/-- **The source has no counted data and its data ranges have the right
polarity.** -/
def ShapeOK (s : SrcX CN RN Ind) : Prop :=
  (∀ ax ∈ s.src.base.O, match ax with
    | .sub C E => Shape U Dn Neg false C ∧ Shape U Dn Neg true E
    | .rsub P Q => ¬ U (rb P) ∧ ¬ U (rb Q)) ∧
  (∀ ax ∈ s.src.base.X, XR Dm U Dn Neg ax) ∧ (∀ p ∈ s.src.base.Rb.sub, RbPair U p) ∧
  (∀ p ∈ s.src.base.Rb.chain, ¬ U (rbS p.1) ∧ ¬ U (rbS p.2.1) ∧ ¬ U (rbS p.2.2)) ∧
  (∀ p ∈ s.src.base.Ab.cas, Shape U Dn Neg true p.1) ∧ (∀ p ∈ s.src.base.Ab.ras, ¬ U (rb p.1)) ∧
  s.selfs = []

/-- **`s'` is KM's sorted form of `s`, for forced data.** -/
structure SortedOfR (Om : CN) (nom : Ind → CN) (DT : List (Axiom CN RN)) (s s' : SrcX CN RN Ind) :
    Prop where
  o1 : ∀ ax ∈ s.src.base.O, ax ∈ s'.src.base.O ∨ relax Dm ax ∈ s'.src.base.O
  o2 : ∀ ax ∈ s'.src.base.O, (ax ∈ s.src.base.O ∧
      ((∃ C E, ax = .sub C E ∧ ObjC Dm U Dn C) ∨ (∃ P Q, ax = .rsub P Q) ∨ ax ∈ DT)) ∨
    (∃ ax0 ∈ s.src.base.O, ax = relax Dm ax0) ∨ SortAxR Dm U Dn ax
  dt : ∀ ax ∈ DT, ax ∈ s.src.base.O ∧ DtAx ax
  dtk : ∀ ax ∈ DT, ax ∈ s'.src.base.O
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
  dom : ∀ r : RN, Axiom.sub (.and (.atom Dm) (.ex (.name r) .top)) .bot ∈ s'.src.base.O
  rng : ∀ r : RN, ¬ U r → Axiom.sub (.and (.atom Dm) (.ex (.inv r) .top)) .bot ∈ s'.src.base.O
  drng : ∀ r : RN, U r → Axiom.sub .top (.all (.name r) (.atom Dm)) ∈ s'.src.base.O
  dts : ∀ N, Dn N → Axiom.sub (.atom N) (.atom Dm) ∈ s'.src.base.O
  pin : ∀ a : Ind, Pinned Dm nom s' a
  freshD : FreshS Dm nom s
  freshO : FreshS Om nom s
  marks : ¬ Dn Om ∧ ¬ Dn Dm ∧ Om ≠ Dm
  nomD : ∀ o ∈ s.src.base.S, ¬ Dn (nom o)
  shape : ShapeOK Dm U Dn Neg s

end Defs

/-- **The datatype map realizes every label set the datatype clauses allow.** -/
def Realize (Dn Neg : CN → Prop) (dtI : CN → V → Prop) (DT : List (Axiom CN RN)) : Prop :=
  ∀ L : CN → Prop, (∀ ax ∈ DT, PtHolds L ax) →
    ∃ v, (∀ N, Dn N → L N → dtI N v) ∧ ∀ N, Neg N → dtI N v → L N

/-- **The datatype clauses hold of every value.** -/
def DtSound (Dn : CN → Prop) (dtI : CN → V → Prop) (DT : List (Axiom CN RN)) : Prop :=
  ∀ ax ∈ DT, ∀ v, PtHolds (fun N => Dn N ∧ dtI N v) ax

/-! ## A real model gives a model of the sorted source -/

section Fill

variable {Obj : Type} {Dm Om : CN} {U : RN → Prop} {Dn : CN → Prop}

/-- Values and objects as `sorts.rs` reads them. -/
def SortedI (Dm : CN) (U : RN → Prop) (Dn : CN → Prop) (K : DInterp CN RN (Obj ⊕ V)) : Prop :=
  (∀ A x, (Dn A ∨ A = Dm) → ¬ K.conc A (.inl x)) ∧ (∀ A v, ¬ Dn A → A ≠ Dm → ¬ K.conc A (.inr v)) ∧
    (∀ r v e, ¬ K.role r (.inr v) e) ∧ (∀ r e v, K.role r e (.inr v) → U r) ∧
    (∀ r e x, K.role r e (.inl x) → ¬ U r) ∧ ∀ v, K.conc Dm (.inr v)

theorem objC_false {K : DInterp CN RN (Obj ⊕ V)} (hK : SortedI Dm U Dn K) :
    ∀ C : GConcept CN RN, ObjC Dm U Dn C → ∀ v, ¬ gext K C (.inr v) := by
  intro C
  induction C with
  | bot => intro _ v h; exact h
  | atom A => intro h v h'; exact hK.2.1 A v h.1 h.2 h'
  | and C E ih1 ih2 =>
    intro h v h'
    rcases h with h | h
    · exact ih1 h v h'.1
    · exact ih2 h v h'.2
  | or C E ih1 ih2 =>
    intro h v h'
    rcases h' with h' | h'
    · exact ih1 h.1 v h'
    · exact ih2 h.2 v h'
  | ex R C _ =>
    intro h v h'
    obtain ⟨e, he, -⟩ := h'
    cases R with
    | name r => exact hK.2.2.1 r v e he
    | inv r => exact h (hK.2.2.2.1 r e v he)
  | top => intro h; exact h.elim
  | not C _ => intro h; exact h.elim
  | all R C _ => intro h; cases R <;> exact h.elim

theorem datC_false {K : DInterp CN RN (Obj ⊕ V)} (hK : SortedI Dm U Dn K) :
    ∀ C : GConcept CN RN, DatC Dm U Dn C → ∀ x, ¬ gext K C (.inl x) := by
  intro C
  induction C with
  | bot => intro _ x h; exact h
  | atom A => intro h x h'; exact hK.1 A x h h'
  | and C E ih1 ih2 =>
    intro h x h'
    rcases h with h | h
    · exact ih1 h x h'.1
    · exact ih2 h x h'.2
  | or C E ih1 ih2 =>
    intro h x h'
    rcases h' with h' | h'
    · exact ih1 h.1 x h'
    · exact ih2 h.2 x h'
  | ex R C _ =>
    intro h x h'
    obtain ⟨e, he, -⟩ := h'
    cases R with
    | name r => exact h.elim
    | inv r => exact hK.2.2.2.2.1 r e x he h
  | top => intro h; exact h.elim
  | not C _ => intro h; exact h.elim
  | all R C _ => intro h; cases R <;> exact h.elim

theorem objCC_false {K : DInterp CN RN (Obj ⊕ V)} (hK : SortedI Dm U Dn K) :
    ∀ C : Concept CN RN, ObjCC Dm U Dn C → ∀ v, ¬ ext K C (.inr v) := by
  intro C
  induction C with
  | bot => intro _ v h; exact h
  | atom A => intro h v h'; exact hK.2.1 A v h.1 h.2 h'
  | and C E ih1 ih2 =>
    intro h v h'
    rcases h with h | h
    · exact ih1 h v h'.1
    · exact ih2 h v h'.2
  | or C E ih1 ih2 =>
    intro h v h'
    rcases h' with h' | h'
    · exact ih1 h.1 v h'
    · exact ih2 h.2 v h'
  | ex R C _ =>
    intro h v h'
    obtain ⟨e, he, -⟩ := h'
    cases R with
    | name r => exact hK.2.2.1 r v e he
    | inv r => exact h (hK.2.2.2.1 r e v he)
  | top => intro h; exact h.elim
  | natom A => intro h; exact h.elim
  | all R C _ => intro h; cases R <;> exact h.elim

/-- No successor of a value through an object role. -/
theorem no_succ_val {K : DInterp CN RN (Obj ⊕ V)} (hK : SortedI Dm U Dn K) {R : Role RN}
    (hR : ¬ U (rb R)) (v : V) (e : Obj ⊕ V) : ¬ evalR K R (.inr v) e := by
  cases R with
  | name r => exact hK.2.2.1 r v e
  | inv r => exact fun h => hR (hK.2.2.2.1 r e v h)

theorem gext_pt {K : DInterp CN RN (Obj ⊕ V)} {v : V} {L : CN → Prop}
    (hL : ∀ A, A ≠ Dm → A ≠ Om → (K.conc A (.inr v) ↔ L A)) :
    ∀ C : GConcept CN RN, RoleFree C → GNo Dm C → GNo Om C →
      (gext K C (.inr v) ↔ gext (⟨fun A _ => L A, fun _ _ _ => False⟩ : DInterp CN RN Unit) C ()) := by
  intro C
  induction C with
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | atom A => intro _ h1 h2; exact hL A h1 h2
  | not C ih => intro h h1 h2; simp only [gext]; rw [ih h h1 h2]
  | and C E ih1 ih2 => intro h h1 h2; simp only [gext]; rw [ih1 h.1 h1.1 h2.1, ih2 h.2 h1.2 h2.2]
  | or C E ih1 ih2 => intro h h1 h2; simp only [gext]; rw [ih1 h.1 h1.1 h2.1, ih2 h.2 h1.2 h2.2]
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

variable (dtI : CN → V → Prop) (nom : Ind → CN)

/-- The model of the sorted source: `Dm` the values, `Om` the objects. -/
def fillR (Dm Om : CN) (R : DInterp CN RN (Obj ⊕ V)) : DInterp CN RN (Obj ⊕ V) :=
  setC Om (fun e => ∃ x, e = .inl x) (setC Dm (fun e => ∃ v, e = .inr v) R)

theorem fillR_conc {R : DInterp CN RN (Obj ⊕ V)} {A : CN} (hD : A ≠ Dm) (hO : A ≠ Om) (e : Obj ⊕ V) :
    (fillR Dm Om R).conc A e ↔ R.conc A e :=
  (setC_conc hO e).trans (setC_conc hD e)

theorem fillR_sorted {R : DInterp CN RN (Obj ⊕ V)} (hR : RealI U Dn dtI R) (hm : ¬ Dn Om ∧ ¬ Dn Dm ∧ Om ≠ Dm) :
    SortedI Dm U Dn (fillR Dm Om R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A x hA h
    have hAO : A ≠ Om := by
      rintro rfl; rcases hA with hA | hA
      · exact hm.1 hA
      · exact hm.2.2 hA
    have h' := (setC_conc hAO _).1 h
    rcases hA with hA | rfl
    · by_cases hAD : A = Dm
      · subst hAD; exact hm.2.1 hA
      · exact hR.1 A x hA ((setC_conc hAD _).1 h')
    · rcases h' with ⟨-, v, hv⟩ | ⟨hne, -⟩
      · cases hv
      · exact hne rfl
  · intro A v hA hAD h
    rcases h with ⟨rfl, x, hx⟩ | ⟨hAO, h⟩
    · cases hx
    · exact hA ((hR.2.1 A v).1 ((setC_conc hAD _).1 h)).1
  · intro r v e h
    obtain ⟨-, h2⟩ := hR.2.2 r _ _ h
    by_cases hU : U r
    · obtain ⟨x, w, hx, -⟩ := (hR.2.2 r _ _ h).2 hU; cases hx
    · obtain ⟨x, y, hx, -⟩ := (hR.2.2 r _ _ h).1 hU; cases hx
  · intro r e v h
    by_contra hU
    obtain ⟨x, y, -, hy⟩ := (hR.2.2 r _ _ h).1 hU; cases hy
  · intro r e x h hU
    obtain ⟨y, w, -, hw⟩ := (hR.2.2 r _ _ h).2 hU; cases hw
  · intro v
    exact (setC_conc (Ne.symm hm.2.2) _).2 (Or.inl ⟨rfl, v, rfl⟩)

/-- **A real model of `s` is a model of KM's sorted source.** -/
theorem fmodelX_of_real {Neg : CN → Prop} {DT : List (Axiom CN RN)} {s s' : SrcX CN RN Ind}
    (h : SortedOfR Dm U Dn Neg Om nom DT s s') (hds : DtSound Dn dtI DT)
    {R : DInterp CN RN (Obj ⊕ V)} {ind : Ind → Obj} (hR : RealI U Dn dtI R) (hm : FModelR nom R ind s) :
    FModelX nom (fillR Dm Om R) (fun a => .inl (ind a)) s' := by
  have hK := fillR_sorted dtI hR h.marks
  obtain ⟨hO, hX, hRb, hc, hr, hN, hn, hd, hsa, hs⟩ := hm
  obtain ⟨fOD, fXD, fcD, fSD, -⟩ := h.freshD
  obtain ⟨fOO, fXO, fcO, fSO, -⟩ := h.freshO
  have gE : ∀ C : GConcept CN RN, GNo Dm C → GNo Om C → ∀ e,
      gext (fillR Dm Om R) C e ↔ gext R C e := fun C h1 h2 e =>
    (gext_set _ C h2 e).trans (gext_set R C h1 e)
  have cE : ∀ C : Concept CN RN, CNo Dm C → CNo Om C → ∀ e,
      ext (fillR Dm Om R) C e ↔ ext R C e := fun C h1 h2 e =>
    (ext_set _ C h2 e).trans (ext_set R C h1 e)
  have aE : ∀ {n : ℕ} {r : Role RN} {C : Concept CN RN}, CNo Dm C → CNo Om C → ∀ e,
      ALS (fillR Dm Om R) n r C e ↔ ALS R n r C e := fun h1 h2 e =>
    (als_set _ h2 e).trans (als_set R h1 e)
  have hDmI : ∀ v, (fillR Dm Om R).conc Dm (.inr v) := hK.2.2.2.2.2
  have hDmO : ∀ x, ¬ (fillR Dm Om R).conc Dm (.inl x) := fun x => hK.1 Dm x (Or.inr rfl)
  -- an axiom of `s` holds at objects
  have hobj : ∀ ax ∈ s.src.base.O, ∀ C E, ax = Axiom.sub C E → ∀ x,
      gext (fillR Dm Om R) C (.inl x) → gext (fillR Dm Om R) E (.inl x) := by
    intro ax hax C E hce x hC
    subst hce
    have h1 := hO _ hax
    obtain ⟨d1, d2⟩ := fOD _ hax
    obtain ⟨o1, o2⟩ := fOO _ hax
    exact (gE E d2 o2 _).2 (h1 x ((gE C d1 o1 _).1 hC))
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, by rw [h.rb]; exact hRb⟩, ?_, ?_, fun t ht => by simp at ht⟩, ?_, ?_, ?_⟩,
    ?_⟩, ?_⟩
  · intro ax hax
    rcases h.o2 ax hax with ⟨hax0, hk⟩ | ⟨ax0, hax0, rfl⟩ | hso
    · cases ax with
      | sub C E =>
        intro e hC
        cases e with
        | inl x => exact hobj _ hax0 C E rfl x hC
        | inr v =>
          rcases hk with ⟨C', E', he, hoc⟩ | ⟨P, Q, he⟩ | hdt
          · cases he; exact (objC_false hK _ hoc v hC).elim
          · cases he
          · obtain ⟨-, hrf1, hrf2⟩ := (h.dt _ hdt)
            obtain ⟨d1, d2⟩ := fOD _ hax0
            obtain ⟨o1, o2⟩ := fOO _ hax0
            have hL : ∀ A, A ≠ Dm → A ≠ Om → ((fillR Dm Om R).conc A (.inr v) ↔ Dn A ∧ dtI A v) :=
              fun A h1 h2 => (fillR_conc h1 h2 _).trans (hR.2.1 A v)
            exact (gext_pt hL E hrf2 d2 o2).2 (hds _ hdt v ((gext_pt hL C hrf1 d1 o1).1 hC))
      | rsub P Q =>
        intro d e hPe
        exact hO _ hax0 d e hPe
    · cases ax0 with
      | sub C E =>
        intro e hC
        cases e with
        | inl x => exact Or.inl (hobj _ hax0 C E rfl x hC)
        | inr v => exact Or.inr (hDmI v)
      | rsub P Q => exact hO _ hax0
    · cases ax with
      | sub C E =>
        intro e hC
        rcases hso with ⟨rfl, hoc⟩ | ⟨rfl, C', hC', hoc⟩ | ⟨rfl, hdc⟩ | ⟨rfl, u, hu, rfl⟩
        · cases e with
          | inl x => exact hDmO x
          | inr v => exact (objC_false hK C hoc v hC).elim
        · cases e with
          | inl x =>
            rcases hC' with rfl | rfl
            · exact hDmO x hC.2
            · exact hDmO x hC.1
          | inr v =>
            rcases hC' with rfl | rfl
            · exact objC_false hK C' hoc v hC.1
            · exact objC_false hK C' hoc v hC.2
        · cases e with
          | inl x => exact (datC_false hK C hdc x hC).elim
          | inr v => exact hDmI v
        · intro f hf
          cases f with
          | inl x => exact (hK.2.2.2.2.1 u e x hf hu).elim
          | inr v => exact hDmI v
      | rsub P Q => exact hso.elim
  · intro ax hax
    rw [h.x] at hax
    have hx := hX ax hax
    have hxr := h.shape.2.1 ax hax
    have dx := fXD ax hax
    have ox := fXO ax hax
    -- no successor from a value along the role of a number restriction
    have nsv : ∀ r : Role RN, (¬ U (rb r) ∨ ∃ u, r = .name u ∧ U u) → ∀ v e,
        ¬ evalR (fillR Dm Om R) r (.inr v) e := by
      rintro r (hr | ⟨u, rfl, -⟩) v e
      · exact no_succ_val hK hr v e
      · exact hK.2.2.1 u v e
    cases ax with
    | atLeast n A r C =>
      intro e hA
      cases e with
      | inl x => exact (aE dx.2 ox.2 _).2 (hx x ((cE A dx.1 ox.1 _).1 hA))
      | inr v => exact (objCC_false hK A hxr.2.1 v hA).elim
    | atMost n A r C =>
      intro e hA hc'
      cases e with
      | inl x => exact hx x ((cE A dx.1 ox.1 _).1 hA) ((aE dx.2 ox.2 _).1 hc')
      | inr v =>
        obtain ⟨f, -, hf⟩ := hc'
        refine nsv r ?_ v _ (hf ⟨0, by omega⟩).1
        rcases hxr.2 with ⟨h1, -⟩ | ⟨u, hu, hU, -⟩
        · exact Or.inl h1
        · exact Or.inr ⟨u, hu, hU⟩
    | atLeastRec n r C A =>
      intro e hc'
      cases e with
      | inl x => exact (cE A dx.1 ox.1 _).2 (hx x ((aE dx.2 ox.2 _).1 hc'))
      | inr v =>
        obtain ⟨f, -, hf⟩ := hc'
        refine (nsv r ?_ v _ (hf ⟨0, hxr.2.1⟩).1).elim
        rcases hxr.2.2 with ⟨h1, -⟩ | ⟨u, hu, hU, -⟩
        · exact Or.inl h1
        · exact Or.inr ⟨u, hu, hU⟩
    | func r =>
      intro e e₁ e₂ h₁ h₂
      cases e with
      | inl x => exact hx x e₁ e₂ h₁ h₂
      | inr v => exact (nsv r hxr v _ h₁).elim
  · intro p hp
    rcases h.cas2 p hp with h0 | h0
    · exact (gE p.1 (fcD p h0) (fcO p h0) _).2 (hc p h0)
    · rw [h0]; exact Or.inl ⟨rfl, _, rfl⟩
  · intro p hp; rw [h.ras] at hp; exact hr p hp
  · intro o ho e
    rw [h.S] at ho
    rw [fillR_conc (fSD o ho) (fSO o ho)]
    cases e with
    | inl x =>
      rw [hN o ho x]
      exact ⟨fun h => h ▸ rfl, fun h => Sum.inl.inj h⟩
    | inr v =>
      rw [hR.2.1]
      exact ⟨fun h' => (h.nomD o ho h'.1).elim, fun h' => by cases h'⟩
  · intro p hp; rw [h.negs] at hp; exact hn p hp
  · intro p hp heq; rw [h.diffs] at hp; exact hd p hp (Sum.inl.inj heq)
  · intro p hp; rw [h.sames] at hp; exact congrArg Sum.inl (hsa p hp)
  · intro x hx; rw [h.selfs, hs] at hx; simp at hx

end Fill

/-! ## A model of the sorted source gives a real model -/

section Restrict

variable {D : Type} {Dm : CN} {U : RN → Prop} {Dn : CN → Prop} (dtI : CN → V → Prop)
  (M : DInterp CN RN D)

/-- The `Dm` elements. -/
abbrev DatD (Dm : CN) (M : DInterp CN RN D) := {d : D // M.conc Dm d}

/-- Concepts of the real model. -/
def rC (Dm : CN) (Dn : CN → Prop) (dtI : CN → V → Prop) (M : DInterp CN RN D) :
    CN → ObjD Dm M ⊕ V → Prop
  | A, .inl x => M.conc A x.1
  | A, .inr v => Dn A ∧ dtI A v

/-- Roles of the real model: each data node replaced by its value. -/
def rR (Dm : CN) (U : RN → Prop) (M : DInterp CN RN D) (val : DatD Dm M → V) :
    RN → ObjD Dm M ⊕ V → ObjD Dm M ⊕ V → Prop
  | r, .inl x, .inl y => ¬ U r ∧ M.role r x.1 y.1
  | r, .inl x, .inr v => U r ∧ ∃ d : DatD Dm M, M.role r x.1 d.1 ∧ val d = v
  | _, .inr _, _ => False

def realR (Dm : CN) (U : RN → Prop) (Dn : CN → Prop) (val : DatD Dm M → V) :
    DInterp CN RN (ObjD Dm M ⊕ V) :=
  ⟨rC Dm Dn dtI M, rR Dm U M val⟩

variable {M} {val : DatD Dm M → V}

theorem rR_cases {r : RN} {d e : ObjD Dm M ⊕ V} (h : rR Dm U M val r d e) :
    (∃ x y, d = .inl x ∧ e = .inl y ∧ ¬ U r ∧ M.role r x.1 y.1) ∨
      (∃ (x : ObjD Dm M) (dd : DatD Dm M), d = .inl x ∧ e = .inr (val dd) ∧ U r ∧ M.role r x.1 dd.1) := by
  rcases d with x | v
  · rcases e with y | w
    · exact Or.inl ⟨x, y, rfl, rfl, h.1, h.2⟩
    · obtain ⟨hU, dd, hdd, rfl⟩ := h
      exact Or.inr ⟨x, dd, rfl, rfl, hU, hdd⟩
  · exact h.elim

/-- What `M` must satisfy: the sort axioms of `s'`, read semantically. -/
structure MSorts (Dm : CN) (U : RN → Prop) (Dn : CN → Prop) (M : DInterp CN RN D) : Prop where
  cl : DataSortX.Closed U Dm M
  dom : ∀ r d e, M.role r d e → ¬ M.conc Dm d
  drng : ∀ r, U r → ∀ d e, M.role r d e → M.conc Dm e
  dts : ∀ N d, Dn N → M.conc N d → M.conc Dm d

theorem evalR_ob {hM : MSorts Dm U Dn M} {R : Role RN} (hR : ¬ U (rb R)) (x : ObjD Dm M)
    (e : ObjD Dm M ⊕ V) : evalR (realR dtI M Dm U Dn val) R (.inl x) e ↔
      ∃ y : ObjD Dm M, e = .inl y ∧ evalR M R x.1 y.1 := by
  cases R with
  | name r =>
    show rR Dm U M val r (.inl x) e ↔ _
    constructor
    · intro h
      rcases rR_cases h with ⟨x', y, hx, rfl, -, hr⟩ | ⟨x', dd, -, -, hU, -⟩
      · cases hx; exact ⟨y, rfl, hr⟩
      · exact (hR hU).elim
    · rintro ⟨y, rfl, hy⟩; exact ⟨hR, hy⟩
  | inv r =>
    show rR Dm U M val r e (.inl x) ↔ _
    constructor
    · intro h
      rcases rR_cases h with ⟨y, x', rfl, hx, -, hr⟩ | ⟨y, dd, -, hx, -, -⟩
      · cases hx; exact ⟨y, rfl, hr⟩
      · cases hx
    · rintro ⟨y, rfl, hy⟩; exact ⟨hR, hy⟩

theorem ext_real (hM : MSorts Dm U Dn M) :
    ∀ C : Concept CN RN, CFree U Dn C → ∀ x : ObjD Dm M,
      ext (realR dtI M Dm U Dn val) C (.inl x) ↔ ext M C x.1 := by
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
    · rintro ⟨e, he, hc⟩
      obtain ⟨y, rfl, hy⟩ := (evalR_ob dtI (hM := hM) h.1 x e).1 he
      exact ⟨y.1, hy, (ih h.2 y).1 hc⟩
    · rintro ⟨e, he, hc⟩
      let y : ObjD Dm M := ⟨e, closed_evalR hM.cl h.1 he⟩
      exact ⟨.inl y, (evalR_ob dtI (hM := hM) h.1 x _).2 ⟨y, rfl, he⟩, (ih h.2 y).2 hc⟩
  | all R C ih =>
    intro h x; simp only [ext]
    constructor
    · intro hA e he
      let y : ObjD Dm M := ⟨e, closed_evalR hM.cl h.1 he⟩
      exact (ih h.2 y).1 (hA _ ((evalR_ob dtI (hM := hM) h.1 x _).2 ⟨y, rfl, he⟩))
    · intro hA e he
      obtain ⟨y, rfl, hy⟩ := (evalR_ob dtI (hM := hM) h.1 x e).1 he
      exact (ih h.2 y).2 (hA y.1 hy)

theorem als_real (hM : MSorts Dm U Dn M) {n : ℕ} {r : Role RN} {C : Concept CN RN} (hr : ¬ U (rb r))
    (hC : CFree U Dn C) (x : ObjD Dm M) :
    ALS (realR dtI M Dm U Dn val) n r C (.inl x) ↔ ALS M n r C x.1 := by
  constructor
  · rintro ⟨f, hf, h⟩
    have : ∀ i, ∃ y : ObjD Dm M, f i = .inl y ∧ evalR M r x.1 y.1 ∧ ext M C y.1 := by
      intro i
      obtain ⟨y, hy, hry⟩ := (evalR_ob dtI (hM := hM) hr x (f i)).1 (h i).1
      have hc := (h i).2
      rw [hy] at hc
      exact ⟨y, hy, hry, (ext_real dtI hM C hC y).1 hc⟩
    choose g hg using this
    refine ⟨fun i => (g i).1, fun i j hij => hf ?_, fun i => ⟨(hg i).2.1, (hg i).2.2⟩⟩
    rw [(hg i).1, (hg j).1, Subtype.ext hij]
  · rintro ⟨f, hf, h⟩
    let g : Fin n → ObjD Dm M := fun i => ⟨f i, closed_evalR hM.cl hr (h i).1⟩
    refine ⟨fun i => .inl (g i), fun i j hij => hf (congrArg Subtype.val (Sum.inl.inj hij)),
      fun i => ⟨(evalR_ob dtI (hM := hM) hr x _).2 ⟨g i, rfl, (h i).1⟩, (ext_real dtI hM C hC (g i)).2 (h i).2⟩⟩

variable {Neg : CN → Prop}

/-- The value of a data node carries its labels, and its `Neg` names only
when they are labels. -/
def Realizes (Dn Neg : CN → Prop) (dtI : CN → V → Prop) (M : DInterp CN RN D) (val : DatD Dm M → V) :
    Prop :=
  ∀ d : DatD Dm M, (∀ N, Dn N → M.conc N d.1 → dtI N (val d)) ∧ ∀ N, Neg N → dtI N (val d) → M.conc N d.1

theorem dat_mono (hv : Realizes Dn Neg dtI M val) (d : DatD Dm M) :
    ∀ (F : GConcept CN RN) (p : Bool), DPol Dn Neg p F →
      (p = true → gext M F d.1 → gext (realR dtI M Dm U Dn val) F (.inr (val d))) ∧
        (p = false → gext (realR dtI M Dm U Dn val) F (.inr (val d)) → gext M F d.1) := by
  intro F
  induction F with
  | top => intro p _; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | bot => intro p _; exact ⟨fun _ h => h, fun _ h => h⟩
  | atom A =>
    intro p h
    refine ⟨fun _ hA => ⟨h.1, (hv d).1 A h.1 hA⟩, fun hp hA => (hv d).2 A (h.2 hp) hA.2⟩
  | not C ih =>
    intro p h
    have ih' := ih (!p) h
    cases p
    · exact ⟨fun e => absurd e (by decide), fun _ hn hc => hn (ih'.1 rfl hc)⟩
    · exact ⟨fun _ hn hc => hn (ih'.2 rfl hc), fun e => absurd e (by decide)⟩
  | and C E ih1 ih2 =>
    intro p h
    have h1 := ih1 p h.1
    have h2 := ih2 p h.2
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or C E ih1 ih2 =>
    intro p h
    have h1 := ih1 p h.1
    have h2 := ih2 p h.2
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | ex R C _ => intro p h; exact h.elim
  | all R C _ => intro p h; exact h.elim

theorem obj_mono (hM : MSorts Dm U Dn M) (hv : Realizes Dn Neg dtI M val) :
    ∀ (C : GConcept CN RN) (p : Bool), Shape U Dn Neg p C → ∀ x : ObjD Dm M,
      (p = true → gext M C x.1 → gext (realR dtI M Dm U Dn val) C (.inl x)) ∧
        (p = false → gext (realR dtI M Dm U Dn val) C (.inl x) → gext M C x.1) := by
  intro C
  induction C with
  | top => intro p _ x; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | bot => intro p _ x; exact ⟨fun _ h => h, fun _ h => h⟩
  | atom A => intro p _ x; exact ⟨fun _ h => h, fun _ h => h⟩
  | not C ih =>
    intro p h x
    have ih' := ih (!p) h x
    cases p
    · exact ⟨fun e => absurd e (by decide), fun _ hn hc => hn (ih'.1 rfl hc)⟩
    · exact ⟨fun _ hn hc => hn (ih'.2 rfl hc), fun e => absurd e (by decide)⟩
  | and C E ih1 ih2 =>
    intro p h x
    have h1 := ih1 p h.1 x
    have h2 := ih2 p h.2 x
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or C E ih1 ih2 =>
    intro p h x
    have h1 := ih1 p h.1 x
    have h2 := ih2 p h.2 x
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | ex R C ih =>
    intro p h x
    by_cases hU : U (rb R)
    · cases R with
      | name u =>
        have hF := h.1 hU u rfl
        refine ⟨fun hp ⟨e, he, hc⟩ => ?_, fun hp ⟨e, he, hc⟩ => ?_⟩
        · let dd : DatD Dm M := ⟨e, hM.drng u hU _ _ he⟩
          exact ⟨.inr (val dd), ⟨hU, dd, he, rfl⟩, (dat_mono dtI hv dd C p hF).1 hp hc⟩
        · rcases rR_cases he with ⟨-, y, -, rfl, hU', -⟩ | ⟨x', dd, hx, rfl, -, hr⟩
          · exact (hU' hU).elim
          · cases hx
            exact ⟨dd.1, hr, (dat_mono dtI hv dd C p hF).2 hp hc⟩
      | inv u =>
        refine ⟨fun _ ⟨e, he, _⟩ => (x.2 (hM.drng u hU _ _ he)).elim, fun _ ⟨e, he, _⟩ => ?_⟩
        rcases rR_cases he with ⟨-, y, -, hy, hU', -⟩ | ⟨-, dd, -, hy, -, -⟩
        · exact (hU' hU).elim
        · cases hy
    · have hS := h.2 hU
      refine ⟨fun hp ⟨e, he, hc⟩ => ?_, fun hp ⟨e, he, hc⟩ => ?_⟩
      · let y : ObjD Dm M := ⟨e, closed_evalR hM.cl hU he⟩
        exact ⟨.inl y, (evalR_ob dtI (hM := hM) hU x _).2 ⟨y, rfl, he⟩, (ih p hS y).1 hp hc⟩
      · obtain ⟨y, rfl, hy⟩ := (evalR_ob dtI (hM := hM) hU x e).1 he
        exact ⟨y.1, hy, (ih p hS y).2 hp hc⟩
  | all R C ih =>
    intro p h x
    by_cases hU : U (rb R)
    · cases R with
      | name u =>
        have hF := h.1 hU u rfl
        refine ⟨fun hp hA e he => ?_, fun hp hA e he => ?_⟩
        · rcases rR_cases he with ⟨-, y, -, rfl, hU', -⟩ | ⟨x', dd, hx, rfl, -, hr⟩
          · exact (hU' hU).elim
          · cases hx
            exact (dat_mono dtI hv dd C p hF).1 hp (hA dd.1 hr)
        · let dd : DatD Dm M := ⟨e, hM.drng u hU _ _ he⟩
          exact (dat_mono dtI hv dd C p hF).2 hp (hA (.inr (val dd)) ⟨hU, dd, he, rfl⟩)
      | inv u =>
        refine ⟨fun _ _ e he => ?_, fun _ _ e he => (x.2 (hM.drng u hU _ _ he)).elim⟩
        rcases rR_cases he with ⟨-, y, -, hy, hU', -⟩ | ⟨-, dd, -, hy, -, -⟩
        · exact (hU' hU).elim
        · cases hy
    · have hS := h.2 hU
      refine ⟨fun hp hA e he => ?_, fun hp hA e he => ?_⟩
      · obtain ⟨y, rfl, hy⟩ := (evalR_ob dtI (hM := hM) hU x e).1 he
        exact (ih p hS y).1 hp (hA y.1 hy)
      · let y : ObjD Dm M := ⟨e, closed_evalR hM.cl hU he⟩
        exact (ih p hS y).2 hp (hA _ ((evalR_ob dtI (hM := hM) hU x _).2 ⟨y, rfl, he⟩))

/-- `dat_mono` for data ranges in negation normal form (number-restriction
fillers). -/
theorem datc_mono (hv : Realizes Dn Neg dtI M val) (d : DatD Dm M) :
    ∀ (F : Concept CN RN) (p : Bool), DPolC Dn Neg p F →
      (p = true → ext M F d.1 → ext (realR dtI M Dm U Dn val) F (.inr (val d))) ∧
        (p = false → ext (realR dtI M Dm U Dn val) F (.inr (val d)) → ext M F d.1) := by
  intro F
  induction F with
  | top => intro p _; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | bot => intro p _; exact ⟨fun _ h => h, fun _ h => h⟩
  | atom A =>
    intro p h
    exact ⟨fun _ hA => ⟨h.1, (hv d).1 A h.1 hA⟩, fun hp hA => (hv d).2 A (h.2 hp) hA.2⟩
  | natom A =>
    intro p h
    exact ⟨fun hp hA hA' => hA ((hv d).2 A (h.2 hp) hA'.2),
      fun _ hA hA' => hA ⟨h.1, (hv d).1 A h.1 hA'⟩⟩
  | and C E ih1 ih2 =>
    intro p h
    have h1 := ih1 p h.1
    have h2 := ih2 p h.2
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or C E ih1 ih2 =>
    intro p h
    have h1 := ih1 p h.1
    have h2 := ih2 p h.2
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | ex R C _ => intro p h; exact h.elim
  | all R C _ => intro p h; exact h.elim

/-- **Counting values never exceeds counting data nodes**: `n` distinct
values along a data role, each in a data range at negative polarity, come
from `n` distinct data nodes in that range. -/
theorem als_dat_down (hv : Realizes Dn Neg dtI M val) {u : RN} (hU : U u) {n : ℕ}
    {F : Concept CN RN} (hF : DPolC Dn Neg false F) (x : ObjD Dm M) :
    ALS (realR dtI M Dm U Dn val) n (.name u) F (.inl x) → ALS M n (.name u) F x.1 := by
  rintro ⟨f, hf, h⟩
  have : ∀ i, ∃ dd : DatD Dm M, f i = .inr (val dd) ∧ M.role u x.1 dd.1 := by
    intro i
    rcases rR_cases (h i).1 with ⟨-, -, -, -, hU', -⟩ | ⟨x', dd, hx, hfi, -, hr⟩
    · exact (hU' hU).elim
    · cases hx; exact ⟨dd, hfi, hr⟩
  choose g hg using this
  refine ⟨fun i => (g i).1, fun i j hij => hf ?_, fun i => ⟨(hg i).2, ?_⟩⟩
  · rw [(hg i).1, (hg j).1, Subtype.ext hij]
  · have hc := (h i).2
    rw [(hg i).1] at hc
    exact (datc_mono dtI hv (g i) F false hF).2 rfl hc

/-- An at-least of at most one along a data role keeps its value. -/
theorem als_dat_up (hM : MSorts Dm U Dn M) (hv : Realizes Dn Neg dtI M val) {u : RN} (hU : U u)
    {n : ℕ} (hn : n ≤ 1) {F : Concept CN RN} (hF : DPolC Dn Neg true F) (x : ObjD Dm M) :
    ALS M n (.name u) F x.1 → ALS (realR dtI M Dm U Dn val) n (.name u) F (.inl x) := by
  rintro ⟨f, -, h⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · let dd : DatD Dm M := ⟨f 0, hM.drng u hU _ _ (h 0).1⟩
    refine ⟨fun _ => .inr (val dd), fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨⟨hU, dd, (h 0).1, rfl⟩, (datc_mono dtI hv dd F true hF).1 rfl (h 0).2⟩

theorem realR_isReal (hM : MSorts Dm U Dn M) : RealI U Dn dtI (realR dtI M Dm U Dn val) := by
  refine ⟨fun A x hA h => x.2 (hM.dts A x.1 hA h), fun A v => Iff.rfl, fun r d e h => ?_⟩
  rcases rR_cases h with ⟨x, y, rfl, rfl, hU, -⟩ | ⟨x, dd, rfl, rfl, hU, -⟩
  · exact ⟨fun _ => ⟨x, y, rfl, rfl⟩, fun h' => (hU h').elim⟩
  · exact ⟨fun h' => (h' hU).elim, fun _ => ⟨x, _, rfl, rfl⟩⟩

/-- Object role symbols of the real model join objects only. -/
theorem sk_ob {q : RSym RN} (hq : ¬ U (rbS q)) {d e : ObjD Dm M ⊕ V}
    (h : (rI (realR dtI M Dm U Dn val)).role q d e) :
    ∃ x y : ObjD Dm M, d = .inl x ∧ e = .inl y ∧ (rI M).role q x.1 y.1 := by
  cases q with
  | inl r =>
    rcases rR_cases h with ⟨x, y, rfl, rfl, -, hr⟩ | ⟨-, -, -, -, hU, -⟩
    · exact ⟨x, y, rfl, rfl, hr⟩
    · exact (hq hU).elim
  | inr r =>
    rcases rR_cases h with ⟨y, x, rfl, rfl, -, hr⟩ | ⟨-, -, -, -, hU, -⟩
    · exact ⟨x, y, rfl, rfl, hr⟩
    · exact (hq hU).elim

theorem sk_ob' {q : RSym RN} (hq : ¬ U (rbS q)) {x y : ObjD Dm M} (h : (rI M).role q x.1 y.1) :
    (rI (realR dtI M Dm U Dn val)).role q (.inl x) (.inl y) := by
  cases q with
  | inl r => exact ⟨hq, h⟩
  | inr r => exact ⟨hq, h⟩

theorem evalR_ob_any {R : Role RN} (hR : ¬ U (rb R)) {d e : ObjD Dm M ⊕ V}
    (h : evalR (realR dtI M Dm U Dn val) R d e) :
    ∃ x y : ObjD Dm M, d = .inl x ∧ e = .inl y ∧ evalR M R x.1 y.1 := by
  cases R with
  | name r => exact sk_ob dtI (Dn := Dn) (q := .inl r) hR h
  | inv r => exact sk_ob dtI (Dn := Dn) (q := .inr r) hR h

/-- A role inclusion of the real model. -/
theorem rbPair_real {p : RSym RN × RSym RN} (hp : RbPair U p)
    (hMp : ∀ d e, (rI M).role p.1 d e → (rI M).role p.2 d e) :
    ∀ d e, (rI (realR dtI M Dm U Dn val)).role p.1 d e → (rI (realR dtI M Dm U Dn val)).role p.2 d e := by
  obtain ⟨p1, p2⟩ := p
  rcases hp with ⟨h1, h2⟩ | ⟨a, b, ha, hb, hpe | hpe⟩
  · -- object roles
    have key : ∀ (q : RSym RN), ¬ U (rbS q) → ∀ d e, (rI (realR dtI M Dm U Dn val)).role q d e →
        ∃ x y : ObjD Dm M, d = .inl x ∧ e = .inl y ∧ (rI M).role q x.1 y.1 := by
      intro q hq d e h
      cases q with
      | inl r =>
        rcases rR_cases h with ⟨x, y, rfl, rfl, -, hr⟩ | ⟨-, -, -, -, hU, -⟩
        · exact ⟨x, y, rfl, rfl, hr⟩
        · exact (hq hU).elim
      | inr r =>
        rcases rR_cases h with ⟨y, x, rfl, rfl, -, hr⟩ | ⟨-, -, -, -, hU, -⟩
        · exact ⟨x, y, rfl, rfl, hr⟩
        · exact (hq hU).elim
    intro d e h
    obtain ⟨x, y, rfl, rfl, hxy⟩ := key p1 h1 d e h
    have h' := hMp x.1 y.1 hxy
    cases p2 with
    | inl r => exact ⟨h2, h'⟩
    | inr r => exact ⟨h2, h'⟩
  · cases hpe
    intro d e h
    have h' : rR Dm U M val a d e := h
    show rR Dm U M val b d e
    rcases rR_cases h' with ⟨-, -, -, -, hU, -⟩ | ⟨x, dd, rfl, rfl, -, hr⟩
    · exact (hU ha).elim
    · exact ⟨hb, dd, hMp x.1 dd.1 hr, rfl⟩
  · cases hpe
    intro d e h
    have h' : rR Dm U M val a e d := h
    show rR Dm U M val b e d
    rcases rR_cases h' with ⟨-, -, -, -, hU, -⟩ | ⟨x, dd, rfl, rfl, -, hr⟩
    · exact (hU ha).elim
    · exact ⟨hb, dd, hMp dd.1 x.1 hr, rfl⟩

end Restrict

section Answers

variable {Dm Om : CN} {U : RN → Prop} {Dn Neg : CN → Prop} (dtI : CN → V → Prop) (nom : Ind → CN)
  {DT : List (Axiom CN RN)}

theorem msorts_of {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s') {D : Type}
    {M : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom M ind s') : MSorts Dm U Dn M := by
  have hD := hm.1.1.1.1.1.1
  refine ⟨fun r hr d e hde => ⟨fun hd => hD _ (h.dom r) d ⟨hd, e, hde, trivial⟩,
    fun he => hD _ (h.rng r hr) e ⟨he, d, hde, trivial⟩⟩,
    fun r d e hde hd => hD _ (h.dom r) d ⟨hd, e, hde, trivial⟩,
    fun r hU d e hde => hD _ (h.drng r hU) d trivial e hde,
    fun N d hN hNd => hD _ (h.dts N hN) d hNd⟩

theorem pinned_objR {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s') {D : Type}
    {M : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom M ind s') (a : Ind) : ¬ M.conc Dm (ind a) := by
  have hM := msorts_of nom h hm
  obtain ⟨⟨⟨⟨⟨⟨hD, -⟩, -⟩, hc, hr, -⟩, hN, -, -⟩, -⟩, -⟩ := hm
  intro hDa
  rcases h.pin a with ⟨C, hC, hs | hs⟩ | ⟨p, hp, hpa⟩ | ⟨hS, hs⟩
  · exact hD _ hs (ind a) ⟨hc _ hC, hDa⟩
  · exact hD _ hs (ind a) (hc _ hC) hDa
  · have hpr := hr p hp
    have hU : ¬ U (rb p.1) := h.shape.2.2.2.2.2.1 p (by rw [← h.ras]; exact hp)
    rcases hpa with rfl | rfl
    · cases hq : p.1 with
      | name r => rw [hq] at hpr; exact hM.dom r _ _ hpr hDa
      | inv r => rw [hq] at hpr hU; exact (hM.cl r hU _ _ hpr).2 hDa
    · exact closed_evalR hM.cl hU hpr hDa
  · exact hD _ hs (ind a) ⟨(hN a hS (ind a)).2 rfl, hDa⟩

theorem gext_ptM {D : Type} (M : DInterp CN RN D) (d : D) :
    ∀ C : GConcept CN RN, RoleFree C →
      (gext M C d ↔ gext (⟨fun A _ => M.conc A d, fun _ _ _ => False⟩ : DInterp CN RN Unit) C ()) := by
  intro C
  induction C with
  | top => intro _; exact Iff.rfl
  | bot => intro _; exact Iff.rfl
  | atom A => intro _; exact Iff.rfl
  | not C ih => intro h; simp only [gext]; rw [ih h]
  | and C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h; simp only [gext]; rw [ih1 h.1, ih2 h.2]
  | ex R C _ => intro h; exact h.elim
  | all R C _ => intro h; exact h.elim

/-- The value chosen for each data node. -/
theorem realizes_exists {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s')
    (hre : Realize Dn Neg dtI DT) {D : Type} {M : DInterp CN RN D} {ind : Ind → D}
    (hm : FModelX nom M ind s') : ∃ val : DatD Dm M → V, Realizes Dn Neg dtI M val := by
  have hD := hm.1.1.1.1.1.1
  have : ∀ d : DatD Dm M, ∃ v, (∀ N, Dn N → M.conc N d.1 → dtI N v) ∧
      ∀ N, Neg N → dtI N v → M.conc N d.1 := by
    intro d
    apply hre (fun N => M.conc N d.1)
    intro ax hax
    have hax' := h.dtk ax hax
    obtain ⟨-, hdt⟩ := h.dt ax hax
    cases ax with
    | sub C E =>
      intro hC
      exact (gext_ptM M d.1 E hdt.2).1 (hD _ hax' d.1 ((gext_ptM M d.1 C hdt.1).2 hC))
    | rsub P Q => exact hdt.elim
  choose val hval using this
  exact ⟨val, fun d => hval d⟩

/-- **A model of KM's sorted source gives a real model of `s`.** -/
theorem fmodelR_of_sorted {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s') {D : Type}
    {M : DInterp CN RN D} {ind : Ind → D} (hm : FModelX nom M ind s') {val : DatD Dm M → V}
    (hv : Realizes Dn Neg dtI M val) :
    FModelR nom (realR dtI M Dm U Dn val) (fun a => (⟨ind a, pinned_objR nom h hm a⟩ : ObjD Dm M)) s := by
  have hM := msorts_of nom h hm
  obtain ⟨hsO, hsX, hsRb, hsch, hscas, hsras, hss⟩ := h.shape
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, -⟩, hN, hn, hd⟩, hsa⟩, -⟩ := hm
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hss⟩
  · intro ax hax
    have hsh := hsO ax hax
    cases ax with
    | sub C E =>
      intro x hC
      have hCM := (obj_mono dtI hM hv C false hsh.1 x).2 rfl hC
      have hE : gext M E x.1 := by
        rcases h.o1 _ hax with h0 | h0
        · exact hD _ h0 x.1 hCM
        · rcases hD _ h0 x.1 hCM with hE | hE
          · exact hE
          · exact (x.2 hE).elim
      exact (obj_mono dtI hM hv E true hsh.2 x).1 rfl hE
    | rsub P Q =>
      intro d e hPe
      obtain ⟨x, y, rfl, rfl, hxy⟩ := evalR_ob_any dtI hsh.1 hPe
      have h0 : Axiom.rsub P Q ∈ s'.src.base.O := by
        rcases h.o1 _ hax with h0 | h0
        · exact h0
        · exact h0
      exact (evalR_ob dtI (hM := hM) hsh.2 x _).2 ⟨y, rfl, hD _ h0 x.1 y.1 hxy⟩
  · intro ax hax
    have hx := hX ax (by rw [h.x]; exact hax)
    have hxr := hsX ax hax
    cases ax with
    | atLeast n A r C =>
      intro x hA
      have hs := hx x.1 ((ext_real dtI hM A hxr.1 x).1 hA)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hn, hF⟩
      · exact (als_real dtI hM hr hC x).2 hs
      · exact als_dat_up dtI hM hv hU hn hF x hs
    | atMost n A r C =>
      intro x hA hc'
      refine hx x.1 ((ext_real dtI hM A hxr.1 x).1 hA) ?_
      rcases hxr.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · exact (als_real dtI hM hr hC x).1 hc'
      · exact als_dat_down dtI hv hU hF x hc'
    | atLeastRec n r C A =>
      intro x hc'
      refine (ext_real dtI hM A hxr.1 x).2 (hx x.1 ?_)
      rcases hxr.2.2 with ⟨hr, hC⟩ | ⟨u, rfl, hU, hF⟩
      · exact (als_real dtI hM hr hC x).1 hc'
      · exact als_dat_down dtI hv hU hF x hc'
    | func r =>
      intro x e₁ e₂ h₁ h₂
      rcases hxr with hr | ⟨u, rfl, hU⟩
      · obtain ⟨y₁, rfl, hy₁⟩ := (evalR_ob dtI (hM := hM) hr x e₁).1 h₁
        obtain ⟨y₂, rfl, hy₂⟩ := (evalR_ob dtI (hM := hM) hr x e₂).1 h₂
        exact congrArg Sum.inl (Subtype.ext (hx x.1 y₁.1 y₂.1 hy₁ hy₂))
      · rcases rR_cases h₁ with ⟨-, -, -, -, hU', -⟩ | ⟨x₁, d₁, hx₁, rfl, -, hr₁⟩
        · exact (hU' hU).elim
        rcases rR_cases h₂ with ⟨-, -, -, -, hU', -⟩ | ⟨x₂, d₂, hx₂, rfl, -, hr₂⟩
        · exact (hU' hU).elim
        cases hx₁; cases hx₂
        rw [Subtype.ext (hx x.1 d₁.1 d₂.1 hr₁ hr₂)]
  · intro p hp
    exact rbPair_real dtI (hsRb p hp) (hR.1 p (by rw [h.rb]; exact hp))
  · intro p hp d m e h1 h2
    obtain ⟨u1, u2, u3⟩ := hsch p hp
    obtain ⟨x, y, rfl, rfl, hxy⟩ := sk_ob dtI u1 h1
    obtain ⟨y', z, hy, rfl, hyz⟩ := sk_ob dtI u2 h2
    cases hy
    exact sk_ob' dtI u3 (hR.2 p (by rw [h.rb]; exact hp) x.1 y.1 z.1 hxy hyz)
  · intro p hp
    exact (obj_mono dtI hM hv p.1 true (hscas p hp) _).1 rfl (hc p (h.cas1 p hp))
  · intro p hp
    exact (evalR_ob dtI (hM := hM) (hsras p hp) _ _).2 ⟨_, rfl, hr p (by rw [h.ras]; exact hp)⟩
  · intro o ho x
    show M.conc (nom o) x.1 ↔ _
    rw [hN o (by rw [h.S]; exact ho) x.1, Subtype.ext_iff]
  · intro p hp hpr
    exact hn p (by rw [h.negs]; exact hp) hpr.2
  · intro p hp heq
    exact hd p (by rw [h.diffs]; exact hp) (congrArg Subtype.val heq)
  · intro p hp
    exact Subtype.ext (hsa p (by rw [h.sames]; exact hp))

/-- **Subsumption between object class names**: KM's sorted source and the
real semantics of the abstraction agree. -/
theorem fentailsX_real_iff {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s')
    (hre : Realize Dn Neg dtI DT) (hds : DtSound Dn dtI DT) {A B : CN} (hAD : A ≠ Dm) (hAO : A ≠ Om)
    (hBD : B ≠ Dm) (hBO : B ≠ Om) (hAs : Axiom.sub (.and (.atom A) (.atom Dm)) .bot ∈ s'.src.base.O) :
    FEntailsX nom s' A B ↔ FEntailsR U Dn dtI nom s A B := by
  constructor
  · intro hE Obj R ind hR hm x hx
    have hm' := fmodelX_of_real dtI nom h hds hR hm
    exact (fillR_conc hBD hBO _).1 (hE _ _ _ hm' (.inl x) ((fillR_conc hAD hAO _).2 hx))
  · intro hE D M ind hm d hd
    have hdo : ¬ M.conc Dm d := fun hdm => hm.1.1.1.1.1.1 _ hAs d ⟨hd, hdm⟩
    obtain ⟨val, hv⟩ := realizes_exists dtI nom h hre hm
    exact hE _ _ _ (realR_isReal dtI (msorts_of nom h hm)) (fmodelR_of_sorted dtI nom h hm hv)
      ⟨d, hdo⟩ hd

/-- **Consistency**, for a source with an individual. -/
theorem fconsistentX_real_iff [Nonempty Ind] {s s' : SrcX CN RN Ind}
    (h : SortedOfR Dm U Dn Neg Om nom DT s s') (hre : Realize Dn Neg dtI DT) (hds : DtSound Dn dtI DT) :
    FConsistentX nom s' ↔ FConsistentR U Dn dtI nom s := by
  constructor
  · rintro ⟨D, M, ind, -, hm⟩
    obtain ⟨val, hv⟩ := realizes_exists dtI nom h hre hm
    obtain ⟨a⟩ := ‹Nonempty Ind›
    exact ⟨_, _, _, ⟨⟨ind a, pinned_objR nom h hm a⟩⟩, realR_isReal dtI (msorts_of nom h hm),
      fmodelR_of_sorted dtI nom h hm hv⟩
  · rintro ⟨Obj, R, ind, ⟨x⟩, hR, hm⟩
    exact ⟨_, _, _, ⟨.inl x⟩, fmodelX_of_real dtI nom h hds hR hm⟩

end Answers

/-! ## Non-vacuity: KM's clause set of `s48_probes/e5` -/

namespace NV

/-- Class names `0 = A`, `1 = B`, `2 = C`, `3 = __dt__integer`,
`4 = __dt__val__"1"`, `5 = __dt__val__"2"`, `6 = __data__`, `7 = __object__`;
roles `false = r`, `true = u` (data); individuals `false = a`, `true = b`.
The unsorted abstraction of `e5`: `∃u.⊤ ⊑ B`, `⊤ ⊑ ∀u.integer`,
`∃u.integer ⊑ C`, `A ⊑ ∃u.{1}`, the datatype clauses `1 → integer`,
`2 → integer`, `1 ∧ 2 → ⊥`; `A(a)`, `(∃u.{2})(b)` (the data assertion),
`r(a, b)`. -/
def s : SrcX (Fin 8) Bool Bool :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.all (.name true) (.atom 3)),
      .sub (.ex (.name true) (.atom 3)) (.atom 2), .sub (.atom 0) (.ex (.name true) (.atom 4)),
      .sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot],
    [], ⟨[], []⟩, ⟨[(.atom 0, false), (.ex (.name true) (.atom 5), true)], [(.name false, false, true)]⟩,
    [], [], []⟩, []⟩, []⟩

/-- KM's sorted clause set (`KM_DATA_ASSERTION_AS_CLASS=1 KM_NOMINALS=1 km ofn
e5.ofn`, `s48/logs/e5_clauses.txt`): the range relativized
(`Q_1(x) → Q_2(x) ∨ D(x)`), `A ⊓ D ⊑ ⊥` for `A`, `B`, `C` and the definers of
`∃u.⊤`, `∃u.integer`, `∃u.{1}`, `∃u.{2}`, `R ⊑ D` for the three data names,
the sort clauses of `r` and `u`. (The sort clause of the head definer `Q_2`
of `∀u.integer` has no source-level counterpart; see section 4.63.) -/
def s' : SrcX (Fin 8) Bool Bool :=
  ⟨⟨⟨[.sub (.ex (.name true) .top) (.atom 1), .sub .top (.or (.all (.name true) (.atom 3)) (.atom 6)),
      .sub (.ex (.name true) (.atom 3)) (.atom 2), .sub (.atom 0) (.ex (.name true) (.atom 4)),
      .sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot,
      .sub (.and (.atom 0) (.atom 6)) .bot, .sub (.and (.atom 1) (.atom 6)) .bot,
      .sub (.and (.atom 2) (.atom 6)) .bot,
      .sub (.and (.ex (.name true) .top) (.atom 6)) .bot,
      .sub (.and (.ex (.name true) (.atom 3)) (.atom 6)) .bot,
      .sub (.and (.ex (.name true) (.atom 4)) (.atom 6)) .bot,
      .sub (.and (.ex (.name true) (.atom 5)) (.atom 6)) .bot,
      .sub (.atom 3) (.atom 6), .sub (.atom 4) (.atom 6), .sub (.atom 5) (.atom 6),
      .sub (.and (.atom 6) (.ex (.name false) .top)) .bot,
      .sub (.and (.atom 6) (.ex (.inv false) .top)) .bot,
      .sub (.and (.atom 6) (.ex (.name true) .top)) .bot,
      .sub .top (.all (.name true) (.atom 6))],
    [], ⟨[], []⟩, ⟨[(.atom 0, false), (.ex (.name true) (.atom 5), true)], [(.name false, false, true)]⟩,
    [], [], []⟩, []⟩, []⟩

abbrev U : Bool → Prop := fun b => b = true
abbrev Dn : Fin 8 → Prop := fun A => 3 ≤ A.val ∧ A.val ≤ 5
abbrev Neg : Fin 8 → Prop := fun A => A = 3
abbrev nom : Bool → Fin 8 := fun _ => 0

/-- The datatype map on these names: `xsd:integer` is `ℤ`, the literals are
`1` and `2`; `Unit` stands for the values outside `xsd:integer`. -/
def dtI : Fin 8 → ℤ ⊕ Unit → Prop
  | N, .inl z => N = 3 ∨ (N = 4 ∧ z = 1) ∨ (N = 5 ∧ z = 2)
  | _, .inr _ => False

def DT : List (Axiom (Fin 8) Bool) :=
  [.sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot]

theorem nv_sorted : SortedOfR (6 : Fin 8) U Dn Neg 7 nom DT s s' := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, fun _ h => by simp [s] at h, ?_⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s', relax]
  · intro ax hax
    simp only [s', List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (left; refine ⟨?_, Or.inl ⟨_, _, rfl, ?_⟩⟩ <;> (simp [s, ObjC, Dn]; done))
      | (left; refine ⟨?_, Or.inr (Or.inr ?_)⟩ <;> (simp [s, DT]; done))
      | (right; left; refine ⟨.sub .top (.all (.name true) (.atom 3)), ?_, rfl⟩; simp [s])
      | (right; right; simp [SortAxR, ObjC, DatC, Dn]; done)
  · intro ax hax
    simp only [DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s, DtAx, RoleFree]
  · intro ax hax
    simp only [DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s']
  · intro p hp; simpa [s, s'] using hp
  · intro p hp; left; simpa [s, s'] using hp
  · intro r; cases r <;> simp [s']
  · intro r hr; cases r
    · simp [s']
    · exact absurd rfl hr
  · intro r hr; cases r
    · exact absurd hr (by decide)
    · simp [s']
  · intro N hN
    obtain ⟨n, hn⟩ := N
    simp only [Dn] at hN
    obtain ⟨h1, h2⟩ := hN
    interval_cases n <;> simp [s']
  · intro a
    cases a
    · exact Or.inl ⟨.atom 0, by simp [s'], Or.inl (by simp [s'])⟩
    · exact Or.inr (Or.inl ⟨(.name false, false, true), by simp [s'], Or.inr rfl⟩)
  · refine ⟨?_, fun _ h => by simp [s] at h, ?_, fun _ h => by simp [s] at h,
      fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AxNo, GNo]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [GNo]
  · refine ⟨?_, fun _ h => by simp [s] at h, ?_, fun _ h => by simp [s] at h,
      fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AxNo, GNo]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [GNo]
  · refine ⟨?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h,
      ?_, ?_, rfl⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Shape, DPol, rb, Dn, Neg]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [Shape, DPol, rb, Dn, Neg]
    · intro p hp; simp [s] at hp; subst hp; simp [rb]

theorem nv_realize : Realize Dn Neg dtI DT := by
  intro L hL
  have h4 : L 4 → L 3 := hL (.sub (.atom 4) (.atom 3)) (by simp [DT])
  have h5 : L 5 → L 3 := hL (.sub (.atom 5) (.atom 3)) (by simp [DT])
  have h6 : ¬ (L 4 ∧ L 5) := hL (.sub (.and (.atom 4) (.atom 5)) .bot) (by simp [DT])
  by_cases a4 : L 4
  · refine ⟨.inl 1, fun N hN hLN => ?_, fun N hN _ => by subst hN; exact h4 a4⟩
    obtain ⟨n, hn⟩ := N
    simp only [Dn] at hN
    obtain ⟨n1, n2⟩ := hN
    interval_cases n
    · simp [dtI]
    · simp [dtI]
    · exact (h6 ⟨a4, hLN⟩).elim
  · by_cases a5 : L 5
    · refine ⟨.inl 2, fun N hN hLN => ?_, fun N hN _ => by subst hN; exact h5 a5⟩
      obtain ⟨n, hn⟩ := N
      simp only [Dn] at hN
      obtain ⟨n1, n2⟩ := hN
      interval_cases n
      · simp [dtI]
      · exact (a4 hLN).elim
      · simp [dtI]
    · by_cases a3 : L 3
      · refine ⟨.inl 0, fun N hN hLN => ?_, fun N hN _ => by subst hN; exact a3⟩
        obtain ⟨n, hn⟩ := N
        simp only [Dn] at hN
        obtain ⟨n1, n2⟩ := hN
        interval_cases n
        · simp [dtI]
        · exact (a4 hLN).elim
        · exact (a5 hLN).elim
      · refine ⟨.inr (), fun N hN hLN => ?_, fun N _ h => h.elim⟩
        obtain ⟨n, hn⟩ := N
        simp only [Dn] at hN
        obtain ⟨n1, n2⟩ := hN
        interval_cases n
        · exact (a3 hLN).elim
        · exact (a4 hLN).elim
        · exact (a5 hLN).elim

theorem nv_dtSound : DtSound Dn dtI DT := by
  intro ax hax v
  simp only [DT, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases v with z | u <;> rcases hax with rfl | rfl | rfl <;> simp [PtHolds, gext, dtI] <;> omega

/-- `A ⊑ C` holds in KM's sorted clause set: `A ⊑ ∃u.{1}`, `{1} ⊑ integer`,
`∃u.integer ⊑ C`. -/
theorem nv_entails_km : FEntailsX nom s' 0 2 := by
  intro D M ind hm d hA
  have hD := hm.1.1.1.1.1.1
  obtain ⟨e, he, h1⟩ := hD (.sub (.atom 0) (.ex (.name true) (.atom 4))) (by simp [s']) d hA
  have hi := hD (.sub (.atom 4) (.atom 3)) (by simp [s']) e h1
  exact hD (.sub (.ex (.name true) (.atom 3)) (.atom 2)) (by simp [s']) d ⟨e, he, hi⟩

/-- **`A ⊑ C` holds in the real semantics of the abstraction**, read off
KM's clause set through `fentailsX_real_iff`. -/
theorem nv_entails_real : FEntailsR U Dn dtI nom s 0 2 :=
  (fentailsX_real_iff dtI nom nv_sorted nv_realize nv_dtSound (by decide) (by decide) (by decide)
    (by decide) (by simp [s'])).1 nv_entails_km

end NV

/-! ## Non-vacuity with a counted data role (fiftieth session) -/

namespace NVC

/-- Names as in `NV` (`0 = A`, `3 = integer`, `4 = {1}`, `5 = {2}`, `6 = D`,
`7 = O`); roles `false = r`, `true = u` (data); one individual `a`.
`Functional(u)`, `A ⊑ ≥ 1 u.{2}`, `A ⊑ ≤ 1 u`, the datatype clauses of `NV`;
`A(a)` and the data assertion `u(a, 1)` as `(∃u.{1})(a)`. -/
def s : SrcX (Fin 8) Bool Unit :=
  ⟨⟨⟨[.sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot],
    [.func (.name true), .atLeast 1 (.atom 0) (.name true) (.atom 5),
      .atMost 1 (.atom 0) (.name true) .top], ⟨[], []⟩,
    ⟨[(.atom 0, ()), (.ex (.name true) (.atom 4), ())], []⟩, [], [], []⟩, []⟩, []⟩

/-- Its sorted form: the datatype clauses, `A ⊓ D ⊑ ⊥`, `R ⊑ D` for the
three data names, the domain and range sort clauses. -/
def s' : SrcX (Fin 8) Bool Unit :=
  ⟨⟨⟨[.sub (.atom 4) (.atom 3), .sub (.atom 5) (.atom 3), .sub (.and (.atom 4) (.atom 5)) .bot,
      .sub (.and (.atom 0) (.atom 6)) .bot,
      .sub (.atom 3) (.atom 6), .sub (.atom 4) (.atom 6), .sub (.atom 5) (.atom 6),
      .sub (.and (.atom 6) (.ex (.name false) .top)) .bot,
      .sub (.and (.atom 6) (.ex (.inv false) .top)) .bot,
      .sub (.and (.atom 6) (.ex (.name true) .top)) .bot,
      .sub .top (.all (.name true) (.atom 6))],
    [.func (.name true), .atLeast 1 (.atom 0) (.name true) (.atom 5),
      .atMost 1 (.atom 0) (.name true) .top], ⟨[], []⟩,
    ⟨[(.atom 0, ()), (.ex (.name true) (.atom 4), ())], []⟩, [], [], []⟩, []⟩, []⟩

abbrev nom : Unit → Fin 8 := fun _ => 0

theorem nv_sorted : SortedOfR (6 : Fin 8) NV.U NV.Dn NV.Neg 7 nom NV.DT s s' := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, fun _ h => by simp [s] at h, ?_⟩
  · intro ax hax
    simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s']
  · intro ax hax
    simp only [s', List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (left; refine ⟨?_, Or.inr (Or.inr ?_)⟩ <;> (simp [s, NV.DT]; done))
      | (right; right; simp [SortAxR, ObjC, DatC, NV.Dn]; done)
  · intro ax hax
    simp only [NV.DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s, DtAx, RoleFree]
  · intro ax hax
    simp only [NV.DT, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl <;> simp [s']
  · intro p hp; simpa [s, s'] using hp
  · intro p hp; left; simpa [s, s'] using hp
  · intro r; cases r <;> simp [s']
  · intro r hr; cases r
    · simp [s']
    · exact absurd rfl hr
  · intro r hr; cases r
    · exact absurd hr (by decide)
    · simp [s']
  · intro N hN
    obtain ⟨n, hn⟩ := N
    simp only [NV.Dn] at hN
    obtain ⟨h1, h2⟩ := hN
    interval_cases n <;> simp [s']
  · intro a
    exact Or.inl ⟨.atom 0, by simp [s'], Or.inl (by simp [s'])⟩
  · refine ⟨?_, ?_, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [AxNo, GNo]
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [XNo, CNo]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [GNo]
  · refine ⟨?_, ?_, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [AxNo, GNo]
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [XNo, CNo]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [GNo]
  · refine ⟨?_, ?_, fun _ h => by simp [s] at h, fun _ h => by simp [s] at h,
      ?_, fun _ h => by simp [s] at h, rfl⟩
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [Shape]
    · intro ax hax
      simp only [s, List.mem_cons, List.not_mem_nil, or_false] at hax
      rcases hax with rfl | rfl | rfl <;> simp [XR, CFree, ObjCC, DPolC, rb, NV.Dn, NV.U]
    · intro p hp; simp [s] at hp; rcases hp with rfl | rfl <;> simp [Shape, DPol, rb, NV.Dn, NV.Neg]

/-- KM's sorted source is inconsistent: the data assertion's node and the
`{2}`-node of `A ⊑ ≥ 1 u.{2}` are merged by `Functional(u)`, and
`{1} ⊓ {2} ⊑ ⊥`. -/
theorem nv_inconsistent_km : ¬ FConsistentX nom s' := by
  rintro ⟨D, M, ind, -, hm⟩
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, -⟩, hc, -, -⟩, -, -, -⟩, -⟩, -⟩ := hm
  have hA : M.conc 0 (ind ()) := hc (.atom 0, ()) (by simp [s'])
  obtain ⟨e₁, he₁, h₁⟩ : gext M (.ex (.name true) (.atom 4)) (ind ()) :=
    hc (.ex (.name true) (.atom 4), ()) (by simp [s'])
  obtain ⟨f, -, hf⟩ := hX (.atLeast 1 (.atom 0) (.name true) (.atom 5)) (by simp [s']) (ind ()) hA
  have he : e₁ = f 0 := hX (.func (.name true)) (by simp [s']) (ind ()) e₁ (f 0) he₁ (hf 0).1
  have h₂ : M.conc 5 (f 0) := (hf 0).2
  rw [← he] at h₂
  exact hD (.sub (.and (.atom 4) (.atom 5)) .bot) (by simp [s']) e₁ ⟨h₁, h₂⟩

/-- **The source with a counted data role is inconsistent in the real
semantics**, read off KM's sorted clause set through
`fconsistentX_real_iff` (without `Functional(u)` it would not be). -/
theorem nv_inconsistent_real : ¬ FConsistentR NV.U NV.Dn NV.dtI nom s := fun h =>
  nv_inconsistent_km ((fconsistentX_real_iff NV.dtI nom nv_sorted NV.nv_realize NV.nv_dtSound).2 h)

end NVC

end ContextCalculus.CBAlg.DataRealX
