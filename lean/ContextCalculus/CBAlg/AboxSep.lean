import ContextCalculus.CBAlg.FrontSRIQG
import ContextCalculus.CBAlg.FrontABox

/-!
# The engine's ABox shortcuts: separating an ABox from a TBox

KM's router does not always run the ABox through the ground context
(engine/src/routing.rs `semantic_fragment`, frontend/profile.rs):

* `positive_abox_tbox_separable`: a *positive* source (no complement, no
  bottom, no disjointness, no number restriction except functionality, no
  nominal) with an ABox of class assertions, role assertions and identity
  assertions: KM drops the ABox, reports the ontology consistent and
  publishes the TBox classification;
* `atomic_class_abox_construct` (`independent_large_abox_candidate`): one
  class-name assertion per individual and no other ABox axiom: KM classifies
  the TBox and reports the ontology inconsistent iff some asserted class is
  unsatisfiable.

This module proves both shortcuts answer-preserving for the source language
of `FrontSRIQG` (ALCHI axioms, number restrictions with inverse roles and
complex fillers, an RBox with chains and transitivity), with an ABox of
class assertions (any concept), role assertions (possibly inverse) and
`SameIndividual` / `DifferentIndividuals` assertions, and composes them with
the engine's TBox run (`FrontSRIQG.km_sriqg_enc_*`).

* `sigI`, `sigI_model`: the disjoint union of any family of models of the
  TBox is a model of the TBox (the source has no nominal).
* `sep_entails_iff`, `sep_unsat_iff`: with any ABox, `A ⊑ B` (and `A ⊑ ⊥`)
  holds iff the ontology with the ABox is inconsistent or the TBox alone
  entails it.
* `class_consistent_iff`, `atomic_consistent_iff`: without role assertions
  the ontology is consistent iff every individual's asserted concepts are
  satisfiable together; with one class name per individual, iff no asserted
  class is unsatisfiable.
* `pos_modelA`, `pos_consistentA`: a positive source with a positive ABox
  has the full model on any set of identity classes, so it is consistent as
  soon as no `DifferentIndividuals` pair is `SameIndividual`-connected
  (the router's union-find check); `pos_entails_iff`, `pos_unsat_iff`: its
  ABox changes no TBox answer.
* `km_pos_abox_entails`, `km_pos_abox_unsat`, `km_atomic_abox_consistent`,
  `km_abox_sep_entails`: the published answers of the shortcuts, read off
  the engine's TBox run, are exactly the answers with the ABox.
-/

namespace ContextCalculus.CBAlg.AboxSep

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type}

/-! ## Semantics with an ABox and identity assertions -/

/-- Identity assertions: `(a, b, true)` is `SameIndividual(a, b)`,
`(a, b, false)` is `DifferentIndividuals(a, b)`. -/
def IdHolds {D : Type} (ind : Ind → D) (idn : List (Ind × Ind × Bool)) : Prop :=
  ∀ t ∈ idn, (t.2.2 = true → ind t.1 = ind t.2.1) ∧ (t.2.2 = false → ind t.1 ≠ ind t.2.1)

/-- A model of the TBox, the RBox, the ABox and the identity assertions. -/
def SModelGA {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (idn : List (Ind × Ind × Bool)) : Prop :=
  SModelG I O X Rb ∧ (∀ p ∈ Ab.cas, gext I p.1 (ind p.2)) ∧
    (∀ p ∈ Ab.ras, evalR I p.1 (ind p.2.1) (ind p.2.2)) ∧ IdHolds ind idn

variable (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN))
  (Ab : ABox CN RN Ind) (idn : List (Ind × Ind × Bool))

def SGConsistentA : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab idn

def SGEntailsA (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab idn →
    ∀ d, I.conc A d → I.conc B d

def SGUnsatA (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGA I ind O X Rb Ab idn →
    ∀ d, ¬ I.conc A d

variable {O X Rb Ab idn}

/-! ## Disjoint unions of models -/

section Sig

variable {ι : Type} {Df : ι → Type} (I : ∀ i, DInterp CN RN (Df i))

/-- The disjoint union of a family of interpretations. -/
def sigI : DInterp CN RN (Σ i, Df i) :=
  ⟨fun A p => (I p.1).conc A p.2,
    fun r p q => ∃ (i : ι) (d e : Df i), p = ⟨i, d⟩ ∧ q = ⟨i, e⟩ ∧ (I i).role r d e⟩

variable {I}

theorem sigI_role {r : RN} {i : ι} {d : Df i} {q : Σ i, Df i} :
    (sigI I).role r ⟨i, d⟩ q ↔ ∃ e, q = ⟨i, e⟩ ∧ (I i).role r d e := by
  constructor
  · rintro ⟨j, d', e, h1, rfl, h⟩
    cases h1
    exact ⟨e, rfl, h⟩
  · rintro ⟨e, rfl, h⟩
    exact ⟨i, d, e, rfl, rfl, h⟩

theorem sigI_role' {r : RN} {i : ι} {e : Df i} {q : Σ i, Df i} :
    (sigI I).role r q ⟨i, e⟩ ↔ ∃ d, q = ⟨i, d⟩ ∧ (I i).role r d e := by
  constructor
  · rintro ⟨j, d, e', rfl, h1, h⟩
    cases h1
    exact ⟨d, rfl, h⟩
  · rintro ⟨d, rfl, h⟩
    exact ⟨i, d, e, rfl, rfl, h⟩

theorem evalR_sig {R : Role RN} {i : ι} {d : Df i} {q : Σ i, Df i} :
    evalR (sigI I) R ⟨i, d⟩ q ↔ ∃ e, q = ⟨i, e⟩ ∧ evalR (I i) R d e := by
  cases R with
  | name r => exact sigI_role
  | inv r => exact sigI_role'

theorem skRole_sig {R : RSym RN} {i : ι} {d : Df i} {q : Σ i, Df i} :
    skRole (sigI I) R ⟨i, d⟩ q ↔ ∃ e, q = ⟨i, e⟩ ∧ skRole (I i) R d e := by
  cases R with
  | inl r => exact sigI_role
  | inr r => exact sigI_role'

theorem ext_sig (C : Concept CN RN) : ∀ {i : ι} (d : Df i), ext (sigI I) C ⟨i, d⟩ ↔ ext (I i) C d := by
  induction C with
  | top => intro i d; exact Iff.rfl
  | bot => intro i d; exact Iff.rfl
  | atom A => intro i d; exact Iff.rfl
  | natom A => intro i d; exact Iff.rfl
  | and C E ih1 ih2 => intro i d; exact and_congr (ih1 d) (ih2 d)
  | or C E ih1 ih2 => intro i d; exact or_congr (ih1 d) (ih2 d)
  | ex R C ih =>
    intro i d
    constructor
    · rintro ⟨q, hq, hc⟩
      obtain ⟨e, rfl, he⟩ := evalR_sig.1 hq
      exact ⟨e, he, (ih e).1 hc⟩
    · rintro ⟨e, he, hc⟩
      exact ⟨⟨i, e⟩, evalR_sig.2 ⟨e, rfl, he⟩, (ih e).2 hc⟩
  | all R C ih =>
    intro i d
    constructor
    · intro h e he
      exact (ih e).1 (h ⟨i, e⟩ (evalR_sig.2 ⟨e, rfl, he⟩))
    · intro h q hq
      obtain ⟨e, rfl, he⟩ := evalR_sig.1 hq
      exact (ih e).2 (h e he)

theorem gext_ext {D : Type} (J : DInterp CN RN D) (C : GConcept CN RN) (d : D) :
    gext J C d ↔ ext J (nnf true C) d := by
  simpa using (ext_nnf J C true d).symm

theorem gext_sig (C : GConcept CN RN) {i : ι} (d : Df i) :
    gext (sigI I) C ⟨i, d⟩ ↔ gext (I i) C d := by
  rw [gext_ext, gext_ext, ext_sig]

theorem als_sig {n : ℕ} {r : Role RN} {C : Concept CN RN} {i : ι} (d : Df i) :
    ALS (sigI I) n r C ⟨i, d⟩ ↔ ALS (I i) n r C d := by
  classical
  constructor
  · rintro ⟨s, hinj, hs⟩
    have hx : ∀ k, ∃ e, s k = ⟨i, e⟩ ∧ evalR (I i) r d e := fun k => evalR_sig.1 (hs k).1
    choose s' hs' using hx
    refine ⟨s', fun a b hab => hinj (by rw [(hs' a).1, (hs' b).1, hab]), fun k => ⟨(hs' k).2, ?_⟩⟩
    have := (hs k).2
    rw [(hs' k).1, ext_sig] at this
    exact this
  · rintro ⟨s, hinj, hs⟩
    exact ⟨fun k => ⟨i, s k⟩, sigma_mk_injective.comp hinj,
      fun k => ⟨evalR_sig.2 ⟨s k, rfl, (hs k).1⟩, (ext_sig C (s k)).2 (hs k).2⟩⟩

/-- **The disjoint union of models of the source is a model.** -/
theorem sigI_model (h : ∀ i, SModelG (I i) O X Rb) : SModelG (sigI I) O X Rb := by
  refine ⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · cases ax with
    | sub C E =>
      rintro ⟨i, d⟩ hC
      have := (h i).1.1 _ hax
      exact (gext_sig E d).2 (this d ((gext_sig C d).1 hC))
    | rsub R S =>
      rintro ⟨i, d⟩ q hq
      obtain ⟨e, rfl, he⟩ := evalR_sig.1 hq
      have := (h i).1.1 _ hax
      exact evalR_sig.2 ⟨e, rfl, this d e he⟩
  · cases ax with
    | atLeast n A r C =>
      rintro ⟨i, d⟩ hA
      exact (als_sig d).2 ((h i).1.2 _ hax d ((ext_sig A d).1 hA))
    | atMost n A r C =>
      rintro ⟨i, d⟩ hA hs
      exact (h i).1.2 _ hax d ((ext_sig A d).1 hA) ((als_sig d).1 hs)
    | atLeastRec n r C A =>
      rintro ⟨i, d⟩ hs
      exact (ext_sig A d).2 ((h i).1.2 _ hax d ((als_sig d).1 hs))
    | func r =>
      rintro ⟨i, d⟩ q₁ q₂ h₁ h₂
      obtain ⟨e₁, rfl, he₁⟩ := evalR_sig.1 h₁
      obtain ⟨e₂, rfl, he₂⟩ := evalR_sig.1 h₂
      rw [(h i).1.2 _ hax d e₁ e₂ he₁ he₂]
  · rintro ⟨i, d⟩ q hq
    obtain ⟨e, rfl, he⟩ := skRole_sig.1 hq
    exact skRole_sig.2 ⟨e, rfl, (h i).2.1 p hp d e he⟩
  · rintro ⟨i, d⟩ m e hm he
    obtain ⟨m', rfl, hm'⟩ := skRole_sig.1 hm
    obtain ⟨e', rfl, he'⟩ := skRole_sig.1 he
    exact skRole_sig.2 ⟨e', rfl, (h i).2.2 p hp d m' e' hm' he'⟩

end Sig

/-! ## Separation: the ABox adds nothing but inconsistency -/

section Two

variable {D₁ D₂ : Type} (I₁ : DInterp CN RN D₁) (I₂ : DInterp CN RN D₂)

/-- The family `true ↦ I₁`, `false ↦ I₂`. -/
abbrev twoD (D₁ D₂ : Type) : Bool → Type := fun b => cond b D₁ D₂

def twoI : ∀ b, DInterp CN RN (twoD D₁ D₂ b) :=
  fun b => Bool.rec (motive := fun b => DInterp CN RN (twoD D₁ D₂ b)) I₂ I₁ b

variable {I₁ I₂}

theorem two_model (h₁ : SModelG I₁ O X Rb) (h₂ : SModelG I₂ O X Rb) :
    SModelG (sigI (twoI I₁ I₂)) O X Rb :=
  sigI_model (fun b => by cases b; exacts [h₂, h₁])

/-- The model with the ABox stays a model with the ABox in the left part. -/
theorem two_modelA {ind : Ind → D₁} (h₁ : SModelGA I₁ ind O X Rb Ab idn) (h₂ : SModelG I₂ O X Rb) :
    SModelGA (sigI (twoI I₁ I₂)) (fun o => (⟨true, ind o⟩ : Σ b, twoD D₁ D₂ b)) O X Rb Ab idn := by
  refine ⟨two_model h₁.1 h₂, fun p hp => ?_, fun p hp => ?_, fun t ht => ?_⟩
  · exact (gext_sig (I := twoI I₁ I₂) p.1 (i := true) (ind p.2)).2 (h₁.2.1 p hp)
  · exact evalR_sig.2 ⟨ind p.2.2, rfl, h₁.2.2.1 p hp⟩
  · obtain ⟨hs, hd⟩ := h₁.2.2.2 t ht
    refine ⟨fun h => ?_, fun h he => hd h ?_⟩
    · show (⟨true, ind t.1⟩ : Σ b, twoD D₁ D₂ b) = ⟨true, ind t.2.1⟩
      rw [hs h]
    exact sigma_mk_injective he

end Two

/-- **Separation, subsumption.**  With any ABox and identity assertions over
a nominal-free source, `A ⊑ B` holds iff the ontology with the ABox is
inconsistent or the TBox alone entails `A ⊑ B`. -/
theorem sep_entails_iff (A B : CN) :
    SGEntailsA O X Rb Ab idn A B ↔ ¬ SGConsistentA O X Rb Ab idn ∨ SGEntails O X Rb A B := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨D₁, I₁, ind, h₁⟩, hn⟩ := hc
    simp only [SGEntails, not_forall] at hn
    obtain ⟨D₂, I₂, h₂, d, hA, hB⟩ := hn
    exact hB (h _ _ _ (two_modelA h₁ h₂) ⟨false, d⟩ hA)
  · rintro (h | h) D I ind hI d hA
    · exact (h ⟨D, I, ind, hI⟩).elim
    · exact h D I hI.1 d hA

/-- **Separation, unsatisfiability.** -/
theorem sep_unsat_iff (A : CN) :
    SGUnsatA O X Rb Ab idn A ↔ ¬ SGConsistentA O X Rb Ab idn ∨ SGUnsat O X Rb A := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨D₁, I₁, ind, h₁⟩, hn⟩ := hc
    simp only [SGUnsat, not_forall, not_not] at hn
    obtain ⟨D₂, I₂, h₂, d, hA⟩ := hn
    exact h _ _ _ (two_modelA h₁ h₂) ⟨false, d⟩ hA
  · rintro (h | h) D I ind hI d hA
    · exact (h ⟨D, I, ind, hI⟩).elim
    · exact h D I hI.1 d hA

/-! ## An ABox of class assertions only -/

variable (O X Rb Ab) in
/-- The asserted concepts of `o` are satisfiable together. -/
def SatInd (o : Ind) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (d : D), SModelG I O X Rb ∧
    ∀ p ∈ Ab.cas, p.2 = o → gext I p.1 d

/-- **Class assertions only.**  Without role assertions, and with identity
assertions that are all `DifferentIndividuals` of two different names, the
ontology is consistent iff the asserted concepts of every individual are
satisfiable together. -/
theorem class_consistent_iff (hras : Ab.ras = [])
    (hid : ∀ t ∈ idn, t.2.2 = false ∧ t.1 ≠ t.2.1) :
    SGConsistentA O X Rb Ab idn ↔ ∀ o, SatInd O X Rb Ab o := by
  constructor
  · rintro ⟨D, I, ind, hI⟩ o
    exact ⟨D, I, ind o, hI.1, fun p hp hpo => hpo ▸ hI.2.1 p hp⟩
  · intro h
    choose D I d hI hd using h
    refine ⟨_, sigI I, fun o => ⟨o, d o⟩, sigI_model hI, fun p hp => ?_, ?_, fun t ht => ?_⟩
    · exact (gext_sig p.1 (d p.2)).2 (hd p.2 p hp rfl)
    · rw [hras]; intro p hp; cases hp
    · obtain ⟨hf, hne⟩ := hid t ht
      refine ⟨fun h => (by rw [hf] at h; cases h), fun _ he => hne ?_⟩
      exact congrArg Sigma.fst he

/-- **One class name per individual** (the router's
`atomic_class_abox_construct`): the ontology is consistent iff no asserted
class is unsatisfiable in the TBox. -/
theorem atomic_consistent_iff (hras : Ab.ras = [])
    (hid : ∀ t ∈ idn, t.2.2 = false ∧ t.1 ≠ t.2.1)
    (hat : ∀ p ∈ Ab.cas, ∃ A, p.1 = .atom A)
    (huniq : ∀ p ∈ Ab.cas, ∀ q ∈ Ab.cas, p.2 = q.2 → p = q) (hne : Ab.cas ≠ []) :
    SGConsistentA O X Rb Ab idn ↔ ∀ A o, ((.atom A : GConcept CN RN), o) ∈ Ab.cas →
      ¬ SGUnsat O X Rb A := by
  rw [class_consistent_iff hras hid]
  constructor
  · intro h A o hp hu
    obtain ⟨D, I, d, hI, hd⟩ := h o
    exact hu D I hI d (hd _ hp rfl)
  · intro h o
    by_cases ho : ∃ p ∈ Ab.cas, p.2 = o
    · obtain ⟨⟨C, o'⟩, hp, rfl⟩ := ho
      obtain ⟨A, rfl⟩ := hat _ hp
      have hu := h A o' hp
      simp only [SGUnsat, not_forall, not_not] at hu
      obtain ⟨D, I, hI, d, hA⟩ := hu
      refine ⟨D, I, d, hI, fun q hq hqo => ?_⟩
      rw [huniq q hq _ hp hqo]
      exact hA
    · obtain ⟨⟨C, o'⟩, hp⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨A, rfl⟩ := hat _ hp
      have hu := h A o' hp
      simp only [SGUnsat, not_forall, not_not] at hu
      obtain ⟨D, I, hI, d, -⟩ := hu
      exact ⟨D, I, d, hI, fun q hq hqo => (ho ⟨q, hq, hqo⟩).elim⟩

/-! ## A positive source has the full model -/

/-- Negation-normal-form concepts without `⊥` and negated names. -/
def PosC : Concept CN RN → Prop
  | .top => True
  | .bot => False
  | .atom _ => True
  | .natom _ => False
  | .and C E => PosC C ∧ PosC E
  | .or C E => PosC C ∨ PosC E
  | .ex _ C => PosC C
  | .all _ C => PosC C

/-- A positive TBox axiom: its right-hand side is positive (role inclusions
always are). -/
def PosAx : Axiom CN RN → Prop
  | .sub _ E => PosC (nnf true E)
  | .rsub _ _ => True

/-- The number restrictions a positive source admits: `≥ n r.C ⊑ A` with
`A` positive, and functionality when all individuals are identified. -/
def PosX (fn : Prop) : CAxG CN RN → Prop
  | .atLeastRec _ _ _ A => PosC A
  | .func _ => fn
  | _ => False

/-- Every concept and every role is full. -/
def fullI (E : Type) : DInterp CN RN E := ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem evalR_full {E : Type} (R : Role RN) (d e : E) : evalR (fullI (CN := CN) E) R d e := by
  cases R <;> trivial

theorem ext_full {E : Type} : ∀ (C : Concept CN RN), PosC C → ∀ e : E, ext (fullI E) C e
  | .top, _, _ => trivial
  | .atom _, _, _ => trivial
  | .and C F, h, e => ⟨ext_full C h.1 e, ext_full F h.2 e⟩
  | .or C F, h, e => h.elim (fun h => Or.inl (ext_full C h e)) (fun h => Or.inr (ext_full F h e))
  | .ex R C, h, e => ⟨e, evalR_full R e e, ext_full C h e⟩
  | .all _ C, h, _ => fun e' _ => ext_full C h e'

/-- **The full model.**  For a positive source with a positive ABox, the full
interpretation on any set `E` of identity classes, with `κ` sending an
individual to its class, is a model of the source and the ABox; with a
functional role `E` must have at most one element. -/
theorem pos_modelA {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1))
    (hid : IdHolds κ idn) : SModelGA (fullI E) κ O X Rb Ab idn := by
  refine ⟨⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, ⟨fun p _ _ _ _ => by cases p.2 <;> trivial,
    fun p _ _ _ _ _ _ => by cases p.2.2 <;> trivial⟩⟩, fun p hp => ?_, fun p _ => evalR_full _ _ _, hid⟩
  · have := hO ax hax
    cases ax with
    | sub C F => exact fun d _ => (gext_ext _ F d).2 (ext_full _ this d)
    | rsub R S => exact fun d e _ => evalR_full S d e
  · have := hX ax hax
    cases ax with
    | atLeast => exact this.elim
    | atMost => exact this.elim
    | atLeastRec n r C A => exact fun d _ => ext_full A this d
    | func r =>
      have := hfn this
      exact fun _ _ _ _ _ => Subsingleton.elim _ _
  · exact (gext_ext _ _ _).2 (ext_full _ (hA p hp) _)

/-- **A positive source with a positive ABox is consistent** whenever the
identity assertions have a class map (`SameIndividual` pairs in one class,
`DifferentIndividuals` pairs in different classes); with a functional role
the identity assertions must be satisfiable by one class. -/
theorem pos_consistentA {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1)) (hid : IdHolds κ idn) :
    SGConsistentA O X Rb Ab idn :=
  ⟨E, fullI E, κ, pos_modelA κ hfn hO hX hA hid⟩

/-- Without `DifferentIndividuals`, identifying all individuals is a class
map. -/
theorem idHolds_unit (hid : ∀ t ∈ idn, t.2.2 = true) : IdHolds (fun _ : Ind => ()) idn :=
  fun t ht => ⟨fun _ => rfl, fun h => by rw [hid t ht] at h; cases h⟩

/-- **The positive shortcut preserves every subsumption.** -/
theorem pos_entails_iff {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1)) (hid : IdHolds κ idn) (A B : CN) :
    SGEntailsA O X Rb Ab idn A B ↔ SGEntails O X Rb A B := by
  rw [sep_entails_iff]
  have := pos_consistentA (Rb := Rb) κ hfn hO hX hA hid
  tauto

theorem pos_unsat_iff {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1)) (hid : IdHolds κ idn) (A : CN) :
    SGUnsatA O X Rb Ab idn A ↔ SGUnsat O X Rb A := by
  rw [sep_unsat_iff]
  have := pos_consistentA (Rb := Rb) κ hfn hO hX hA hid
  tauto

/-! ## The ABox precheck (frontend/abox_consistency.rs) is sound -/

/-- `X` is below the left-hand side: a name or a union operand. -/
def LeftIn (X : CN) : GConcept CN RN → Prop
  | .atom Y => Y = X
  | .or C E => LeftIn X C ∨ LeftIn X E
  | _ => False

/-- `Y` is above the right-hand side: a name or an intersection operand. -/
def RightIn (Y : CN) : GConcept CN RN → Prop
  | .atom Z => Z = Y
  | .and C E => RightIn Y C ∨ RightIn Y E
  | _ => False

theorem leftIn_sound {D : Type} {J : DInterp CN RN D} {X : CN} :
    ∀ (C : GConcept CN RN), LeftIn X C → ∀ d, J.conc X d → gext J C d
  | .atom _, h, _, hd => by cases h; exact hd
  | .or C E, h, d, hd => h.elim (fun h => Or.inl (leftIn_sound C h d hd))
      (fun h => Or.inr (leftIn_sound E h d hd))

theorem rightIn_sound {D : Type} {J : DInterp CN RN D} {Y : CN} :
    ∀ (E : GConcept CN RN), RightIn Y E → ∀ d, gext J E d → J.conc Y d
  | .atom _, h, _, hd => by cases h; exact hd
  | .and C E, h, d, hd => h.elim (fun h => rightIn_sound C h d hd.1)
      (fun h => rightIn_sound E h d hd.2)

variable (O Ab idn) in
/-- The precheck's memberships: asserted class names, closed under the told
named hierarchy (`collect_named_inclusion_edges`), named domains and ranges
of asserted roles, and `SameIndividual`. -/
inductive Mem : CN → Ind → Prop
  | asrt {X : CN} {a : Ind} : ((.atom X : GConcept CN RN), a) ∈ Ab.cas → Mem X a
  | edge {X Y : CN} {a : Ind} {C E : GConcept CN RN} : Mem X a → .sub C E ∈ O → LeftIn X C →
      RightIn Y E → Mem Y a
  | dom {R : Role RN} {a b : Ind} {Y : CN} : (R, a, b) ∈ Ab.ras → .sub (.ex R .top) (.atom Y) ∈ O →
      Mem Y a
  | rng {R : Role RN} {a b : Ind} {Y : CN} : (R, a, b) ∈ Ab.ras →
      .sub .top (.all R (.atom Y)) ∈ O → Mem Y b
  | same {X : CN} {a b : Ind} : Mem X a → (a, b, true) ∈ idn ∨ (b, a, true) ∈ idn → Mem X b

variable (O) in
/-- The precheck's disjoint pairs: `A ⊑ ¬B`, `A ⊑ ⊥` (the pair `(A, A)`),
`DisjointClasses(A, B)` as `A ⊓ B ⊑ ⊥`. -/
def Disj (X Y : CN) : Prop :=
  .sub (.atom X) (.not (.atom Y)) ∈ O ∨ (X = Y ∧ .sub (.atom X) .bot ∈ O) ∨
    .sub (.and (.atom X) (.atom Y)) .bot ∈ O

theorem mem_sound {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : SModelGA I ind O X Rb Ab idn) {Y : CN} {a : Ind} (h : Mem O Ab idn Y a) :
    I.conc Y (ind a) := by
  induction h with
  | asrt hp => exact hI.2.1 _ hp
  | edge _ hax hl hr ih => exact rightIn_sound _ hr _ (hI.1.1.1 _ hax _ (leftIn_sound _ hl _ ih))
  | dom hp hax => exact hI.1.1.1 _ hax _ ⟨_, hI.2.2.1 _ hp, trivial⟩
  | @rng R a b Y hp hax => exact hI.1.1.1 _ hax (ind a) trivial (ind b) (hI.2.2.1 _ hp)
  | same _ ht ih =>
    rcases ht with ht | ht
    · rw [← (hI.2.2.2 _ ht).1 rfl]; exact ih
    · rw [(hI.2.2.2 _ ht).1 rfl]; exact ih

/-- **The precheck is sound**: a clash between two memberships of one
individual and a disjoint pair makes the ontology inconsistent, so
reporting it inconsistent is the exact answer. -/
theorem precheck_sound {Y Y' : CN} {a : Ind} (h₁ : Mem O Ab idn Y a) (h₂ : Mem O Ab idn Y' a)
    (hd : Disj O Y Y') : ¬ SGConsistentA O X Rb Ab idn := by
  rintro ⟨D, I, ind, hI⟩
  have m₁ := mem_sound hI h₁
  have m₂ := mem_sound hI h₂
  rcases hd with hd | ⟨rfl, hd⟩ | hd
  · exact hI.1.1.1 _ hd _ m₁ m₂
  · exact hI.1.1.1 _ hd _ m₁
  · exact hI.1.1.1 _ hd _ ⟨m₁, m₂⟩

/-! ## The shortcuts with the engine's TBox run -/

section EndToEnd

open EqRust EqProc EqGlobal

variable [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {rs : List RN} {encs : List (Enc CN RN)}

attribute [local irreducible] saturateE runE

variable {fr : GF (kmSG intro O rs X (mkS encs)) → ℕ} {rid : GR (kmSG intro O rs X (mkS encs)) → ℕ}

local notation "RG" => rustSetupE (finLE (kmSG intro O rs X (mkS encs)) (symsSG intro O rs X encs)) fr rid

/-- The hypotheses of `FrontSRIQG.km_sriqg_enc_entails_iff` on the TBox. -/
structure EncHyp (intro : Concept CN RN → Bool) (O : List (Axiom CN RN)) (rs : List RN)
    (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (encs : List (Enc CN RN)) : Prop where
  cov : Covers O rs
  neg : NegCover intro O
  cg : ∀ ax ∈ X, CovG rs ax
  ng : ∀ ax ∈ X, NegG intro ax
  tr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e
  mir : Mirror ivS Rb
  subT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs
  simple : CardSimpleG Rb X
  inv : InvBridged Rb rs

variable (h : EncHyp intro O rs X Rb encs) (hfr : Function.Injective fr)
  (hrid : Function.Injective rid)
include h hfr hrid

/-- **Any ABox, from the TBox run.**  `A ⊑ B` holds with the ABox iff the
ontology with the ABox is inconsistent or the engine's TBox run reports
`A ⊑ B`. -/
theorem km_abox_sep_entails (A B : CN) :
    SGEntailsA O X Rb Ab idn A B ↔ ¬ SGConsistentA O X Rb Ab idn ∨
      (PClause.bot ∈ saturateE RG (.inl (some (sgname intro O rs X encs A))) ∨
        unitG (.p (.c (sgname intro O rs X encs B)) none) ∈
          saturateE RG (.inl (some (sgname intro O rs X encs A)))) := by
  rw [sep_entails_iff, km_sriqg_enc_entails_iff hfr hrid h.cov h.neg h.cg h.ng h.tr h.enc h.mir
    h.subT h.simple h.inv]

/-- **The positive-ABox shortcut** (`positive_abox_tbox_separable`): for a
positive source and a positive ABox whose identity assertions have a class
map, the ontology is consistent and the TBox run's subsumptions are exactly
the subsumptions with the ABox. -/
theorem km_pos_abox_entails {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1)) (hid : IdHolds κ idn) (A B : CN) :
    SGConsistentA O X Rb Ab idn ∧
    ((PClause.bot ∈ saturateE RG (.inl (some (sgname intro O rs X encs A))) ∨
        unitG (.p (.c (sgname intro O rs X encs B)) none) ∈
          saturateE RG (.inl (some (sgname intro O rs X encs A)))) ↔
      SGEntailsA O X Rb Ab idn A B) := by
  refine ⟨pos_consistentA κ hfn hO hX hA hid, ?_⟩
  rw [pos_entails_iff κ hfn hO hX hA hid, km_sriqg_enc_entails_iff hfr hrid h.cov h.neg h.cg h.ng
    h.tr h.enc h.mir h.subT h.simple h.inv]

theorem km_pos_abox_unsat {E : Type} (κ : Ind → E) {fn : Prop} (hfn : fn → Subsingleton E)
    (hO : ∀ ax ∈ O, PosAx ax) (hX : ∀ ax ∈ X, PosX fn ax)
    (hA : ∀ p ∈ Ab.cas, PosC (nnf true p.1)) (hid : IdHolds κ idn) (A : CN) :
    PClause.bot ∈ saturateE RG (.inl (some (sgname intro O rs X encs A))) ↔
      SGUnsatA O X Rb Ab idn A := by
  rw [pos_unsat_iff κ hfn hO hX hA hid, km_sriqg_enc_unsat_iff hfr hrid h.cov h.neg h.cg h.ng
    h.tr h.enc h.mir h.subT h.simple h.inv]

/-- **The atomic class-ABox shortcut** (`independent_large_abox_candidate`):
with one class-name assertion per individual and no other ABox axiom (except
`DifferentIndividuals` of distinct names), the ontology is consistent iff no
asserted class's query context of the TBox run holds the empty clause. -/
theorem km_atomic_abox_consistent (hras : Ab.ras = [])
    (hid : ∀ t ∈ idn, t.2.2 = false ∧ t.1 ≠ t.2.1)
    (hat : ∀ p ∈ Ab.cas, ∃ A, p.1 = .atom A)
    (huniq : ∀ p ∈ Ab.cas, ∀ q ∈ Ab.cas, p.2 = q.2 → p = q) (hne : Ab.cas ≠ []) :
    SGConsistentA O X Rb Ab idn ↔ ∀ A o, ((.atom A : GConcept CN RN), o) ∈ Ab.cas →
      PClause.bot ∉ saturateE RG (.inl (some (sgname intro O rs X encs A))) := by
  rw [atomic_consistent_iff hras hid hat huniq hne]
  refine forall_congr' fun A => forall_congr' fun o => imp_congr_right fun _ => ?_
  rw [km_sriqg_enc_unsat_iff hfr hrid h.cov h.neg h.cg h.ng h.tr h.enc h.mir h.subT h.simple h.inv]

end EndToEnd

end ContextCalculus.CBAlg.AboxSep
