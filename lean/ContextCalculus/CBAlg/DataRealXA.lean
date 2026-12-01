import ContextCalculus.CBAlg.DataRealX

/-!
# Forced data with helper names in the datatype clauses (`RealizeA`)

KM's linear form of the datatype relations (`datatypes.rs`,
`linear_value_relation_clauses`) adds helper names (`Aux`: binary digits
and membership profiles) that literals imply (`l ⊑ H`) and that otherwise
occur only in bodies (`H ⊓ H' ⊑ ⊥`, `H ⊑ R`, `H ⊓ R ⊑ ⊥`, `H ⊑ D`).
`Realize` (section 4.63) fails for such clause lists: a label set may hold
a helper without any literal implying it.  But a model of KM's sorted
source can be **normalized**: read every helper as the union of the
literals that imply it (`normI`); the helpers shrink, every axiom where
they occur only in bodies stays true (`gext_pol`), and the clauses
`l ⊑ H` hold by construction.  So `Realize` is needed only for label sets
closed this way (`AuxClosedL`, `RealizeA`).

* `AuxOK`: where helpers may occur in KM's sorted source.
* **`fmodel_norm`**: a model of the sorted source gives its normalized
  model, which agrees on every other name.
* **`fentailsX_real_iffA`**, **`fconsistentX_real_iffA`**: the theorems of
  `DataRealX` with `RealizeA` in place of `Realize`.
-/

namespace ContextCalculus.CBAlg.DataRealXA

open ContextCalculus.CBAlg FrontRIA Front FrontQG FrontSRIQG FrontSRIQ FrontABox AboxSep Composed
  ComposedI ComposedX FrontSelf NomNeg DataInertX DataSortX DataRealX

set_option linter.unusedSectionVars false

variable {CN RN Ind V : Type}

/-- Every helper of the label set comes with a literal that implies it. -/
def AuxClosedL (Aux : CN → Prop) (DT : List (Axiom CN RN)) (L : CN → Prop) : Prop :=
  ∀ A, Aux A → L A → ∃ N, ¬ Aux N ∧ L N ∧ Axiom.sub (.atom N) (.atom A) ∈ DT

/-- **`Realize` for helper-closed label sets.** -/
def RealizeA (Dn Neg Aux : CN → Prop) (dtI : CN → V → Prop) (DT : List (Axiom CN RN)) : Prop :=
  ∀ L : CN → Prop, (∀ ax ∈ DT, PtHolds L ax) → AuxClosedL Aux DT L →
    ∃ v, (∀ N, Dn N → L N → dtI N v) ∧ ∀ N, Neg N → dtI N v → L N

theorem realizeA_of {Dn Neg Aux : CN → Prop} {dtI : CN → V → Prop} {DT : List (Axiom CN RN)}
    (h : Realize Dn Neg dtI DT) : RealizeA Dn Neg Aux dtI DT :=
  fun L hL _ => h L hL

/-! ## Where helpers occur -/

section Pol

variable (Aux : CN → Prop)

/-- Helpers only at negative polarity (`p = false`). -/
def GPol : Bool → GConcept CN RN → Prop
  | _, .top => True
  | _, .bot => True
  | p, .atom A => Aux A → p = false
  | p, .not C => GPol (!p) C
  | p, .and C E => GPol p C ∧ GPol p E
  | p, .or C E => GPol p C ∧ GPol p E
  | p, .ex _ C => GPol p C
  | p, .all _ C => GPol p C

/-- No helper. -/
def CNoP : Concept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom A => ¬ Aux A
  | .natom A => ¬ Aux A
  | .and C E => CNoP C ∧ CNoP E
  | .or C E => CNoP C ∧ CNoP E
  | .ex _ C => CNoP C
  | .all _ C => CNoP C

def XNoP : CAxG CN RN → Prop
  | .atLeast _ A _ C => CNoP Aux A ∧ CNoP Aux C
  | .atMost _ A _ C => CNoP Aux A ∧ CNoP Aux C
  | .atLeastRec _ _ C A => CNoP Aux A ∧ CNoP Aux C
  | .func _ => True

/-- **Helpers in KM's sorted source**: in the clauses `l ⊑ H` of `DT`, or
only at negative polarity; not in number restrictions, class assertions
(positively), nominals or Self axioms. -/
structure AuxOK (nom : Ind → CN) (DT : List (Axiom CN RN)) (s' : SrcX CN RN Ind) : Prop where
  o : ∀ ax ∈ s'.src.base.O, (∃ N A, ax = .sub (.atom N) (.atom A) ∧ ax ∈ DT ∧ ¬ Aux N ∧ Aux A) ∨
    (∃ C E, ax = .sub C E ∧ GPol Aux false C ∧ GPol Aux true E) ∨ (∃ P Q, ax = .rsub P Q)
  x : ∀ ax ∈ s'.src.base.X, XNoP Aux ax
  cas : ∀ p ∈ s'.src.base.Ab.cas, GPol Aux true p.1
  S : ∀ o ∈ s'.src.base.S, ¬ Aux (nom o)
  selfs : s'.selfs = []

end Pol

/-! ## The normalized model -/

section Norm

variable {D : Type} (Aux : CN → Prop) (DT : List (Axiom CN RN)) (M : DInterp CN RN D)

/-- Every helper read as the union of the literals that imply it. -/
def normI : DInterp CN RN D :=
  ⟨fun A d => (Aux A ∧ ∃ N, ¬ Aux N ∧ Axiom.sub (.atom N) (.atom A) ∈ DT ∧ M.conc N d) ∨
    (¬ Aux A ∧ M.conc A d), M.role⟩

variable {Aux DT M}

theorem normI_other {A : CN} (hA : ¬ Aux A) (d : D) : (normI Aux DT M).conc A d ↔ M.conc A d := by
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h hA
    · exact h
  · exact fun h => Or.inr ⟨hA, h⟩

theorem gext_pol (hsub : ∀ N A, Axiom.sub (.atom N) (.atom A) ∈ DT → ∀ d, M.conc N d → M.conc A d) :
    ∀ (C : GConcept CN RN) (p : Bool), GPol Aux p C → ∀ d,
      (p = true → gext M C d → gext (normI Aux DT M) C d) ∧
        (p = false → gext (normI Aux DT M) C d → gext M C d) := by
  intro C
  induction C with
  | top => intro p _ d; exact ⟨fun _ h => h, fun _ h => h⟩
  | bot => intro p _ d; exact ⟨fun _ h => h, fun _ h => h⟩
  | atom A =>
    intro p h d
    refine ⟨fun hp hA => ?_, fun _ hA => ?_⟩
    · have : ¬ Aux A := fun a => by have := h a; rw [hp] at this; cases this
      exact Or.inr ⟨this, hA⟩
    · rcases hA with ⟨-, N, -, hinc, hN⟩ | ⟨-, hA⟩
      · exact hsub N A hinc d hN
      · exact hA
  | not C ih =>
    intro p h d
    have ih' := ih (!p) h d
    cases p
    · exact ⟨fun e => absurd e (by decide), fun _ hn hc => hn (ih'.1 rfl hc)⟩
    · exact ⟨fun _ hn hc => hn (ih'.2 rfl hc), fun e => absurd e (by decide)⟩
  | and C E ih1 ih2 =>
    intro p h d
    have h1 := ih1 p h.1 d
    have h2 := ih2 p h.2 d
    exact ⟨fun hp hc => ⟨h1.1 hp hc.1, h2.1 hp hc.2⟩, fun hp hc => ⟨h1.2 hp hc.1, h2.2 hp hc.2⟩⟩
  | or C E ih1 ih2 =>
    intro p h d
    have h1 := ih1 p h.1 d
    have h2 := ih2 p h.2 d
    exact ⟨fun hp hc => hc.elim (fun a => Or.inl (h1.1 hp a)) (fun b => Or.inr (h2.1 hp b)),
      fun hp hc => hc.elim (fun a => Or.inl (h1.2 hp a)) (fun b => Or.inr (h2.2 hp b))⟩
  | ex R C ih =>
    intro p h d
    exact ⟨fun hp ⟨e, he, hc⟩ => ⟨e, he, (ih p h e).1 hp hc⟩,
      fun hp ⟨e, he, hc⟩ => ⟨e, he, (ih p h e).2 hp hc⟩⟩
  | all R C ih =>
    intro p h d
    exact ⟨fun hp hA e he => (ih p h e).1 hp (hA e he), fun hp hA e he => (ih p h e).2 hp (hA e he)⟩

theorem ext_noP : ∀ (C : Concept CN RN), CNoP Aux C → ∀ d, ext (normI Aux DT M) C d ↔ ext M C d := by
  intro C
  induction C with
  | top => intro _ d; exact Iff.rfl
  | bot => intro _ d; exact Iff.rfl
  | atom A => intro h d; exact normI_other h d
  | natom A => intro h d; exact not_congr (normI_other h d)
  | and C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | or C E ih1 ih2 => intro h d; simp only [ext]; rw [ih1 h.1, ih2 h.2]
  | ex R C ih =>
    intro h d; simp only [ext]
    exact ⟨fun ⟨e, he, hc⟩ => ⟨e, he, (ih h e).1 hc⟩, fun ⟨e, he, hc⟩ => ⟨e, he, (ih h e).2 hc⟩⟩
  | all R C ih =>
    intro h d; simp only [ext]
    exact ⟨fun hA e he => (ih h e).1 (hA e he), fun hA e he => (ih h e).2 (hA e he)⟩

theorem als_noP {n : ℕ} {r : Role RN} {C : Concept CN RN} (hC : CNoP Aux C) (d : D) :
    ALS (normI Aux DT M) n r C d ↔ ALS M n r C d := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, fun i => ⟨(h i).1, (ext_noP C hC _).1 (h i).2⟩⟩
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, fun i => ⟨(h i).1, (ext_noP C hC _).2 (h i).2⟩⟩

variable (nom : Ind → CN) in
/-- **The normalized model of KM's sorted source.** -/
theorem fmodel_norm {s' : SrcX CN RN Ind} (hA : AuxOK Aux nom DT s') (hdt : ∀ ax ∈ DT, ax ∈ s'.src.base.O)
    {ind : Ind → D} (hm : FModelX nom M ind s') : FModelX nom (normI Aux DT M) ind s' := by
  obtain ⟨⟨⟨⟨⟨⟨hD, hX⟩, hR⟩, hc, hr, h0⟩, hN, hn, hd⟩, hsa⟩, -⟩ := hm
  have hsub : ∀ N A, Axiom.sub (.atom N) (.atom A) ∈ DT → ∀ d, M.conc N d → M.conc A d :=
    fun N A h d hN => hD _ (hdt _ h) d hN
  refine ⟨⟨⟨⟨⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, hR⟩, fun p hp => ?_, hr, h0⟩, fun o ho e => ?_,
    hn, hd⟩, hsa⟩, fun x hx => by rw [hA.selfs] at hx; simp at hx⟩
  · rcases hA.o ax hax with ⟨N, A, rfl, hin, hN, hAx⟩ | ⟨C, E, rfl, hC, hE⟩ | ⟨P, Q, rfl⟩
    · intro d hNd
      exact Or.inl ⟨hAx, N, hN, hin, (normI_other hN d).1 hNd⟩
    · intro d hCd
      exact (gext_pol hsub E true hE d).1 rfl (hD _ hax d ((gext_pol hsub C false hC d).2 rfl hCd))
    · exact hD _ hax
  · have hx := hX ax hax
    have hp := hA.x ax hax
    cases ax with
    | atLeast n A r C =>
      intro d hAd
      exact (als_noP hp.2 d).2 (hx d ((ext_noP A hp.1 d).1 hAd))
    | atMost n A r C =>
      intro d hAd hal
      exact hx d ((ext_noP A hp.1 d).1 hAd) ((als_noP hp.2 d).1 hal)
    | atLeastRec n r C A =>
      intro d hal
      exact (ext_noP A hp.1 d).2 (hx d ((als_noP hp.2 d).1 hal))
    | func r => exact hx
  · exact (gext_pol hsub p.1 true (hA.cas p hp) _).1 rfl (hc p hp)
  · rw [normI_other (hA.S o ho)]; exact hN o ho e

/-- The label sets of the normalized model are helper-closed. -/
theorem auxClosed_norm (d : D) : AuxClosedL Aux DT (fun N => (normI Aux DT M).conc N d) := by
  rintro A hAx (⟨-, N, hN, hin, hNd⟩ | ⟨h, -⟩)
  · exact ⟨N, hN, (normI_other hN d).2 hNd, hin⟩
  · exact absurd hAx h

end Norm

/-! ## The answers with `RealizeA` -/

section Answers

variable {Dm Om : CN} {U : RN → Prop} {Dn Neg Aux : CN → Prop} (dtI : CN → V → Prop) (nom : Ind → CN)
  {DT : List (Axiom CN RN)}

theorem realizes_existsA {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s')
    (hre : RealizeA Dn Neg Aux dtI DT) {D : Type} {M : DInterp CN RN D} {ind : Ind → D}
    (hm : FModelX nom M ind s') (hcl : ∀ d, AuxClosedL Aux DT (fun N => M.conc N d)) :
    ∃ val : DatD Dm M → V, Realizes Dn Neg dtI M val := by
  have hD := hm.1.1.1.1.1.1
  have : ∀ d : DatD Dm M, ∃ v, (∀ N, Dn N → M.conc N d.1 → dtI N v) ∧
      ∀ N, Neg N → dtI N v → M.conc N d.1 := by
    intro d
    apply hre (fun N => M.conc N d.1) _ (hcl d.1)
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

/-- **Subsumption between object class names with `RealizeA`.** -/
theorem fentailsX_real_iffA {s s' : SrcX CN RN Ind} (h : SortedOfR Dm U Dn Neg Om nom DT s s')
    (hA : AuxOK Aux nom DT s') (hre : RealizeA Dn Neg Aux dtI DT) (hds : DtSound Dn dtI DT)
    {A B : CN} (hAD : A ≠ Dm) (hAO : A ≠ Om) (hBD : B ≠ Dm) (hBO : B ≠ Om) (hAa : ¬ Aux A)
    (hBa : ¬ Aux B) (hAs : Axiom.sub (.and (.atom A) (.atom Dm)) .bot ∈ s'.src.base.O) :
    FEntailsX nom s' A B ↔ FEntailsR U Dn dtI nom s A B := by
  constructor
  · intro hE Obj R ind hR hm x hx
    have hm' := fmodelX_of_real dtI nom h hds hR hm
    exact (fillR_conc hBD hBO _).1 (hE _ _ _ hm' (.inl x) ((fillR_conc hAD hAO _).2 hx))
  · intro hE D M ind hm d hd
    have hm' := fmodel_norm nom hA h.dtk hm
    have hd' : (normI Aux DT M).conc A d := (normI_other hAa d).2 hd
    have hdo : ¬ (normI Aux DT M).conc Dm d := fun hdm => hm'.1.1.1.1.1.1 _ hAs d ⟨hd', hdm⟩
    obtain ⟨val, hv⟩ := realizes_existsA dtI nom h hre hm' auxClosed_norm
    exact (normI_other hBa d).1 (hE _ _ _ (realR_isReal dtI (msorts_of nom h hm'))
      (fmodelR_of_sorted dtI nom h hm' hv) ⟨d, hdo⟩ hd')

/-- **Consistency with `RealizeA`**, for a source with an individual. -/
theorem fconsistentX_real_iffA [Nonempty Ind] {s s' : SrcX CN RN Ind}
    (h : SortedOfR Dm U Dn Neg Om nom DT s s') (hA : AuxOK Aux nom DT s')
    (hre : RealizeA Dn Neg Aux dtI DT) (hds : DtSound Dn dtI DT) :
    FConsistentX nom s' ↔ FConsistentR U Dn dtI nom s := by
  constructor
  · rintro ⟨D, M, ind, -, hm⟩
    have hm' := fmodel_norm nom hA h.dtk hm
    obtain ⟨val, hv⟩ := realizes_existsA dtI nom h hre hm' auxClosed_norm
    obtain ⟨a⟩ := ‹Nonempty Ind›
    exact ⟨_, _, _, ⟨⟨ind a, pinned_objR nom h hm' a⟩⟩, realR_isReal dtI (msorts_of nom h hm'),
      fmodelR_of_sorted dtI nom h hm' hv⟩
  · rintro ⟨Obj, R, ind, ⟨x⟩, hR, hm⟩
    exact ⟨_, _, _, ⟨.inl x⟩, fmodelX_of_real dtI nom h hds hR hm⟩

end Answers

/-! ## Non-vacuity: `DataRealX.NV` without helpers -/

namespace NV

open DataRealX.NV

theorem nv_auxOK : AuxOK (fun _ : Fin 8 => False) nom DT s' := by
  refine ⟨fun ax hax => ?_, fun _ h => by simp [s'] at h, fun p hp => ?_, fun _ h => by simp [s'] at h, rfl⟩
  · simp only [s', List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact Or.inr (Or.inl ⟨_, _, rfl, by simp [GPol], by simp [GPol]⟩)
  · simp [s'] at hp; rcases hp with rfl | rfl <;> simp [GPol]

/-- **`A ⊑ C` in the real semantics through `fentailsX_real_iffA`.** -/
theorem nv_entails_realA : FEntailsR U Dn dtI nom s 0 2 :=
  (fentailsX_real_iffA (Aux := fun _ => False) dtI nom nv_sorted nv_auxOK (realizeA_of nv_realize)
    nv_dtSound (by decide) (by decide) (by decide) (by decide) id id (by simp [s'])).1 nv_entails_km

end NV

end ContextCalculus.CBAlg.DataRealXA
