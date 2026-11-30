import ContextCalculus.CBAlg.GroundEqDiffK
import ContextCalculus.CBAlg.GroundEqSRIC

/-!
# H5 with `DifferentIndividuals` and complex class assertions

`GroundEqDiff` (and `GroundEqDiffK`, on KM's run with the `a ≈ b → ⊥`
clauses) take class assertions of class names (`SRIHyp.ab`).  With data,
every data assertion is the complex class assertion `(∃u.{v})(a)` of KM's
sorted source, so the forced-data inputs with `DifferentIndividuals` need
the route on `kmSGA` (`GroundEqSRIC`).  The same argument as `GroundEqDiff`:

* `eqSC_inj_model`: KM's run without the empty clause and without merged
  individuals gives a model of the source (with complex class assertions)
  naming the individuals injectively;
* **`km_eqDC_consistent_iff`**, **`km_eqDC_entails_iff`**: the answers with
  the `DifferentIndividuals` pairs, read off KM's run with their clauses
  (`ksatD`), under `TuneOKN` and the run condition `NoIndK`;
* `noind_of_noRasC`: without role assertions the run condition holds.
-/

namespace ContextCalculus.CBAlg.GroundEqDiffC

open ContextCalculus.PropRes ContextCalculus.CBAlg Ground GroundEqKM GroundEqRun GroundEqRoute
  GroundEqDiffRun GroundEqDiff GroundEqDiffK GroundEqSRIC

set_option linter.unusedSectionVars false

open Front FrontQ FrontQG FrontSRIQ FrontRIA FrontSRIQG FrontABox AboxSep AtLeastGround GroundSRI
  AtLeastSRI AtLeastSRIC GroundEqSRI

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

theorem srcC (h : SRIHypC intro rs encs O X Rb Ab) {D : Type}
    {J : Interp (FQ CN RN) (MCon CN RN) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelAE J ind (LC_ intro rs encs O X Ab) (trAS Ab)) :
    ∃ I : DInterp CN RN D, SModelGA I ind O X Rb Ab [] ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) :=
  src_of_kmGAC intro h.cov h.neg h.cg h.ng (adm_trGA h.tr (fun e he => (h.enc e he).2) h.mir)
    (hsub_frBA h.subT) h.simple h.inv h.ab hJ

/-- **The source with complex class assertions has a model with an
injective naming** when KM's run has no empty clause and merges no
individuals. -/
theorem eqSC_inj_model
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1)
    (hb : PClause.bot ∉ (ksat (kmSC intro rs encs O X Ab t)).1) :
    ∃ (D : Type) (J : Interp (FQ CN RN) (MCon CN RN) (RSym RN) D) (ind : Ind → D),
      Function.Injective ind ∧ ModelAE J ind (LC_ intro rs encs O X Ab) (trAS Ab) := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab))
  have h2 := eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSGA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab) (Mk := mkS encs))
  have h4 := kmK_inj h1 h2 ht h3 (t := t)
  obtain ⟨D, J, ind, hinj, hJ⟩ := h4 (by convert hnoind using 4) (by convert hb using 4)
  exact ⟨D, _, ind, hinj, modelE_push _ _ _ hJ.1,
    fun a ha => (holdsG_push _ _ _ J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩

/-- **Consistency with `DifferentIndividuals` and complex class
assertions**, on KM's run without their clauses. -/
theorem km_eqDC_consistent_iff0 (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (hnoind : GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksat (kmSC intro rs encs O X Ab t)).1 := by
  constructor
  · rintro ⟨D, I, ind, hI, -⟩
    exact (km_eqSC_consistent_iffN h ht).1 ⟨D, I, ind, hI⟩
  · intro hb
    obtain ⟨D, J, ind, hinj, hJ⟩ := eqSC_inj_model ht.toTuneOK hnoind hb
    obtain ⟨I, hI, -⟩ := srcC h hJ
    exact ⟨D, I, ind, hI, fun p hp he => hd p hp (hinj he)⟩

theorem sgEntails_of_diffC (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (hnoind : GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1) {A B : CN}
    (hE : ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) :
    SGEntailsA O X Rb Ab [] A B := by
  have hc := km_eqSC_consistent_iffN h ht
  by_cases hcons : SGConsistentA O X Rb Ab []
  · obtain ⟨D₁, J₁, ind₁, hinj, hJ₁⟩ := eqSC_inj_model ht.toTuneOK hnoind (hc.1 hcons)
    refine (h.ent_iff A B).2 ((entailsAE_sep lc_guarded _ _).2 (Or.inr ?_))
    intro D₂ I₂ hM₂ d hA
    have hS : ModelAE (sumI J₁ I₂) (fun o => .inl (ind₁ o)) (LC_ intro rs encs O X Ab) (trAS Ab) :=
      ⟨sumI_modelE lc_guarded hJ₁.1 hM₂, fun a ha => (holdsG_sumI J₁ I₂ ind₁ a).2 (hJ₁.2 a ha)⟩
    obtain ⟨I, hI, hcI⟩ := srcC h hS
    have hinj' : Function.Injective (fun o => (Sum.inl (ind₁ o) : D₁ ⊕ D₂)) :=
      fun a b hab => hinj (Sum.inl_injective hab)
    have := hE _ I _ ⟨hI, fun p hp he => hd p hp (hinj' he)⟩ (.inr d)
      (by rw [hcI]; exact hA)
    rw [hcI] at this
    exact this
  · intro D I ind hI
    exact absurd ⟨D, I, ind, hI⟩ hcons

/-- KM's saturated state on the route with complex class assertions and the
`DifferentIndividuals` clauses. -/
noncomputable abbrev ksatDC (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)
    (t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind)
    (ds : List (Ind × Ind)) :=
  ksatD (kmSC intro rs encs O X Ab t) (diffC t ds)

/-- **H5 with an RBox, complex class assertions and `DifferentIndividuals`,
consistency, on KM's run with the `a ≈ b → ⊥` clauses.** -/
theorem km_eqDC_consistent_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (hnoind : GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 := by
  rw [km_eqDC_consistent_iff0 h hd ht hnoind, ksatD_bot_iff _ (diffC_shape t ds)
    (noPosOn_of_noInd hnoind _)]

/-- **H5 with an RBox, complex class assertions and `DifferentIndividuals`,
subsumption, on KM's run with the `a ≈ b → ⊥` clauses.** -/
theorem km_eqDC_entails_iff (h : SRIHypC intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (hnoind : GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).1 ∨
        PClause.bot ∈ (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
          (.inl (some (snameC intro rs encs O X Ab A))) ∨
        EqGlobal.unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksatDC (intro := intro) (rs := rs) (encs := encs) O X Ab t ds).2
            (.inl (some (snameC intro rs encs O X Ab A)))) := by
  rw [ksatD_bot_iff _ (diffC_shape t ds) (noPosOn_of_noInd hnoind _),
    ksatD_ctx _ (diffC_shape t ds) (noPosOn_of_noInd hnoind _),
    ← km_eqSC_entails_iffN h ht A B]
  exact ⟨sgEntails_of_diffC h hd ht hnoind, fun hE D I ind hI => hE D I ind hI.1⟩

/-- **Without role assertions KM's run merges no individuals.** -/
theorem noind_of_noRasC
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hr : Ab.ras = []) :
    GroundEqRole.NoIndK (ksat (kmSC intro rs encs O X Ab t)).1 := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab))
  have h2 := eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have hA := eA_conc (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_conc (CN := CN) (RN := RN) (Ab := Ab) hr)
  have := GroundEqDiff.kmK_noind h1 h2 ht hA
  convert this using 4

end ContextCalculus.CBAlg.GroundEqDiffC
