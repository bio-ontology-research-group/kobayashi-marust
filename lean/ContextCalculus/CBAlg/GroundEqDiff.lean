import ContextCalculus.CBAlg.ComposedXH

/-!
# H5 with `DifferentIndividuals`

KM's frontend turns `DifferentIndividuals(a, b)` into the ground clause
`a ≈ b → ⊥` (`km ofn`, probe `s49/probes/d0.ofn`).  When the saturated
ground state of the run *without* those clauses has no positive equation
with an individual on its larger side (`GroundEqRole.NoIndK`), that clause
can never take part in an inference (its only literal is a body equation
between two individuals: Eq rewrites only the larger side, a Skolem term,
and nothing resolves it), so KM's state is the state of the run below plus
these inert clauses, and the published answers are those of this run.

* `km_eq_model_inj`: the model of `GroundEqModel.km_eq_model` names every
  individual by a different element (`dI` is injective).
* `km_eq_run_inj`, `kmK_inj`: KM's run (and its setup `kmK`) without the
  empty clause and with `NoIndK` has a model of the clauses and facts with
  an injective naming of the individuals.
* `eqS_inj_model`: the same for the source with its RBox and ABox (route
  `.eqS` of `ComposedXH`), through interning and `src_of_kmGA`.
* **`km_eqD_consistent_iff`**, **`km_eqD_entails_iff`**: with pairwise
  `DifferentIndividuals` assertions `ds` of distinct names, the source is
  consistent, and entails `A ⊑ B`, exactly as KM's run reads off, under
  the run condition `NoIndK`.  (Entailment: the disjoint union of the
  injective ABox model with a TBox countermodel keeps the naming
  injective.)
-/

namespace ContextCalculus.CBAlg.GroundEqDiff

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqModel GroundEqSound GroundEqRun

set_option linter.unusedSectionVars false

section Model

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind] [Fintype F] {O : List (OClauseE F Con Rol)} {KS : Finset (KC F Con Rol Ind)}

/-- **The joined model names the individuals injectively.** -/
theorem km_eq_model_inj [Fintype Ind] {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hK : KClosedC tr lr KS)
    (hH : KHypClosed tr lr O KS) (hsh : KShape tr KS) (hloc : KLocal KS)
    (hF : KForestClosed tr lr st gsucc KS) (hshF : EqGlobal.ShapeF st fr lrC)
    (hcl : EqGlobal.ClosedE O st fr lrC) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), Function.Injective ind ∧ ModelE I O ∧
      ∀ x, IndFact x → SubsumedK ⟨∅, {.a x}⟩ KS → holdsG I ind x := by
  obtain ⟨nf, J, hid, -, hfix, hsat, hsupp, -⟩ := km_ground_eq_modelC hord hlow hK hsh
  let g : GD F Con Rol Ind Ctx := ⟨st, fr, lrC, gsucc, tr, lr, nf, J⟩
  have h : JOK g O KS := ⟨hord, hlow, hsh, hF, hshF, hcl, hfix, hid, hsat, hsupp⟩
  refine ⟨DJ g, jI g, dI g, fun a b hab => ?_, jI_model h hloc hH hg hineq,
    fun x hx hs => jI_fact h hx hs⟩
  have := congrArg (fun p : DJ g => p.1.1) hab
  simpa [dI] using this

end Model

section Run

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind] [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  {K : KSetup F Con Rol Ind Ctx}

/-- **KM's run without the empty clause and without merged individuals has
a model with an injective naming.** -/
theorem km_eq_run_inj (hwf : K.WF) (hord : OrdOK K.tr K.lr)
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} (hc : EqProc.Compat K.P lrC)
    (hordC : ∀ v, OrdOK (EqGlobal.trk K.P.fr) (lrC v)) (hineq : EqGlobal.IneqOK K.P.O)
    (hnoind : GroundEqRole.NoIndK (ksat K).1) (hb : PClause.bot ∉ (ksat K).1) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), Function.Injective ind ∧
      ModelK I ind K.P.O K.A := by
  have hfix := ksat_fixed K
  have hS := shInv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hV := vinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hX := kinv_runK hwf (K := K) (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind)
    (Ctx := Ctx))
  have hloc := GroundEqRole.linv2_ksat_noind hwf hnoind
  obtain ⟨D, I, ind, hinj, hM, hfact⟩ := km_eq_model_inj (st := EqProc.stateE K.P (ksat K).2)
    (fr := K.P.fr) (lrC := lrC) (gsucc := gsuccK K (ksat K).1) hord hwf.low
    (GroundEqNBody.kclosedC_noBody (kclosed_of_fixed hfix))
    (GroundEqNBody.khyp_noBody (khyp_of_fixed hfix))
    (kshape_of hX hnoind hb)
    (fun c hc => hloc c (GroundEqNBody.noBody_sub _ hc))
    (GroundEqNBody.kforest_noBody (kforest_of_fixed hfix)) (shapeF_of hwf hS hordC)
    (EqProc.closedE_of_fixed hwf.P hc (roundE_fix hfix)) hwf.P.guarded hineq
  exact ⟨D, I, ind, hinj, hM, fun a ha => hfact a (hwf.abox a ha) (GroundEqNBody.subsumed_noBody
    (subK_self (stepK_mem hfix (Or.inl ⟨a, ha, rfl⟩))) (fun x hx => by simp at hx))⟩

end Run

section KM

open EqProc EqRust GroundEqRoute AtLeastGround

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]
  {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {t : TuneE F Con Rol Ind}

/-- **`kmK` without the empty clause and without merged individuals**: a
model of the clauses and facts with an injective naming. -/
theorem kmK_inj (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOK t) (hineq : EqGlobal.IneqOK O)
    (hnoind : GroundEqRole.NoIndK (ksat (kmK O A t)).1) (hb : PClause.bot ∉ (ksat (kmK O A t)).1) :
    ∃ (D : Type) (J : Interp F Con Rol D) (ind : Ind → D), Function.Injective ind ∧
      ModelAE J ind O A := by
  have hwf := kmK_wf hg hA ht
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid none) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl none
  obtain ⟨D, I, ind, hinj, hM⟩ := km_eq_run_inj hwf ht.ord hc
    (fun _ => rlr_ordOK ht.frInj ht.ridInj none) hineq hnoind hb
  exact ⟨D, I, ind, hinj, hM⟩

/-- **Without role facts KM's run merges no individuals** (`linv_runK`). -/
theorem kmK_noind (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOK t) (hc : ∀ a ∈ A, ∃ B o, a = .c B (.i o)) :
    GroundEqRole.NoIndK (ksat (kmK O A t)).1 :=
  noind_of_linv (linv_runK (kmK_wf hg hA ht) hc _)

end KM

section Source

open Front FrontQ FrontQG FrontSRIQ FrontRIA FrontSRIQG FrontABox AboxSep AtLeastGround GroundSRI
  AtLeastSRI GroundEqRoute GroundEqSRI

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

/-- **The source has a model with an injective naming** when KM's run has
no empty clause and merges no individuals. -/
theorem eqS_inj_model (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1)
    (hb : PClause.bot ∉ (ksat (kmS intro rs encs O X Ab t)).1) :
    ∃ (D : Type) (J : Interp (FQ CN RN) (MCon CN RN) (RSym RN) D) (ind : Ind → D),
      Function.Injective ind ∧ ModelAE J ind (LE_ intro rs encs O X) (trAS Ab) := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (GroundEqSRI.kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs))
  have h4 := kmK_inj h1 h2 ht h3 (t := t)
  obtain ⟨D, J, ind, hinj, hJ⟩ := h4 (by convert hnoind using 4) (by convert hb using 4)
  exact ⟨D, _, ind, hinj, modelE_push _ _ _ hJ.1,
    fun a ha => (holdsG_push _ _ _ J ind a).2 (hJ.2 _ (List.mem_map.2 ⟨a, ha, rfl⟩))⟩

/-- The source with `DifferentIndividuals` pairs `ds`. -/
def DiffModel {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind) (ds : List (Ind × Ind)) :
    Prop :=
  SModelGA I ind O X Rb Ab [] ∧ ∀ p ∈ ds, ind p.1 ≠ ind p.2

/-- **H5 with an RBox and `DifferentIndividuals`, consistency**, under the
run condition `NoIndK`. -/
theorem km_eqD_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds) ↔
      PClause.bot ∉ (ksat (kmS intro rs encs O X Ab t)).1 := by
  constructor
  · rintro ⟨D, I, ind, hI, -⟩
    exact (km_eqS_consistent_iff h ht (fun _ => hnoind)).1 ⟨D, I, ind, hI⟩
  · intro hb
    obtain ⟨D, J, ind, hinj, hJ⟩ := eqS_inj_model h ht hnoind hb
    obtain ⟨I, hI, -⟩ := src_of_kmGA intro h.cov h.neg h.cg h.ng
      (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir) (hsub_frB h.subT) h.simple h.inv h.ab hJ
    exact ⟨D, I, ind, hI, fun p hp he => hd p hp (hinj he)⟩

/-- Entailment with the `DifferentIndividuals` pairs is entailment without
them, under the run condition. -/
theorem sgEntails_of_diff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) {A B : CN}
    (hE : ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) :
    SGEntailsA O X Rb Ab [] A B := by
  have hc := km_eqS_consistent_iff h ht (fun _ => hnoind)
  by_cases hcons : SGConsistentA O X Rb Ab []
  · obtain ⟨D₁, J₁, ind₁, hinj, hJ₁⟩ := eqS_inj_model h ht hnoind (hc.1 hcons)
    refine (h.ent_iff A B).2 ((entailsAE_sep le_guarded _ _).2 (Or.inr ?_))
    intro D₂ I₂ hM₂ d hA
    have hS : ModelAE (sumI J₁ I₂) (fun o => .inl (ind₁ o)) (LE_ intro rs encs O X) (trAS Ab) :=
      ⟨sumI_modelE le_guarded hJ₁.1 hM₂, fun a ha => (holdsG_sumI J₁ I₂ ind₁ a).2 (hJ₁.2 a ha)⟩
    obtain ⟨I, hI, hcI⟩ := src_of_kmGA intro h.cov h.neg h.cg h.ng
      (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir) (hsub_frB h.subT) h.simple h.inv h.ab hS
    have hinj' : Function.Injective (fun o => (Sum.inl (ind₁ o) : D₁ ⊕ D₂)) :=
      fun a b hab => hinj (Sum.inl_injective hab)
    have := hE _ I _ ⟨hI, fun p hp he => hd p hp (hinj' he)⟩ (.inr d)
      (by rw [hcI]; exact hA)
    rw [hcI] at this
    exact this
  · intro D I ind hI
    exact absurd ⟨D, I, ind, hI⟩ hcons

/-- **H5 with an RBox and `DifferentIndividuals`, subsumption**, under the
run condition `NoIndK`: the same readout as without them. -/
theorem km_eqD_entails_iff (h : SRIHyp intro rs encs O X Rb Ab) {ds : List (Ind × Ind)}
    (hd : ∀ p ∈ ds, p.1 ≠ p.2)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hnoind : GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) (A B : CN) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), DiffModel I ind O X Rb Ab ds →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A))) ∨
        EqGlobal.unitG (.p (.c (sname intro rs encs O X Ab B)) none) ∈
          (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A)))) := by
  rw [← km_eqS_entails_iff h ht (fun _ => hnoind) A B]
  exact ⟨sgEntails_of_diff h hd ht hnoind, fun hE D I ind hI => hE D I ind hI.1⟩

/-- **Without role assertions KM's run merges no individuals** (the run
condition of the route holds). -/
theorem noind_of_noRas
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t) (hr : Ab.ras = []) :
    GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1 := by
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have hA := eA_conc (L := LE_ intro rs encs O X) (extra := namesEX CN RN) (trAS_conc (CN := CN) (RN := RN) (Ab := Ab) hr)
  have := kmK_noind h1 h2 ht hA
  convert this using 4

end Source

end ContextCalculus.CBAlg.GroundEqDiff
