import ContextCalculus.CBAlg.GroundEqRunN

/-!
# H5 on the router with merged individuals: no run hypothesis

`GroundEqRoute`'s route theorems (`kmK_consistent_iff`, `eq_route_*`,
`km_composedXE_*`) ask, for an ABox with a role assertion, that KM's
saturated ground state merges no two individuals (`EqHyp.run`).  Here the
same theorems with `GroundEqRunN.km_eq_run_consistent_iffN` in place of
the no-merge readout: the tune meets `TuneOKN` (`TuneOK` plus `SymMono` and
`OwnerMajor`; realised by KM's owner-major ranks `gtrO`, `glrO`:
`tuneOKN_O`), and the route has no hypothesis on the run (`EqHypN`).
-/

namespace ContextCalculus.CBAlg.GroundEqRoute

open ContextCalculus.PropRes ContextCalculus.CBAlg EqGlobal Ground

set_option linter.unusedSectionVars false

/-! ## The tune -/

section RunN

open EqProc EqRust GroundEqRun GroundEqSound GroundEq GroundEqModel GroundEqKM GroundEqNK
  GroundEqNOwner GroundEqNRankO GroundEqRunN

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol] [DecidableEq Ind]
  [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind]

/-- What the order side of the run with merged individuals needs: `TuneOK`,
role symbols over one term ordered by their individual, Skolem terms by
their owner first. -/
structure TuneOKN (t : TuneE F Con Rol Ind) : Prop extends TuneOK t where
  sym : SymMono t.tr t.lr
  owner : OwnerMajor t.tr

/-- KM's owner-major ranks as a tune. -/
noncomputable def tuneO : TuneE F Con Rol Ind :=
  ⟨fun x => (Fintype.equivFin _ x).val, fun x => (Fintype.equivFin _ x).val, gtrO, glrO⟩

/-- **The owner-major ranks meet `TuneOKN`** for every finite signature. -/
theorem tuneOKN_O : TuneOKN (tuneO : TuneE F Con Rol Ind) :=
  ⟨⟨fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h),
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h), gtrO_inj, gtrO_low, glrO_ord⟩,
    glrO_sym, gtrO_owner⟩

variable {O : List (OClauseE F Con Rol)} {A : List (GA F Con Rol Ind)} {t : TuneE F Con Rol Ind}

/-- **Consistency off KM's run with merged individuals**: any ABox of facts
between individuals, no hypothesis on the run. -/
theorem kmK_consistent_iffN (hg : ∀ oc ∈ O, GuardedE oc) (hA : ∀ a ∈ A, IndFact a)
    (ht : TuneOKN t) (hineq : IneqOK O) :
    ConsistentK O A ↔ PClause.bot ∉ (ksat (kmK O A t)).1 := by
  have hwf := kmK_wf hg hA ht.toTuneOK
  have hc : Compat (kmK O A t).P (fun _ => rlr t.fr t.rid none) :=
    rlr_compat ht.frInj rustSetupE_mx rustSetupE_mxl none
  exact km_eq_run_consistent_iffN hwf ht.ord ht.sym ht.owner hc
    (fun _ => rlr_ordOK ht.frInj ht.ridInj none) hineq

end RunN

/-! ## The source -/

section SourceN

open Front FrontQ FrontQG FrontSRIQ FrontABox AboxSep AtLeastGround GroundSRI EqRust GroundEqRun
  GroundEqSound GroundEqModel GroundEqKM

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind]

variable {intro : Concept CN RN → Bool} {rs : List RN} {O : List (Axiom CN RN)}
  {X : List (CAxG CN RN)} {Ab : ABox CN RN Ind}

theorem kmQ_consistentKN (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOKN t) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔ PClause.bot ∉ (ksat (kmQ intro rs O X Ab t)).1 := by
  rw [atl_consistent_iff hcov hneg hcg hng hab,
    ← consistent_eO_iff (extra := namesE CN RN) (trAQ_ind Ab), ← consistentK_iff_AE]
  have h1 := eO_guarded (Af := trAQ Ab) (extra := namesE CN RN) (trQA_guarded (intro := intro) O rs X Ab)
  have h2 := eA_indFact (L := trQA intro O rs X Ab) (extra := namesE CN RN) (trAQ_ind (CN := CN) (RN := RN) Ab)
  have h3 := eO_ineq (Af := trAQ Ab) (extra := namesE CN RN) (trQA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab))
  have h4 := kmK_consistent_iffN h1 h2 ht h3
  convert h4 using 4

/-- **H5 from the source with merged individuals, consistency.**  An ALCHI
ontology with number restrictions and an ABox of class and role assertions,
without RBox, is consistent iff KM's saturated ground state has no empty
clause.  No hypothesis on the run. -/
theorem eq_route_consistent_iffN (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOKN t) :
    SGConsistentA O X ⟨[], []⟩ Ab [] ↔ PClause.bot ∉ (ksat (kmQ intro rs O X Ab t)).1 :=
  kmQ_consistentKN hcov hneg hcg hng hab ht

/-- **H5 from the source with merged individuals, subsumption.** -/
theorem eq_route_entails_iffN (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    {t : TuneE (QEF intro rs O X Ab) (QEC intro rs O X Ab) (QER intro rs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    SGEntailsA O X ⟨[], []⟩ Ab [] A B ↔
      (PClause.bot ∈ (ksat (kmQ intro rs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmQ intro rs O X Ab t)).2 (.inl (some (qname intro rs O X Ab A))) ∨
        unitG (.p (.c (qname intro rs O X Ab B)) none) ∈
          (ksat (kmQ intro rs O X Ab t)).2 (.inl (some (qname intro rs O X Ab A)))) := by
  have hC := kmQ_consistentKN hcov hneg hcg hng hab ht
  rw [atl_consistent_iff hcov hneg hcg hng hab] at hC
  have hE := kmK_entails_iff (eO_guarded (trQA_guarded O rs X Ab)) (eA_indFact (trAQ_ind Ab))
    ht.toTuneOK (eO_ineq trQA_ineq) (qname intro rs O X Ab A) (qname intro rs O X Ab B)
  rw [atl_entails_iff hcov hneg hcg hng hab, entailsAE_sep (trQA_guarded O rs X Ab), hC, not_not,
    ← hE]
  unfold qname
  rw [entails_eO_iff (mem_eSC A) (mem_eSC B)]

end SourceN

/-! ## The router -/

section RouterN

open FrontRIA Front FrontQ FrontSRIQ FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg
  NomSRI NomSRIDiff FrontTrans EqRust EqProc Composed ComposedI ComposedP FrontPos FrontPosS Redirect
  EngineLoop SoundB GroundSk PredK FrontSelf FrontSelfE FrontSRIQX FrontSRIQXL ComposedX ComposedXL
  GroundSelf ComposedXA FrontSRIQXQ ComposedXQ GroundSelfSRI ComposedXR AtLeastGround ComposedXN
  AtLeastSRI ComposedXS AtLeastSRIC ComposedXSC GroundEqRun GroundEqModel GroundEqKM

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]

attribute [local irreducible] saturateE runE Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype RN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
  {encs : List (Enc CN RN)}

/-- The hypotheses of the new route with merged individuals: `EqHyp`
without `run`, with the tune meeting `TuneOKN`. -/
structure EqHypN (s : SrcX CN RN Ind) (te : TuneXE intro rs s) : Prop where
  cov : Covers s.src.base.O rs
  neg : NegCover intro s.src.base.O
  cg : ∀ ax ∈ s.src.base.X, CovG rs ax
  ng : ∀ ax ∈ s.src.base.X, NegG intro ax
  ab : ABoxOK rs s.src.base.Ab
  tune : TuneOKN te

variable {nom : Ind → CN}

/-- **All CB routes with number restrictions and individuals (H5 with merged individuals included),
subsumption.**  The hypotheses of the other routes are needed only for
sources that do not take the new route (`¬ EqRoute s`, and below it
`¬ AtlSCRoute s`, `¬ AtlSRoute s`, `¬ AtlRoute s`), so the statement is not
vacuous on the new routes' sources (the inherited `hG` asks for
`GroundHyp`, whose `noX` fails there). -/
theorem km_composedXEN_entails (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s) {A B : CN}
    (hD : routeXE s ≠ .xsc (.xs (.xn (.xr (.xa (.x .decline))))))
    (hS : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src = .skip → TBoxHyp (renS ρ s.src.base) t)
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPQ : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosQHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P A B)
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHypN s te)
    (hA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S A)
    (hB : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → ¬ NomName nom s.src.base.S B) :
    FEntailsX nom s A B ↔ kmEntailsXE s ρ t P tq ta tr tn ts tc te A B := by
  unfold kmEntailsXE
  by_cases hr : EqRoute s
  · have H := hXE (routeXE_eq hr)
    rw [routeXE_eq hr, fentailsX_eq nom hr.2]
    convert eq_route_entails_iffN H.cov H.neg H.cg H.ng H.ab H.tune A B using 4
  · rw [routeXE_xsc hr]
    exact km_composedXSC_entails s ρ hq t P tq ta tr tn ts tc
      (fun h => hD (by rw [routeXE_xsc hr, h])) (hS hr) (hT hr) (hG hr) (hP hr) (hPQ hr)
      (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr) (hXC hr) (hA hr) (hB hr)

/-- **All CB routes with number restrictions and individuals (H5 with merged individuals included),
consistency.**  As for subsumption, the other routes' hypotheses only off
their new routes. -/
theorem km_composedXEN_consistent (s : SrcX CN RN Ind) (ρ : Ind → Ind) (hq : RepOK ρ s.src)
    (t : Tune nom intro rs encs (renS ρ s.src.base)) (P : PosTune CN RN Ind) (tq : TuneXQ intro rs encs s)
    (ta : TuneA intro rs s) (tr : TuneR intro rs encs s) (tn : TuneN intro rs s)
    (ts : TuneS intro rs encs s) (tc : TuneSC intro rs encs s) (te : TuneXE intro rs s)
    (hD : routeXE s ≠ .xsc (.xs (.xn (.xr (.xa (.x .decline))))))
    (hT : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeI s.src ≠ .skip → TBoxOnly (renS ρ s.src.base) →
      TBoxHyp (renS ρ s.src.base) t)
    (hG : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .ground → ¬ TBoxOnly (renS ρ s.src.base) →
      GroundHyp (renS ρ s.src.base) t)
    (hP : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      PosHyp (nom := nom) (intro := intro) (rs := rs) (encs := encs) s.src P)
    (hPs : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos →
      ∀ c ∈ P.SG, ValidB (frS intro s.src.base.O rs (mkS encs)) (nomS nom) ∅ c)
    (hPc : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → s.selfs = [] → routeP s.src = .pos → PClause.bot ∉ P.SG →
      ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
        PosRunOK (frS intro s.src.base.O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q))))
    (hX : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeX s = .self → SelfHypQ s tq)
    (hXA : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXA s = .selfA → SelfAHyp s ta)
    (hXR : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → ¬ AtlRoute s → routeXR s = .selfR → SelfRHyp s tr)
    (hXN : ¬ EqRoute s → ¬ AtlSCRoute s → ¬ AtlSRoute s → routeXN s = .atl → AtlHyp s tn)
    (hXS : ¬ EqRoute s → ¬ AtlSCRoute s → routeXS s = .atlS → AtlSHyp s ts)
    (hXC : ¬ EqRoute s → routeXSC s = .atlSC → AtlSCHyp s tc)
    (hXE : routeXE s = .eq → EqHypN s te) :
    FConsistentX nom s ↔ kmConsistentXE s ρ t P tq ta tr tn ts tc te := by
  unfold kmConsistentXE
  by_cases hr : EqRoute s
  · have H := hXE (routeXE_eq hr)
    rw [routeXE_eq hr, fconsistentX_eq nom hr]
    convert eq_route_consistent_iffN H.cov H.neg H.cg H.ng H.ab H.tune using 4
  · rw [routeXE_xsc hr]
    exact km_composedXSC_consistent s ρ hq t P tq ta tr tn ts tc
      (fun h => hD (by rw [routeXE_xsc hr, h])) (hT hr) (hG hr) (hP hr) (hPs hr) (hPc hr)
      (hX hr) (hXA hr) (hXR hr) (hXN hr) (hXS hr) (hXC hr)

end RouterN

end ContextCalculus.CBAlg.GroundEqRoute
