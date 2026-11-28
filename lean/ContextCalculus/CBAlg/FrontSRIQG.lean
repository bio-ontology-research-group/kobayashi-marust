import ContextCalculus.CBAlg.FrontQG

/-!
# SRIQ with general number restrictions, end to end

`FrontSRIQ` with the cardinality axioms of `FrontQG` (inverse roles,
complex fillers and left-hand sides): KM's clause set `kmSG` is `trG`'s
clauses (`Front.tr` and the definers of the cardinality concepts), the
marker clauses, and the cardinality clauses over definers.  The closure
argument needs the roles of `≤`, `≥ ⊑` and `Functional` to be simple
(`CardSimpleG`); the marker families may encode consumers among the
definer clauses of the cardinality concepts (`EncOK (trG …)`).

`km_sriqg_enc_entails_iff` (and `unsat`, `consistent`): one run of the
engine's instance on `kmSG` gives exactly the answers of the source with
its RBox.
-/

namespace ContextCalculus.CBAlg.FrontSRIQG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard
  EqGlobal FrontSRIQ FrontQG

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]

def SModelG {D : Type} (I : DInterp CN RN D) (O : List (Axiom CN RN)) (X : List (CAxG CN RN))
    (Rb : RBox (RSym RN)) : Prop :=
  GModel I O X ∧ RModel (rI I) Rb

def SGEntails (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModelG I O X Rb → ∀ d, I.conc A d → I.conc B d

def SGUnsat (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (A : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D), SModelG I O X Rb → ∀ d, ¬ I.conc A d

def SGConsistent (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D), Nonempty D ∧ SModelG I O X Rb

variable (intro : Concept CN RN → Bool)

def kmSG (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN))
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClauseE (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  (frB (trG intro O rs X) Mk).map embE ++ (cardG X).map (mapOCE id Sum.inl id)

/-- Number restrictions over simple roles. -/
def CardSimpleG (Rb : RBox (RSym RN)) (X : List (CAxG CN RN)) : Prop :=
  ∀ ax ∈ X, match ax with
    | .atLeast .. => True
    | .atMost _ _ r _ => Simple Rb (rsym r)
    | .atLeastRec _ r _ _ => Simple Rb (rsym r)
    | .func r => Simple Rb (rsym r)

variable {intro}
variable {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

theorem roleOf_rsym_out {t : OT (FQ CN RN)} (r : Role RN) :
    roleOf (mapOA id (Sum.inl : CSym CN RN → CM CN RN MK) id (OA.out (rsym r) t)) = some (rsym r) := rfl

theorem cardG_simple (hX : CardSimpleG Rb X) :
    ∀ oc ∈ (cardG X).map (mapOCE id (Sum.inl : CSym CN RN → CM CN RN MK) id), ∀ a ∈ oc.body,
      ∀ R, roleOf a = some R → Simple Rb R := by
  intro oc hoc a ha R hR
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h0
  have hs := hX _ (List.get_mem X k)
  generalize X.get k = ax at hk hs
  cases ax with
  | atLeast n A r B =>
    simp only [cardClG] at hk
    rcases List.mem_append.1 hk with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
      · simp only [List.mem_singleton] at ha0; subst ha0; simp [mapOA, roleOf] at hR
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
      simp only [List.mem_singleton] at ha0; subst ha0; simp [mapOA, roleOf] at hR
  | atMost n A r B =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    simp only [atMostCl, List.mem_cons] at ha0
    rcases ha0 with rfl | ha0
    · simp [mapOA, roleOf] at hR
    · obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha0
      · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs
      · simp [mapOA, roleOf] at hR
  | atLeastRec n r B A =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    obtain ⟨i, rfl | rfl⟩ := mem_succBody.1 ha0
    · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs
    · simp [mapOA, roleOf] at hR
  | func r =>
    simp only [cardClG, List.mem_singleton] at hk; subst hk
    simp only [functionalCl, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha0
    rcases ha0 with rfl | rfl <;>
    · simp only [mapOA, roleOf, id, Option.some.injEq] at hR; subst hR; exact hs

variable (intro)

theorem src_of_kmG (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D}
    (hJ : ModelE J (kmSG intro O rs X Mk)) :
    ∃ I : DInterp CN RN D, SModelG I O X Rb ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ
  have hfr : Model J (frB (trG intro O rs X) Mk) := model_embE.1 h1
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hfr
  have hK2 := closeR_modelE (subModel_of hsubO hfr) (cardG_simple hX) h2
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (trG intro O rs X) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hQ : ModelE K' (trQG intro O rs X) :=
    modelE_app.2 ⟨(modelE_embed K' _).2 htr, (modelE_push_iff id Sum.inl id).2 hK2⟩
  refine ⟨red (resI K'), ⟨red_gmodel hcov hneg hcg hng hQ, ?_⟩, fun A => rfl⟩
  exact rmodel_congr (fun U hU => rI_red (fun oc h => htr oc (List.mem_append_left _ h)) hinv U hU) hKR

theorem km_of_srcG (hms : MarkSound (trG intro O rs X) Rb Mk) {D : Type} {I : DInterp CN RN D}
    (hI : SModelG I O X Rb) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D, ModelE J (kmSG intro O rs X Mk) ∧
      ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQG_model intro I X hI.1 rs
  obtain ⟨hq1, hq2⟩ := modelE_app.1 hQ
  have htr : Model (resI (skQG I X)) (trG intro O rs X) := (modelE_embed _ _).1 hq1
  obtain ⟨m, hm⟩ := hms D (skQG I X) htr hI.2
  refine ⟨extM (skQG I X) m, modelE_app.2 ⟨model_embE.2 ?_, ?_⟩, fun A => rfl⟩
  · intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQG I X) m)).1 htr oc h
    · exact hm oc h
  · exact (modelE_push_iff id Sum.inl id (J := extM (skQG I X) m)).1 hq2

variable {intro}

theorem sriqg_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trG intro O rs X) Rb Mk) (A B : CN) :
    EntailsE (kmSG intro O rs X Mk) (.inl (.inl A)) (.inl (.inl B)) ↔ SGEntails O X Rb A B := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_srcG intro hms hI
    have := h D J hJ d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmG intro hcov hneg hcg hng hadm hsubO hX hinv hJ
    have := h D I hI d (by rw [hc]; exact hA)
    rwa [hc] at this

theorem sriqg_unsat_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trG intro O rs X) Rb Mk) (A : CN) :
    UnsatE (kmSG intro O rs X Mk) (.inl (.inl A)) ↔ SGUnsat O X Rb A := by
  constructor
  · intro h D I hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_srcG intro hms hI
    exact h D J hJ d (by rw [hc]; exact hA)
  · intro h D J hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmG intro hcov hneg hcg hng hadm hsubO hX hinv hJ
    exact h D I hI d (by rw [hc]; exact hA)

theorem sriqg_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trG intro O rs X) Rb Mk) :
    (∃ (D : Type) (J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D),
      ModelE J (kmSG intro O rs X Mk) ∧ Nonempty D) ↔ SGConsistent O X Rb := by
  constructor
  · rintro ⟨D, J, hJ, hne⟩
    obtain ⟨I, hI, -⟩ := src_of_kmG intro hcov hneg hcg hng hadm hsubO hX hinv hJ
    exact ⟨D, I, hne, hI⟩
  · rintro ⟨D, I, hne, hI⟩
    obtain ⟨J, hJ, -⟩ := km_of_srcG intro hms hI
    exact ⟨D, J, hJ, hne⟩

theorem trG_guarded : ∀ oc ∈ trG intro O rs X, oc.Guarded := by
  intro oc0 h0
  rcases List.mem_append.1 h0 with h0 | h0
  · exact tr_guarded intro O rs oc0 h0
  · obtain ⟨ax, -, h⟩ := List.mem_flatMap.1 h0
    cases ax with
    | atLeast n A r C =>
      rcases List.mem_append.1 h with h | h
      · exact defs_guarded intro A oc0 h
      · exact defs_guarded intro C oc0 h
    | atMost n A r C =>
      rcases List.mem_append.1 h with h | h
      · exact defs_guarded intro A oc0 h
      · exact defs_guarded intro C oc0 h
    | atLeastRec n r C A =>
      rcases List.mem_append.1 h with h | h
      · exact defs_guarded intro A oc0 h
      · exact defs_guarded intro C oc0 h
    | func r => cases h

theorem kmSG_guarded (hmg : ∀ oc ∈ Mk, oc.Guarded) : ∀ oc ∈ kmSG intro O rs X Mk, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    refine embE_guarded ?_
    rcases List.mem_append.1 h0 with h0 | h0
    · obtain ⟨oc1, h1, rfl⟩ := List.mem_map.1 h0
      exact guarded_map _ _ _ (trG_guarded oc1 h1)
    · exact hmg oc0 h0
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact guardedE_map _ _ _ (trQG_guarded (intro := intro) (O := O) (rs := rs) oc0 (List.mem_append_right _ h0))

theorem kmSG_ineq : IneqOK (kmSG intro O rs X Mk) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    simp [embE] at hp
  · have hc := ineqOK_map id (Sum.inl : CSym CN RN → CM CN RN MK) id (cardG_ineq X) oc h p hp
    exact ⟨creates_mono (fun c hc => List.mem_append_right _ hc) hc.1,
      creates_mono (fun c hc => List.mem_append_right _ hc) hc.2⟩

/-! ## One engine run, with KM's marker families -/

section EndToEnd

open EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)}

variable (intro O rs X encs) in
def symsSG : Finset (MCon CN RN) :=
  symsCE (kmSG intro O rs X (mkS encs)) ∪ Finset.univ.image (fun A => .inl (.inl A))

variable (intro O rs X encs) in
def sgname (A : CN) : FinOf (symsSG intro O rs X encs) := pull _ (.inl (.inl A))

theorem mem_symsSG (A : CN) : (.inl (.inl A) : MCon CN RN) ∈ symsSG intro O rs X encs :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

attribute [local irreducible] saturateE runE

variable {fr : GF (kmSG intro O rs X (mkS encs)) → ℕ} {rid : GR (kmSG intro O rs X (mkS encs)) → ℕ}

local notation "RG" => rustSetupE (finLE (kmSG intro O rs X (mkS encs)) (symsSG intro O rs X encs)) fr rid

theorem hsub_frB (hsubT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs) :
    ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) (mkS encs) := by
  intro p hp
  rw [← mapOC_inclC]
  exact mem_frB_T (List.mem_append_left _ (hsubT p hp))

theorem adm_trG (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncAdm Rb e) (hmir : Mirror ivS Rb) :
    ∀ oc ∈ frB (trG intro O rs X) (mkS encs), AdmS ivS Rb (frB (trG intro O rs X) (mkS encs)) oc :=
  adm_frB htr (fun r hr oc hoc => List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))) henc hmir

/-- **SRIQ with general number restrictions, end to end, subsumption for
every pair.** -/
theorem km_sriqg_enc_entails_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (A B : CN) :
    (PClause.bot ∈ saturateE RG (.inl (some (sgname intro O rs X encs A))) ∨
      unitG (.p (.c (sgname intro O rs X encs B)) none) ∈
        saturateE RG (.inl (some (sgname intro O rs X encs A)))) ↔ SGEntails O X Rb A B :=
  (km_gen_rust_entails_iff (kmSG_guarded (mkS_guarded encs)) kmSG_ineq Finset.subset_union_left
    hfr hrid (mem_symsSG A) (mem_symsSG B)).trans
    (sriqg_entails_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv (markSound_mkS (fun e he => (henc e he).1)) A B)

theorem km_sriqg_enc_unsat_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (A : CN) :
    PClause.bot ∈ saturateE RG (.inl (some (sgname intro O rs X encs A))) ↔ SGUnsat O X Rb A :=
  (km_gen_rust_unsat_iff (kmSG_guarded (mkS_guarded encs)) kmSG_ineq Finset.subset_union_left
    hfr hrid (mem_symsSG A)).trans
    (sriqg_unsat_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv (markSound_mkS (fun e he => (henc e he).1)) A)

theorem km_sriqg_enc_consistent_iff (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) :
    PClause.bot ∉ saturateE RG (.inl none) ↔ SGConsistent O X Rb :=
  (km_gen_rust_consistent_iff (kmSG_guarded (mkS_guarded encs)) kmSG_ineq Finset.subset_union_left
    hfr hrid).trans
    (sriqg_consistent_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv (markSound_mkS (fun e he => (henc e he).1)))

end EndToEnd

end ContextCalculus.CBAlg.FrontSRIQG
