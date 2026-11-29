import ContextCalculus.CBAlg.AtLeastSRI

/-!
# Complex class assertions with an RBox (and at-least restrictions)

`GroundSRI` and `AtLeastSRI` take class assertions of class names only
(`AtomicAB`).  KM's frontend gives an asserted complex concept `C(a)` its
definer `qn (nnf C)` with the definer's clauses (`Front.defs`) and the fact
`qn (nnf C)(a)`, as `FrontABox.trT`/`trA` do without an RBox.  This file adds
those clauses to the base list of the marker encoding:

* `trGA`: `trG`'s clauses and the definers of the asserted concepts;
  `kmSGA`: KM's clauses with the markers over that base list.
* `src_of_kmGAC`, `kmGAC_of_src`: the two model directions with an RBox and
  an ABox of complex class assertions (`ABoxOK`, the bridges of inverse roles
  in the asserted concepts).  The RBox closure keeps every concept and adds
  role pairs only; the admissibility hypothesis `AdmS` now ranges over the
  definer clauses of the asserted concepts too, so the closure keeps them
  true (an asserted `∀` over a non-simple role needs its marker family, as
  in the TBox).
* **`sriqgAC_consistent_iff`**, **`sriqgAC_entails_iff`**.
* **`km_atlSC_abox_run_consistent`**, **`km_atlSC_abox_run_entails`**: both
  read off one run of the engine's ground context on `dropNe (kmSGA …)` and
  the facts `trAS Ab` (the same facts as before: `trAS` already writes
  `qn (nnf C)(a)`).
* `kmSGA_atomic`: with class-name assertions only, `kmSGA` is `kmSG`, so the
  theorems of `AtLeastSRI` are the special case.
-/

namespace ContextCalculus.CBAlg.AtLeastSRIC

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround AtLeastSRI

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

section Source

variable (intro : Concept CN RN → Bool)

/-- `trG`'s clauses and the definers of the asserted concepts. -/
def trGA (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :
    List (OClause (FSym CN RN) (CSym CN RN) (RSym RN)) :=
  trG intro O rs X ++ Ab.cas.flatMap (fun p => defs intro (nnf true p.1))

/-- KM's clauses with complex class assertions: the markers over `trGA` and
the cardinality clauses. -/
def kmSGA (O : List (Axiom CN RN)) (rs : List RN) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)
    (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))) :
    List (OClauseE (FQ CN RN) (CM CN RN MK) (RSym RN)) :=
  (frB (trGA intro O rs X Ab) Mk).map embE ++ (cardG X).map (mapOCE id Sum.inl id)

variable {intro} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
  {Ab : ABox CN RN Ind}

/-- Class-name assertions have no definer clauses. -/
theorem trGA_atomic (hab : AtomicAB rs Ab) : trGA intro O rs X Ab = trG intro O rs X := by
  have : Ab.cas.flatMap (fun p => defs intro (nnf true p.1)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨A, hA⟩ := hab.1 p hp
    rw [hA]; rfl
  simp [trGA, this]

/-- **With class-name assertions only, `kmSGA` is `kmSG`.** -/
theorem kmSGA_atomic (hab : AtomicAB rs Ab) : kmSGA intro O rs X Ab Mk = kmSG intro O rs X Mk := by
  simp [kmSGA, kmSG, trGA_atomic hab]

/-- Class-name assertions are admitted (`ABoxOK`). -/
theorem aboxOK_of_atomic (hab : AtomicAB rs Ab) : ABoxOK rs Ab := by
  refine ⟨fun p hp => ?_, hab.2⟩
  obtain ⟨A, hA⟩ := hab.1 p hp
  rw [hA]; trivial

variable (intro) in
/-- **Completeness direction**: a model of KM's clauses and the facts gives a
model of the source, its RBox and its ABox of complex class assertions. -/
theorem src_of_kmGAC (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trGA intro O rs X Ab) Mk, AdmS ivS Rb (frB (trGA intro O rs X Ab) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trGA intro O rs X Ab) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hab : ABoxOK rs Ab) {D : Type}
    {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelAE J ind (kmSGA intro O rs X Ab Mk) (trAS Ab)) :
    ∃ I : DInterp CN RN D, SModelGA I ind O X Rb Ab [] ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ.1
  have hfr : Model J (frB (trGA intro O rs X Ab) Mk) := model_embE.1 h1
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hfr
  have hK2 := closeR_modelE (subModel_of hsubO hfr) (cardG_simple hX) h2
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have hta : Model (resI K') (trGA intro O rs X Ab) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have htr : Model (resI K') (trG intro O rs X) := fun oc h => hta oc (List.mem_append_left _ h)
  have hQ : ModelE K' (trQG intro O rs X) :=
    modelE_app.2 ⟨(modelE_embed K' _).2 htr, (modelE_push_iff id Sum.inl id).2 hK2⟩
  have hT : ModelA (resI K') ind (trT intro O rs Ab) (trA Ab) := by
    refine ⟨fun oc hoc => ?_, fun a ha => ?_⟩
    · rcases List.mem_append.1 hoc with h | h
      · exact htr oc (List.mem_append_left _ h)
      · exact hta oc (List.mem_append_right _ h)
    · rcases List.mem_append.1 ha with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact hJ.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact ⟨[rsym p.1], Gen.base _, _,
          hJ.2 _ (List.mem_append_right _ (List.mem_map_of_mem hp)), rfl⟩
  have hA := red_modelA hcov hneg hab hT
  refine ⟨red (resI K'), ⟨⟨red_gmodel hcov hneg hcg hng hQ, ?_⟩, hA.2.1, hA.2.2,
    fun _ h => by cases h⟩, fun A => rfl⟩
  exact rmodel_congr (fun U hU => rI_red (fun oc h => htr oc (List.mem_append_left _ h)) hinv U hU) hKR

variable (intro) in
/-- **Soundness direction**: a model of the source, its RBox and its ABox
extends to a model of KM's clauses and the facts. -/
theorem kmGAC_of_src (hms : MarkSound (trGA intro O rs X Ab) Rb Mk) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelGA I ind O X Rb Ab []) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D,
      ModelAE J ind (kmSGA intro O rs X Ab Mk) (trAS Ab) ∧ ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hA : DModelA I ind O Ab := ⟨hI.1.1.1, hI.2.1, hI.2.2.1⟩
  have hS := sk_modelA (intro := intro) (rs := rs) hA
  have hQ := skQG_model intro I X hI.1.1 rs
  obtain ⟨hq1, hq2⟩ := modelE_app.1 hQ
  have htr0 : Model (resI (skQG I X)) (trG intro O rs X) := (modelE_embed _ _).1 hq1
  have htr : Model (resI (skQG I X)) (trGA intro O rs X Ab) := by
    intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact htr0 oc h
    · exact hS.1 oc (List.mem_append_right _ h)
  obtain ⟨m, hm⟩ := hms D (skQG I X) htr hI.1.2
  refine ⟨extM (skQG I X) m, ⟨modelE_app.2 ⟨model_embE.2 ?_, ?_⟩, fun a ha => ?_⟩, fun A => rfl⟩
  · intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQG I X) m)).1 htr oc h
    · exact hm oc h
  · exact (modelE_push_iff id Sum.inl id (J := extM (skQG I X) m)).1 hq2
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact hS.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (sk_role I p.1 _ _).2 (hI.2.2.1 p hp)

/-- **Consistency** with complex class assertions. -/
theorem sriqgAC_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trGA intro O rs X Ab) Mk, AdmS ivS Rb (frB (trGA intro O rs X Ab) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trGA intro O rs X Ab) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trGA intro O rs X Ab) Rb Mk) (hab : ABoxOK rs Ab) :
    SGConsistentA O X Rb Ab [] ↔ ConsistentAE (kmSGA intro O rs X Ab Mk) (trAS Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, -⟩ := kmGAC_of_src intro hms hI
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨I, hI, -⟩ := src_of_kmGAC intro hcov hneg hcg hng hadm hsubO hX hinv hab hJ
    exact ⟨D, I, ind, hI⟩

/-- **Subsumption between class names** with complex class assertions. -/
theorem sriqgAC_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trGA intro O rs X Ab) Mk, AdmS ivS Rb (frB (trGA intro O rs X Ab) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trGA intro O rs X Ab) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trGA intro O rs X Ab) Rb Mk) (hab : ABoxOK rs Ab)
    (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      EntailsAE (kmSGA intro O rs X Ab Mk) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J ind hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmGAC intro hcov hneg hcg hng hadm hsubO hX hinv hab hJ
    have := h D I ind hI d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D I ind hI d hA
    obtain ⟨J, hJ, hc⟩ := kmGAC_of_src intro hms hI
    have := h D J ind hJ d (by rw [hc]; exact hA)
    rwa [hc] at this

/-- KM's clauses with complex class assertions and at-least restrictions
meet `NeOnly`. -/
theorem kmSGA_neOnly (hX : AtLeastOnly X) : NeOnly (kmSGA intro O rs X Ab Mk) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, fun q hq => by simp [embE] at hq⟩
  · exact kmSG_neOnly (intro := intro) (O := O) (rs := rs) (Mk := Mk) hX oc
      (List.mem_append_right _ h)

theorem kmSGA_guarded (hmg : ∀ oc ∈ Mk, oc.Guarded) :
    ∀ oc ∈ kmSGA intro O rs X Ab Mk, GuardedE oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    refine embE_guarded ?_
    rcases List.mem_append.1 h0 with h0 | h0
    · obtain ⟨oc1, h1, rfl⟩ := List.mem_map.1 h0
      rcases List.mem_append.1 h1 with h1 | h1
      · exact guarded_map _ _ _ (trG_guarded oc1 h1)
      · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 h1
        exact guarded_map _ _ _ (defs_guarded intro _ oc1 hp)
    · exact hmg oc0 h0
  · exact kmSG_guarded (intro := intro) (O := O) (rs := rs) hmg oc (List.mem_append_right _ h)

end Source

/-! ## The engine's run -/

section Run

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

variable {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

theorem hsub_frBA (hsubT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs) :
    ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trGA intro O rs X Ab) (mkS encs) := by
  intro p hp
  rw [← mapOC_inclC]
  exact mem_frB_T (List.mem_append_left _ (List.mem_append_left _ (hsubT p hp)))

theorem adm_trGA (htr : ∀ oc ∈ trGA intro O rs X Ab, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncAdm Rb e) (hmir : Mirror ivS Rb) :
    ∀ oc ∈ frB (trGA intro O rs X Ab) (mkS encs),
      AdmS ivS Rb (frB (trGA intro O rs X Ab) (mkS encs)) oc :=
  adm_frB htr (fun r hr _ hoc => List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))) henc hmir

/-- A family stays sound for a larger base list (`EncOK` asks only for its
consumer or universal clause to be in the list). -/
theorem encOK_mono {Tc Tc' : List (OClause (FSym CN RN) (CSym CN RN) (RSym RN))}
    (hT : ∀ c ∈ Tc, c ∈ Tc') {e : Enc CN RN} (h : EncOK Tc Rb e) : EncOK Tc' Rb e := by
  cases e with
  | ria Gs Cs Ds R A => exact ⟨hT _ h.1, h.2⟩
  | trans Gs Cs Ds T => exact ⟨hT _ h.1, h.2⟩
  | fall Gs Ds Cs R T Ls => exact ⟨hT _ h.1, h.2⟩

/-- **Complex class assertions with an RBox (and at-least restrictions), end
to end: consistency.**  As `AtLeastSRI.km_atlS_abox_run_consistent`, with
class assertions of complex concepts (`ABoxOK`): KM's clauses `kmSGA` carry
the asserted concepts' definers, and every clause of the base list
(`trGA`, now with those definers) is admitted (`TrAdm`). -/
theorem km_atlSC_abox_run_consistent (hL : L = dropNe (kmSGA intro O rs X Ab (mkS encs)))
    (hAf : Af = trAS Ab) (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trGA intro O rs X Ab, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trGA intro O rs X Ab) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentA O X Rb Ab [] ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  rw [sriqgAC_consistent_iff hcov hneg hcg hng (adm_trGA htr (fun e he => (henc e he).2) hmir)
    (hsub_frBA hsubT) (atLeastOnly_simple hX) hinv (markSound_mkS (fun e he => (henc e he).1)) hab,
    consistentAE_iff (kmSGA_neOnly hX) _, ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind))]
  exact km_ground_consistent_iff
    (finLG_guarded (hL ▸ dropNe_guarded (kmSGA_guarded (mkS_guarded encs)))) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAS_ind)) hirr htrans

/-- **Complex class assertions with an RBox (and at-least restrictions), end
to end: subsumption.** -/
theorem km_atlSC_abox_run_entails (hL : L = dropNe (kmSGA intro O rs X Ab (mkS encs)))
    (hAf : Af = trAS Ab) (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trGA intro O rs X Ab, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trGA intro O rs X Ab) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [sriqgAC_entails_iff hcov hneg hcg hng (adm_trGA htr (fun e he => (henc e he).2) hmir)
    (hsub_frBA hsubT) (atLeastOnly_simple hX) hinv (markSound_mkS (fun e he => (henc e he).1)) hab,
    entailsAE_iff (kmSGA_neOnly hX) _, ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind)) (mem_EX A) (mem_EX B)]
  exact km_ground_entailsA_iff
    (finLG_guarded (hL ▸ dropNe_guarded (kmSGA_guarded (mkS_guarded encs)))) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAS_ind)) hirr htrans _ _ (fun _ h => h)

end Run

end ContextCalculus.CBAlg.AtLeastSRIC
