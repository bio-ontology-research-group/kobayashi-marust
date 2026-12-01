import ContextCalculus.CBAlg.AtLeastGround

/-!
# At-least restrictions with an RBox of chains and transitivity and an ABox

`AtLeastGround` drops KM's Skolem inequation clauses for at-least
restrictions on the ground route, but only for `trQA` (no RBox entries).
`GroundSRI` covers an RBox of chains and transitivity (KM's marker encoding)
with an ABox, but without number restrictions.  This file composes the two:
KM's clause set `FrontSRIQG.kmSG` (the clauses of `trG`, the marker clauses
and the cardinality clauses) with the ABox facts `GroundSRI.trAS`.

* `src_of_kmGA`, `kmGA_of_src`: the two model directions with an ABox (the
  RBox closure of `FrontSRIQ.closeS_model` keeps every concept and only adds
  role pairs, so the facts stay true; the Skolem expansion `skQG` with the
  markers read by `MarkSound` keeps the facts).
* **`sriqgA_consistent_iff`**, **`sriqgA_entails_iff`**: the source with its
  RBox and ABox has the consistency and the subsumptions of `kmSG` with the
  facts.
* **`kmSG_neOnly`**: with at-least restrictions only, `kmSG` meets `NeOnly`.
* **`km_atlS_abox_run_consistent`**, **`km_atlS_abox_run_entails`**: both are
  read off one run of the engine's ground context on `dropNe (kmSG …)`
  (what `engine/src/ineqdrop.rs` hands the engine) and the facts.
-/

namespace ContextCalculus.CBAlg.AtLeastSRI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
  {Ab : ABox CN RN Ind}

variable (intro) in
/-- **Completeness direction**: a model of KM's clauses and the facts gives a
model of the source, its RBox and its ABox with the same class names. -/
theorem src_of_kmGA (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) {D : Type}
    {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelAE J ind (kmSG intro O rs X Mk) (trAS Ab)) :
    ∃ I : DInterp CN RN D, SModelGA I ind O X Rb Ab [] ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨h1, h2⟩ := modelE_app.1 hJ.1
  have hfr : Model J (frB (trG intro O rs X) Mk) := model_embE.1 h1
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hfr
  have hK2 := closeR_modelE (subModel_of hsubO hfr) (cardG_simple hX) h2
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (trG intro O rs X) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hQ : ModelE K' (trQG intro O rs X) :=
    modelE_app.2 ⟨(modelE_embed K' _).2 htr, (modelE_push_iff id Sum.inl id).2 hK2⟩
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K') oc := fun r hr oc hoc =>
    htr oc (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))
  refine ⟨red (resI K'), ⟨⟨red_gmodel hcov hneg hcg hng hQ, ?_⟩, fun p hp => ?_, fun p hp => ?_,
    fun _ h => by cases h⟩, fun A => rfl⟩
  · exact rmodel_congr (fun U hU => rI_red (fun oc h => htr oc (List.mem_append_left _ h)) hinv U hU) hKR
  · obtain ⟨A, hA⟩ := hab.1 p hp
    have := hJ.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    simp only [hA] at this ⊢
    exact this
  · have := hJ.2 _ (List.mem_append_right _ (List.mem_map_of_mem hp))
    exact (evalR_red hb (hab.2 p hp) _ _).2 ⟨[rsym p.1], Gen.base _, _, this, rfl⟩

variable (intro) in
/-- **Soundness direction**: a model of the source, its RBox and its ABox
extends to a model of KM's clauses and the facts. -/
theorem kmGA_of_src (hms : MarkSound (trG intro O rs X) Rb Mk) (hab : AtomicAB rs Ab) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelGA I ind O X Rb Ab []) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D,
      ModelAE J ind (kmSG intro O rs X Mk) (trAS Ab) ∧ ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQG_model intro I X hI.1.1 rs
  obtain ⟨hq1, hq2⟩ := modelE_app.1 hQ
  have htr : Model (resI (skQG I X)) (trG intro O rs X) := (modelE_embed _ _).1 hq1
  obtain ⟨m, hm⟩ := hms D (skQG I X) htr hI.1.2
  refine ⟨extM (skQG I X) m, ⟨modelE_app.2 ⟨model_embE.2 ?_, ?_⟩, fun a ha => ?_⟩, fun A => rfl⟩
  · intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQG I X) m)).1 htr oc h
    · exact hm oc h
  · exact (modelE_push_iff id Sum.inl id (J := extM (skQG I X) m)).1 hq2
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨A, hA⟩ := hab.1 p hp
      have := hI.2.1 p hp
      simp only [hA] at this ⊢
      exact this
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (sk_role I p.1 _ _).2 (hI.2.2.1 p hp)

/-- **Consistency**: the source with its RBox and ABox is consistent iff
KM's clauses with the facts are. -/
theorem sriqgA_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trG intro O rs X) Rb Mk) (hab : AtomicAB rs Ab) :
    SGConsistentA O X Rb Ab [] ↔ ConsistentAE (kmSG intro O rs X Mk) (trAS Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, -⟩ := kmGA_of_src intro hms hab hI
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨I, hI, -⟩ := src_of_kmGA intro hcov hneg hcg hng hadm hsubO hX hinv hab hJ
    exact ⟨D, I, ind, hI⟩

/-- **Subsumption between class names** with the RBox and the ABox. -/
theorem sriqgA_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (hadm : ∀ oc ∈ frB (trG intro O rs X) Mk, AdmS ivS Rb (frB (trG intro O rs X) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (trG intro O rs X) Mk) (hX : CardSimpleG Rb X)
    (hinv : InvBridged Rb rs) (hms : MarkSound (trG intro O rs X) Rb Mk) (hab : AtomicAB rs Ab)
    (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      EntailsAE (kmSG intro O rs X Mk) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J ind hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmGA intro hcov hneg hcg hng hadm hsubO hX hinv hab hJ
    have := h D I ind hI d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D I ind hI d hA
    obtain ⟨J, hJ, hc⟩ := kmGA_of_src intro hms hab hI
    have := h D J ind hJ d (by rw [hc]; exact hA)
    rwa [hc] at this

/-- **KM's clauses for at-least restrictions with markers meet `NeOnly`.** -/
theorem kmSG_neOnly (hX : AtLeastOnly X) : NeOnly (kmSG intro O rs X Mk) := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, fun q hq => by simp [embE] at hq⟩
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h0
    obtain ⟨n, A, r, C, hax⟩ := hX _ (List.get_mem X k)
    rw [hax] at hk
    simp only [cardClG, atLeastCl, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hk
    rcases hk with ⟨i, rfl | rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨rfl, fun q hq => by simp [mapOCE] at hq⟩
    · exact ⟨rfl, fun q hq => by simp [mapOCE] at hq⟩
    · refine ⟨rfl, fun q hq => ?_⟩
      simp only [mapOCE, List.mem_map, List.mem_singleton] at hq
      obtain ⟨q0, rfl, rfl⟩ := hq
      refine ⟨_, _, rfl, fun h => ?_⟩
      have h1 : p.1.val = p.2.val := by simpa using h
      exact absurd (mem_pairs.1 hp) (by rw [Fin.lt_def, h1]; exact lt_irrefl _)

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

theorem atLeastOnly_simple (hX : AtLeastOnly X) : CardSimpleG Rb X := by
  intro ax hax
  obtain ⟨n, A, r, C, rfl⟩ := hX ax hax
  trivial

/-- **At-least restrictions with an RBox and an ABox, end to end:
consistency.**  For ALCHI axioms with at-least restrictions `A ⊑ ≥ n r.C`
(complex `A`, `C`, inverse `r`), an RBox of role inclusions, chains and
transitivity (mirrored, inverse roles bridged) encoded by KM's marker
families, and an ABox of class-name and role assertions, the ontology is
consistent iff the saturated ground context of the engine's run on
`L = dropNe (kmSG …)` (KM's clauses without the inequation clauses) and the
facts `Af = trAS Ab` does not hold the empty clause. -/
theorem km_atlS_abox_run_consistent (hL : L = dropNe (kmSG intro O rs X (mkS encs)))
    (hAf : Af = trAS Ab) (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentA O X Rb Ab [] ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  rw [sriqgA_consistent_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
    (hsub_frB hsubT) (atLeastOnly_simple hX) hinv (markSound_mkS (fun e he => (henc e he).1)) hab,
    consistentAE_iff (kmSG_neOnly hX) _, ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind))]
  exact km_ground_consistent_iff
    (finLG_guarded (hL ▸ dropNe_guarded (kmSG_guarded (mkS_guarded encs)))) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAS_ind)) hirr htrans

/-- **At-least restrictions with an RBox and an ABox, end to end:
subsumption.**  `A ⊑ B` holds iff the saturated ground context holds the
empty clause, or the query context of `A` holds the empty clause or
`→ B(x)`. -/
theorem km_atlS_abox_run_entails (hL : L = dropNe (kmSG intro O rs X (mkS encs)))
    (hAf : Af = trAS Ab) (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [sriqgA_entails_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
    (hsub_frB hsubT) (atLeastOnly_simple hX) hinv (markSound_mkS (fun e he => (henc e he).1)) hab,
    entailsAE_iff (kmSG_neOnly hX) _, ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind)) (mem_EX A) (mem_EX B)]
  exact km_ground_entailsA_iff
    (finLG_guarded (hL ▸ dropNe_guarded (kmSG_guarded (mkS_guarded encs)))) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAS_ind)) hirr htrans _ _ (fun _ h => h)

end Run

end ContextCalculus.CBAlg.AtLeastSRI
