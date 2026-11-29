import ContextCalculus.CBAlg.GroundSelf
import ContextCalculus.CBAlg.FrontSRIQX

/-!
# Self with an ABox and an RBox on the ground route

`GroundSelf` covers ALCHI with Self axioms and an ABox; `GroundSRI` covers
an RBox (role inclusions, inverse roles, chains, transitivity, KM's marker
encoding) with an ABox, without Self.  This file puts them together: KM's
clause set with loop atoms for an RBox and an ABox is `frS`'s clauses
(`GroundSRI`) and the loop clauses of the Self axioms on simple roles
(`selfClM`, the clauses of `FrontSRIQX.selfClG` without equations); the
loops are eliminated by `GroundSelf.elimA`.

* `src_of_kmAX`, `kmAX_of_src`: the clause set with loop atoms and the ABox
  facts have the models of the source (the RBox closure `closeR` keeps the
  loops of simple roles, `role_closeR_simple`).
* **`sriX_abox_consistent_iff`**, **`sriX_abox_entails_iff`**: the answers
  coincide.
* **`km_sriX_abox_run_consistent`**, **`km_sriX_abox_run_entails`**: one
  run of the engine with the ground context on the interned loop-free
  instances and the renamed facts gives consistency with the ABox and every
  subsumption with the ABox.

No number restrictions, nominals, negative role assertions or identity
assertions (`SModelGA … [] … []`).
-/

namespace ContextCalculus.CBAlg.GroundSelfSRI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI FrontSelf FrontSelfE FrontSRIQX GroundSelf

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

local notation "SCM" => SClause (FQ CN RN) (CM CN RN MK) (RSym RN)

/-- The loop clause of a Self axiom over the marker signature. -/
def selfClM (x : SelfAx CN RN) : SCM := ⟨(selfClG (MK := MK) x).body, (selfClG (MK := MK) x).head⟩

theorem sModel_one {F Con Rol D : Type} {J : Interp F Con Rol D} (c : SClauseE F Con Rol)
    (h1 : c.heq = []) (h2 : c.hne = []) : SModelE J [c] ↔ SModel J [⟨c.body, c.head⟩] := by
  constructor
  · intro h oc hoc d e hb
    rw [List.mem_singleton] at hoc; subst hoc
    rcases h c (List.mem_singleton_self _) d e hb with h | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
    · exact h
    · rw [h1] at hq; cases hq
    · rw [h2] at hq; cases hq
  · intro h oc hoc d e hb
    rw [List.mem_singleton] at hoc; subst hoc
    exact Or.inl (h _ (List.mem_singleton_self _) d e hb)

theorem selfClM_iff {D : Type} (I : DInterp CN RN D) (J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D)
    (x : SelfAx CN RN) (hc : ∀ A d, I.conc A d ↔ J.conc (.inl (.inl A)) d)
    (hr : ∀ d, evalR I x.role d d ↔ J.role (rsym x.role) d d) :
    SelfHolds I x ↔ SModel J [selfClM x] :=
  (selfClG_iff I J x hc hr).trans (sModel_one _ (by cases x <;> rfl) (by cases x <;> rfl))

theorem selfClM_guarded (x : SelfAx CN RN) : (selfClM (MK := MK) x).Guarded :=
  ⟨(selfClG_guarded x).1, (selfClG_guarded x).2.1⟩

variable (intro : Concept CN RN → Bool)

/-- **KM's clause set for an RBox, Self and an ABox**, with loop atoms. -/
def trSX (O : List (Axiom CN RN)) (rs : List RN) (Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN)))
    (Xs : List (SelfAx CN RN)) : List SCM :=
  (frS intro O rs Mk).map liftS ++ Xs.map selfClM

variable {intro}

section Source

variable {D : Type} in
/-- The source semantics: ALCHI axioms, the RBox, Self axioms, an ABox. -/
def SModelGAX (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN)) (Rb : RBox (RSym RN))
    (Ab : ABox CN RN Ind) (Xs : List (SelfAx CN RN)) : Prop :=
  SModelGA I ind O [] Rb Ab [] ∧ ∀ x ∈ Xs, SelfHolds I x

def SGConsistentAX (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (Xs : List (SelfAx CN RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGAX I ind O Rb Ab Xs

def SGEntailsAX (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (Xs : List (SelfAx CN RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelGAX I ind O Rb Ab Xs →
    ∀ d, I.conc A d → I.conc B d

variable {O : List (Axiom CN RN)} {rs : List RN} {Rb : RBox (RSym RN)}
  {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))} {Ab : ABox CN RN Ind}
  {Xs : List (SelfAx CN RN)}

theorem sModelA_trSX {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} {ind : Ind → D} :
    SModelA J ind (trSX intro O rs Mk Xs) (trAS Ab) ↔
      ModelA J ind (frS intro O rs Mk) (trAS Ab) ∧ ∀ x ∈ Xs, SModel J [selfClM x] := by
  constructor
  · rintro ⟨h, hA⟩
    refine ⟨⟨sModel_liftS.1 (fun oc hoc => h oc (List.mem_append_left _ hoc)), hA⟩,
      fun x hx oc hoc => ?_⟩
    rw [List.mem_singleton] at hoc; subst hoc
    exact h _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  · rintro ⟨⟨h1, hA⟩, h2⟩
    refine ⟨fun oc hoc => ?_, hA⟩
    rcases List.mem_append.1 hoc with h | h
    · exact sModel_liftS.2 h1 oc h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact h2 x hx _ (List.mem_singleton_self _)

variable (intro) in
/-- **Completeness direction.** -/
theorem src_of_kmAX (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hab : AtomicAB rs Ab) (hXs : SelfOK Rb rs Xs) {D : Type}
    {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} {ind : Ind → D}
    (hJ' : SModelA J ind (trSX intro O rs Mk Xs) (trAS Ab)) :
    ∃ I : DInterp CN RN D, SModelGAX I ind O Rb Ab Xs ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨hJ, hJs⟩ := sModelA_trSX.1 hJ'
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hJ.1
  have hsubJ : SubModel J Rb := subModel_of hsubO hJ.1
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (Front.tr intro O rs) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K') oc := fun r hr oc hoc =>
    htr oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  refine ⟨red (resI K'), ⟨⟨⟨⟨red_model intro hcov hneg htr, fun _ h => by cases h⟩,
    rmodel_congr (fun U hU => rI_red htr hinv U hU) hKR⟩, fun p hp => ?_, fun p hp => ?_,
    fun _ h => by cases h⟩, fun x hx => ?_⟩, fun A => rfl⟩
  · obtain ⟨A, hA⟩ := hab.1 p hp
    have := hJ.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    simp only [hA] at this ⊢
    exact this
  · have := hJ.2 _ (List.mem_append_right _ (List.mem_map_of_mem hp))
    exact (evalR_red hb (hab.2 p hp) _ _).2 ⟨[rsym p.1], Gen.base _, _, this, rfl⟩
  · refine (selfClM_iff _ J x (fun A d => Iff.rfl) (fun d => ?_)).2 (hJs x hx)
    exact (evalR_red hb (hXs x hx).1 d d).trans (role_closeR_simple hsubJ (hXs x hx).2)

variable (intro) in
/-- **Soundness direction.** -/
theorem kmAX_of_src (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelGAX I ind O Rb Ab Xs) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D,
      SModelA J ind (trSX intro O rs Mk Xs) (trAS Ab) ∧ ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQ_model intro I (X := ([] : List (CAx CN RN))) ⟨hI.1.1.1.1, fun _ h => by cases h⟩ rs
  have htr : Model (resI (skQ I ([] : List (CAx CN RN)))) (Front.tr intro O rs) :=
    (modelE_embed _ _).1 (modelE_append.1 hQ).1
  obtain ⟨m, hm⟩ := hms D (skQ I []) htr hI.1.1.2
  refine ⟨extM (skQ I []) m, sModelA_trSX.2 ⟨⟨fun oc hoc => ?_, fun a ha => ?_⟩, fun x hx => ?_⟩,
    fun A => rfl⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQ I []) m)).1 htr oc h
    · exact hm oc h
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨A, hA⟩ := hab.1 p hp
      have := hI.1.2.1 p hp
      simp only [hA] at this ⊢
      exact this
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (sk_role I p.1 _ _).2 (hI.1.2.2.1 p hp)
  · exact (selfClM_iff I _ x (fun A d => Iff.rfl) (fun d => (sk_role I x.role d d).symm)).1 (hI.2 x hx)

/-- **RBox, Self and an ABox: the clause set with loop atoms has the source
answers (consistency).** -/
theorem sriX_abox_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab) (hXs : SelfOK Rb rs Xs) :
    SGConsistentAX O Rb Ab Xs ↔ SConsistentA (trSX intro O rs Mk Xs) (trAS Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, -⟩ := kmAX_of_src intro hms hab hI
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨I, hI, -⟩ := src_of_kmAX intro hcov hneg hadm hsubO hinv hab hXs hJ
    exact ⟨D, I, ind, hI⟩

/-- **Subsumption.** -/
theorem sriX_abox_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab) (hXs : SelfOK Rb rs Xs)
    (A B : CN) :
    SGEntailsAX O Rb Ab Xs A B ↔
      SEntailsA (trSX intro O rs Mk Xs) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J ind hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmAX intro hcov hneg hadm hsubO hinv hab hXs hJ
    have := h D I ind hI d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D I ind hI d hA
    obtain ⟨J, hJ, hc⟩ := kmAX_of_src intro hms hab hI
    have := h D J ind hJ d (by rw [hc]; exact hA)
    rwa [hc] at this

theorem trSX_guarded {encs : List (Enc CN RN)} :
    ∀ oc ∈ trSX intro O rs (mkS encs) Xs, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact liftS_guarded (frS_guarded oc0 h0)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact selfClM_guarded x

end Source

/-! ## The engine's run on the interned eliminated clauses -/

section EndToEnd

variable [Fintype CN] [Fintype Ind] {encs : List (Enc CN RN)}

variable (CN RN) in
/-- Every class name is interned. -/
def namesSX : Finset (MCon CN RN ⊕ RSym RN) :=
  Finset.univ.image (fun A : CN => (Sum.inl (Sum.inl (Sum.inl A)) : MCon CN RN ⊕ RSym RN))

theorem mem_namesSX {L : List (OClause (FQ CN RN) (MCon CN RN ⊕ RSym RN) (RSym RN))}
    {Af : List (GA (FQ CN RN) (MCon CN RN ⊕ RSym RN) (RSym RN) Ind)} (A : CN) :
    (.inl (.inl (.inl A)) : MCon CN RN ⊕ RSym RN) ∈ symsCG L Af (namesSX CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

theorem renA_trAS_ind {Ab : ABox CN RN Ind} :
    ∀ a ∈ (trAS (MK := ℕ × ℕ) Ab).map renA, IndAtom a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact renA_ind (trAS_ind b hb)

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {Rb : RBox (RSym RN)} {Ab : ABox CN RN Ind} {Xs : List (SelfAx CN RN)}
variable {L : List (OClause (FQ CN RN) (MCon CN RN ⊕ RSym RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN ⊕ RSym RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesSX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesSX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **An RBox, Self and an ABox, end to end: consistency.**  The ontology
with its RBox (inclusions, inverse roles, chains, transitivity, KM's marker
encoding), its Self axioms on simple roles and its ABox of class-name and
role assertions (`r(a, a)` among them) is consistent iff the saturated ground
context of the engine's run on the interned loop-free instances
`L = elimS (trSX …)` and the renamed facts does not hold the empty clause. -/
theorem km_sriX_abox_run_consistent (hL : L = elimS (trSX intro O rs (mkS encs) Xs))
    (hAf : Af = (trAS Ab).map renA) (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hXs : SelfOK Rb rs Xs)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentAX O Rb Ab Xs ↔ PClause.bot ∉ (kmGRun L Af (namesSX CN RN) fr rr bwd fwd ordG).1 := by
  rw [sriX_abox_consistent_iff hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) hab hXs,
    elimA_consistent_iff trAS_ind, ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ renA_trAS_ind))]
  exact km_ground_consistent_iff (finLG_guarded (hL ▸ elimS_guarded trSX_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ renA_trAS_ind)) hirr htrans

/-- **An RBox, Self and an ABox, end to end: subsumption** between class
names. -/
theorem km_sriX_abox_run_entails (hL : L = elimS (trSX intro O rs (mkS encs) Xs))
    (hAf : Af = (trAS Ab).map renA) (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hXs : SelfOK Rb rs Xs)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsAX O Rb Ab Xs A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesSX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesSX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl (.inl A)))))) ∨
        unitC (.cx (pull _ (.inl (.inl (.inl B))))) ∈
          (kmGRun L Af (namesSX CN RN) fr rr bwd fwd ordG).2
            (.inl (some (pull _ (.inl (.inl (.inl A))))))) := by
  rw [sriX_abox_entails_iff hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) hab hXs,
    elimA_entails_iff trAS_ind, ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ renA_trAS_ind)) (mem_namesSX A) (mem_namesSX B)]
  exact km_ground_entailsA_iff (finLG_guarded (hL ▸ elimS_guarded trSX_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ renA_trAS_ind)) hirr htrans _ _ (fun _ h => h)

end EndToEnd

end ContextCalculus.CBAlg.GroundSelfSRI
