import ContextCalculus.CBAlg.NomNeg

/-!
# Negative role assertions and negative nominals with an RBox

`NomNeg` treats nominals of negative polarity and negative role assertions
with an ALCHI TBox; `GroundSRI` treats an RBox of chains and transitivity
with an ABox.  This module composes the two: KM's guard for `¬t(a, b)`,

  `__nom__a(x) ∧ t(x, y) ∧ __nom__b(y) → ⊥`,

is a consumer of `t` in the sense of the marker families (`consumer
[nom a] [nom b] [] t`), and preprocess.rs gives it its automaton family
(`chain_consumer_automaton_clauses(&negative_guards, …,
ChainConsumerPass::Abox)`).  So with `t` a chain target or transitive, the
guard together with its family sees every `t`-edge that the RBox entails,
through anonymous elements too (probes `nn19`–`nn24`: loops of depth one to
three below an individual).

* `src_of_kmN`: a model of the clauses (`frB Tc Mk`, `Tc = Front.tr ++`
  guards) and the facts with DL7, closed under the RBox and with every
  nominal name shrunk to its individual, is a model of the source with its
  nominals and negative assertions.
* `kmN_of_src`: a source model with its nominals extends to a model of the
  clauses (the markers are definable for `Tc`, guards included).
* `nsri_consistent_iff`, `nsri_entails_iff`: the clauses have the source's
  answers.
* `km_nsri_run_consistent`, `km_nsri_run_entails`: one run of the engine
  with the ground context reads them off.

The raw chain and transitivity clauses that preprocess.rs keeps in this
mode are not in the Lean clause set (they are not guarded); see
`CB-ALGORITHM-PROOF.md` section 4.24 for why they change no readout.
-/

namespace ContextCalculus.CBAlg.NomSRI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI NomNeg FrontTrans

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

variable (nom : Ind → CN) (S : List Ind)

/-! ## The source -/

/-- A model of the TBox, the RBox, the ABox, the nominals and the negative
role assertions (over named roles, read in the RBox-closed model). -/
def SModelN {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) : Prop :=
  SModelGA I ind O [] Rb Ab [] ∧ NomOK nom S I ind ∧
    ∀ p ∈ negs, ¬ I.role p.1 (ind p.2.1) (ind p.2.2)

def SConsistentN (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O Rb Ab negs

def SEntailsN (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind)
    (negs : List (RN × Ind × Ind)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O Rb Ab negs →
    ∀ d, I.conc A d → I.conc B d

/-- Nominals only negatively in the axioms, asserted classes are not
nominals, the individuals of the negative assertions are nominals. -/
def SrcNegS (O : List (Axiom CN RN)) (Ab : ABox CN RN Ind) (negs : List (RN × Ind × Ind)) :
    Prop :=
  (∀ ax ∈ O, AxNeg (NomName nom S) ax) ∧ (∀ p ∈ Ab.cas, NoPos (NomName nom S) (nnf true p.1)) ∧
    ∀ p ∈ negs, p.2.1 ∈ S ∧ p.2.2 ∈ S

/-! ## KM's clauses -/

variable (intro : Concept CN RN → Bool)

/-- The base clauses: `Front.tr` and the guards. -/
def tcN (O : List (Axiom CN RN)) (rs : List RN) (negs : List (RN × Ind × Ind)) :
    List (OClause (FSym CN RN) (CSym CN RN) (RSym RN)) :=
  Front.tr intro O rs ++ negs.map (NomNeg.guard nom)

/-- DL7 over KM's marker symbols. -/
def dl7S (o : Ind) : GA (FQ CN RN) (CM CN RN MK) (RSym RN) Ind := .c (.inl (.inl (nom o))) (.i o)

/-- The ground facts: the ABox and DL7. -/
def trASN (Ab : ABox CN RN Ind) : List (GA (FQ CN RN) (CM CN RN MK) (RSym RN) Ind) :=
  trAS Ab ++ S.map (dl7S nom)

variable {nom S intro}

/-- The guard is KM's consumer shape: it is the clause the marker family of
a `¬t(a, b)` encodes. -/
theorem guard_consumer (p : RN × Ind × Ind) :
    NomNeg.guard nom p = consumer [(.inl (nom p.2.1) : CSym CN RN)] [.inl (nom p.2.2)] [] (.inl p.1) := by
  simp [NomNeg.guard, consumer, onX, onZ]

theorem guard_guarded (p : RN × Ind × Ind) : (NomNeg.guard nom p).Guarded := by
  refine ⟨by simp [NomNeg.guard, OA.hasF, OA.term?], ?_⟩
  intro a ha j hj
  refine ⟨.out (.inl p.1) (.z 0), by simp [NomNeg.guard], ?_⟩
  simp only [NomNeg.guard, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> simp_all [OA.term?, OA.guards]

theorem trASN_ind (Ab : ABox CN RN Ind) :
    ∀ a ∈ trASN (MK := MK) nom S Ab, IndAtom a := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact trAS_ind a h
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 h; trivial

variable {O : List (Axiom CN RN)} {rs : List RN} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {negs : List (RN × Ind × Ind)}

/-! ## Completeness direction -/

variable (intro) in
/-- **A model of the clauses gives a source model.**  The RBox closure keeps
every concept (so DL7 stays true) and makes every guard read the closed
roles; shrinking the nominal names gives the nominal semantics. -/
theorem src_of_kmN {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frB (tcN nom intro O rs negs) Mk,
      AdmS ivS Rb (frB (tcN nom intro O rs negs) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (tcN nom intro O rs negs) Mk)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs)
    {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} {ind : Ind → D}
    (hJ : ModelA J ind (frB (tcN nom intro O rs negs) Mk) (trASN nom S Ab)) :
    ∃ I : DInterp CN RN D, SModelN nom S I ind O Rb Ab negs ∧
      ∀ A, ¬ NomName nom S A → I.conc A = J.conc (.inl (.inl A)) := by
  classical
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hJ.1
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have hTc : Model (resI K') (tcN nom intro O rs negs) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have htr : Model (resI K') (Front.tr intro O rs) := fun oc h =>
    hTc oc (List.mem_append_left _ h)
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K') oc := fun r hr oc hoc =>
    htr oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  set I0 := red (resI K')
  have hI0 : SModelGA I0 ind O [] Rb Ab [] := by
    refine ⟨⟨⟨red_model intro hcov hneg htr, fun _ h => by cases h⟩,
      rmodel_congr (fun U hU => rI_red htr hinv U hU) hKR⟩, fun p hp => ?_, fun p hp => ?_,
      fun _ h => by cases h⟩
    · obtain ⟨A, hA⟩ := hab.1 p hp
      have := hJ.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
      simp only [hA] at this ⊢
      exact this
    · have := hJ.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
      exact (evalR_red hb (hab.2 p hp) _ _).2 ⟨[rsym p.1], Gen.base _, _, this, rfl⟩
  have h7 : ∀ o ∈ S, I0.conc (nom o) (ind o) := fun o ho =>
    hJ.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨o, ho, rfl⟩))
  have hr : (shrink nom S I0 ind).role = I0.role := rfl
  have hs : ∀ A d, (shrink nom S I0 ind).conc A d → I0.conc A d := by
    intro A d h
    change (if NomName nom S A then _ else _) at h
    split_ifs at h with hA
    · obtain ⟨o, ho, rfl, rfl⟩ := h; exact h7 o ho
    · exact h
  have he : ∀ A, ¬ NomName nom S A → ∀ d, I0.conc A d → (shrink nom S I0 ind).conc A d := by
    intro A hA d h
    change (if NomName nom S A then _ else _)
    rw [if_neg hA]; exact h
  refine ⟨shrink nom S I0 ind, ⟨⟨⟨⟨model_shrink hr hs he hsrc.1 hI0.1.1.1, fun _ h => by cases h⟩,
    hI0.1.2⟩, fun p hp => ?_, fun p hp => ?_, fun _ h => by cases h⟩,
    shrink_nomOK hinj _ _, fun p hp hR => ?_⟩, fun A hA => ?_⟩
  · have h1 := (ext_nnf I0 p.1 true (ind p.2)).2 (by simpa using hI0.2.1 p hp)
    have h2 := ext_shrink hr hs he _ (hsrc.2.1 p hp) _ h1
    simpa using (ext_nnf (shrink nom S I0 ind) p.1 true (ind p.2)).1 h2
  · exact (evalR_congr hr p.1 _ _).2 (hI0.2.2.1 p hp)
  · obtain ⟨a, ha', -⟩ := hTc (NomNeg.guard nom p) (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      (ind p.2.1) (fun _ => ind p.2.2) (by
        intro a ha
        simp only [NomNeg.guard, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact h7 _ (hsrc.2.2 p hp).1
        · exact hR
        · exact h7 _ (hsrc.2.2 p hp).2)
    simp [NomNeg.guard] at ha'
  · funext d
    change (if NomName nom S A then _ else _) = _
    rw [if_neg hA]; rfl

/-! ## Soundness direction -/

variable (intro) in
/-- **A source model gives a model of the clauses**: the Skolem expansion
satisfies `Front.tr` and the guards; the markers are definable. -/
theorem kmN_of_src {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
    (hms : MarkSound (tcN nom intro O rs negs) Rb Mk) (hab : AtomicAB rs Ab)
    (hsrc : SrcNegS nom S O Ab negs)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelN nom S I ind O Rb Ab negs) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D,
      ModelA J ind (frB (tcN nom intro O rs negs) Mk) (trASN nom S Ab) ∧
        ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQ_model intro I (X := ([] : List (CAx CN RN))) ⟨hI.1.1.1.1, fun _ h => by cases h⟩ rs
  have htr : Model (resI (skQ I ([] : List (CAx CN RN)))) (Front.tr intro O rs) :=
    (modelE_embed _ _).1 (modelE_append.1 hQ).1
  have htc : Model (resI (skQ I ([] : List (CAx CN RN)))) (tcN nom intro O rs negs) := by
    intro oc hoc
    rcases List.mem_append.1 hoc with h | h
    · exact htr oc h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      intro d e hb
      have h1 : I.conc (nom p.2.1) d := hb (.cx (.inl (nom p.2.1))) (by simp [NomNeg.guard])
      have h2 : I.role p.1 d (e 0) := hb (.out (.inl p.1) (.z 0)) (by simp [NomNeg.guard])
      have h3 : I.conc (nom p.2.2) (e 0) := hb (.cn (.inl (nom p.2.2)) (.z 0)) (by simp [NomNeg.guard])
      rw [(hI.2.1 _ (hsrc.2.2 p hp).1 d).1 h1, (hI.2.1 _ (hsrc.2.2 p hp).2 _).1 h3] at h2
      exact absurd h2 (hI.2.2 p hp)
  obtain ⟨m, hm⟩ := hms D (skQ I []) htc hI.1.1.2
  refine ⟨extM (skQ I []) m, ⟨fun oc hoc => ?_, fun a ha => ?_⟩, fun A => rfl⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQ I []) m)).1 htc oc h
    · exact hm oc h
  · rcases List.mem_append.1 ha with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        obtain ⟨A, hA⟩ := hab.1 p hp
        have := hI.1.2.1 p hp
        simp only [hA] at this ⊢
        exact this
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact (sk_role I p.1 _ _).2 (hI.1.2.2.1 p hp)
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
      exact (hI.2.1 o ho (ind o)).2 rfl

/-! ## The encoding has the source's answers -/

theorem nsri_consistent_iff {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frB (tcN nom intro O rs negs) Mk,
      AdmS ivS Rb (frB (tcN nom intro O rs negs) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (tcN nom intro O rs negs) Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (tcN nom intro O rs negs) Rb Mk)
    (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs) :
    SConsistentN nom S O Rb Ab negs ↔
      ConsistentA (frB (tcN nom intro O rs negs) Mk) (trASN nom S Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, -⟩ := kmN_of_src intro hms hab hsrc hI
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨I, hI, -⟩ := src_of_kmN intro hinj hcov hneg hadm hsubO hinv hab hsrc hJ
    exact ⟨D, I, ind, hI⟩

theorem nsri_entails_iff {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
    (hinj : Function.Injective nom) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frB (tcN nom intro O rs negs) Mk,
      AdmS ivS Rb (frB (tcN nom intro O rs negs) Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (tcN nom intro O rs negs) Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (tcN nom intro O rs negs) Rb Mk)
    (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    SEntailsN nom S O Rb Ab negs A B ↔
      EntailsA (frB (tcN nom intro O rs negs) Mk) (trASN nom S Ab) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J ind hJ d hAd
    obtain ⟨I, hI, hc⟩ := src_of_kmN intro hinj hcov hneg hadm hsubO hinv hab hsrc hJ
    have := h D I ind hI d (by rw [hc A hA]; exact hAd)
    rwa [hc B hB] at this
  · intro h D I ind hI d hAd
    obtain ⟨J, hJ, hc⟩ := kmN_of_src intro hms hab hsrc hI
    have := h D J ind hJ d (by rw [hc]; exact hAd)
    rwa [hc] at this

/-! ## The engine's run -/

theorem tcN_guarded : ∀ oc ∈ tcN nom intro O rs negs, oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · exact tr_guarded intro O rs oc h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact guard_guarded p

theorem frBN_guarded {encs : List (Enc CN RN)} :
    ∀ oc ∈ frB (tcN nom intro O rs negs) (mkS encs), oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact guarded_map _ _ _ (tcN_guarded oc0 h0)
  · exact mkS_guarded encs oc h

section EndToEnd

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] {encs : List (Enc CN RN)}

variable {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **Negative role assertions with chains and transitivity, end to end:
consistency.**  For ALCHI axioms with nominals only negatively, an RBox of
chains and transitivity (mirrored, inverses bridged), class-name and role
assertions, and negative role assertions over any named role (simple or
not), encoded as KM does (`Front.tr`, the guards, marker families for every
consumer of a non-simple role including the guards, DL7 facts, no DL8), the
ontology is consistent iff the saturated ground context of the engine's run
does not hold the empty clause. -/
theorem km_nsri_run_consistent (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab) (hinj : Function.Injective nom)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ tcN nom intro O rs negs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (tcN nom intro O rs negs) Rb e ∧ EncAdm Rb e)
    (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SConsistentN nom S O Rb Ab negs ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  have hadm := adm_frB htr (fun r hr oc hoc =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))
    (fun e he => (henc e he).2) hmir
  have hsub : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (tcN nom intro O rs negs) (mkS encs) := by
    intro p hp
    rw [← mapOC_inclC]
    exact mem_frB_T (List.mem_append_left _ (hsubT p hp))
  rw [nsri_consistent_iff hinj hcov hneg hadm hsub hinv
    (markSound_mkS (fun e he => (henc e he).1)) hab hsrc, ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trASN_ind Ab))]
  exact km_ground_consistent_iff (finLG_guarded (hL ▸ frBN_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trASN_ind Ab)) hirr htrans

/-- **End to end: subsumption** between class names that are not nominals. -/
theorem km_nsri_run_entails (hL : L = frB (tcN nom intro O rs negs) (mkS encs))
    (hAf : Af = trASN nom S Ab) (hinj : Function.Injective nom)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ tcN nom intro O rs negs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (tcN nom intro O rs negs) Rb e ∧ EncAdm Rb e)
    (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab) (hsrc : SrcNegS nom S O Ab negs)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    SEntailsN nom S O Rb Ab negs A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  have hadm := adm_frB htr (fun r hr oc hoc =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩)))
    (fun e he => (henc e he).2) hmir
  have hsub : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frB (tcN nom intro O rs negs) (mkS encs) := by
    intro p hp
    rw [← mapOC_inclC]
    exact mem_frB_T (List.mem_append_left _ (hsubT p hp))
  rw [nsri_entails_iff hinj hcov hneg hadm hsub hinv
    (markSound_mkS (fun e he => (henc e he).1)) hab hsrc hA hB, ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trASN_ind Ab)) (mem_EX A) (mem_EX B)]
  exact km_ground_entailsA_iff (finLG_guarded (hL ▸ frBN_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trASN_ind Ab)) hirr htrans _ _ (fun _ h => h)

end EndToEnd

end ContextCalculus.CBAlg.NomSRI
