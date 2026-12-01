import ContextCalculus.CBAlg.AboxSep
import ContextCalculus.CBAlg.GroundKM

/-!
# An RBox with chains and transitivity together with an ABox

The ground context of `Ground`/`GroundKM` takes any guarded equality-free
clause set.  KM's clause set for an RBox without number restrictions is
equality-free: `Front.tr`'s clauses and the marker clauses (`__ria__`,
`__trans__`, `∀` families, `FrontSRIQ.frS`), with chains and transitivity
dropped.  This module connects it to the source with an ABox.

* `src_of_kmA`: a model of the clauses and the ABox facts gives, after the
  RBox closure (`closeR`), a model of the source and the ABox: the closure
  keeps every concept and adds role pairs only, so the facts stay true.
* `kmA_of_src`: a model of the source and the ABox extends to a model of the
  clauses (the markers are definable, `MarkSound`) and the facts.
* `sri_abox_consistent_iff`, `sri_abox_entails_iff`: the encoding has the
  source's answers with the ABox.
* `km_sri_abox_run_consistent`, `km_sri_abox_run_entails`: after interning,
  one run of the engine with the ground context gives consistency with the
  ABox and every subsumption with the ABox.

The ABox: class assertions of class names (KM's frontend gives a complex
asserted concept a definer; a fresh name `N ⊑ C` with `N(a)` is the same
thing in the source) and role assertions over named or inverse roles with
bridges.  No identity assertions (they need equality in the ground context).
-/

namespace ContextCalculus.CBAlg.GroundSRI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground

set_option linter.unusedSectionVars false

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  [DecidableEq Ind]

local notation "GAS" => GA (FQ CN RN) (CM CN RN MK) (RSym RN) Ind

/-- The ground facts of the ABox over KM's symbols. -/
def trAS (Ab : ABox CN RN Ind) : List GAS :=
  Ab.cas.map (fun p => .c (.inl (qn (nnf true p.1))) (.i p.2)) ++
    Ab.ras.map (fun p => .r (rsym p.1) (.i p.2.1) (.i p.2.2))

/-- Class assertions of class names, role assertions with bridges. -/
def AtomicAB (rs : List RN) (Ab : ABox CN RN Ind) : Prop :=
  (∀ p ∈ Ab.cas, ∃ A, p.1 = .atom A) ∧ ∀ p ∈ Ab.ras, RoleOK rs p.1

variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
  {Ab : ABox CN RN Ind}

variable (intro) in
/-- **Completeness direction with an ABox.** -/
theorem src_of_kmA (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hab : AtomicAB rs Ab) {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D}
    {ind : Ind → D} (hJ : ModelA J ind (frS intro O rs Mk) (trAS Ab)) :
    ∃ I : DInterp CN RN D, SModelGA I ind O [] Rb Ab [] ∧ ∀ A, I.conc A = J.conc (.inl (.inl A)) := by
  obtain ⟨hK, hKR, -⟩ := closeS_model hadm hsubO hJ.1
  set K' := pushI id (Sum.inl : CSym CN RN → CM CN RN MK) id (closeR Rb J)
  have htr : Model (resI K') (Front.tr intro O rs) :=
    (model_push_iff Sum.inl Sum.inl id).2 (fun oc hoc => hK oc (List.mem_append_left _ hoc))
  have hb : ∀ r ∈ rs, ∀ oc ∈ bridges r, HoldsC (resI K') oc := fun r hr oc hoc =>
    htr oc (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hoc⟩))
  refine ⟨red (resI K'), ⟨⟨⟨red_model intro hcov hneg htr, fun _ h => by cases h⟩,
    rmodel_congr (fun U hU => rI_red htr hinv U hU) hKR⟩, fun p hp => ?_, fun p hp => ?_,
    fun _ h => by cases h⟩, fun A => rfl⟩
  · obtain ⟨A, hA⟩ := hab.1 p hp
    have := hJ.2 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
    simp only [hA] at this ⊢
    exact this
  · have := hJ.2 _ (List.mem_append_right _ (List.mem_map_of_mem hp))
    exact (evalR_red hb (hab.2 p hp) _ _).2 ⟨[rsym p.1], Gen.base _, _, this, rfl⟩

variable (intro) in
/-- **Soundness direction with an ABox.** -/
theorem kmA_of_src (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab)
    {D : Type} {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelGA I ind O [] Rb Ab []) :
    ∃ J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D,
      ModelA J ind (frS intro O rs Mk) (trAS Ab) ∧ ∀ A, J.conc (.inl (.inl A)) = I.conc A := by
  have hQ := skQ_model intro I (X := ([] : List (CAx CN RN))) ⟨hI.1.1.1, fun _ h => by cases h⟩ rs
  have htr : Model (resI (skQ I ([] : List (CAx CN RN)))) (Front.tr intro O rs) :=
    (modelE_embed _ _).1 (modelE_append.1 hQ).1
  obtain ⟨m, hm⟩ := hMs_apply hms htr hI.1.2
  refine ⟨extM (skQ I []) m, ⟨fun oc hoc => ?_, fun a ha => ?_⟩, fun A => rfl⟩
  · rcases List.mem_append.1 hoc with h | h
    · exact (model_push_iff Sum.inl Sum.inl id (J := extM (skQ I []) m)).1 htr oc h
    · exact hm oc h
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨A, hA⟩ := hab.1 p hp
      have := hI.2.1 p hp
      simp only [hA] at this ⊢
      exact this
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (sk_role I p.1 _ _).2 (hI.2.2.1 p hp)
where
  hMs_apply {D : Type} {K : Interp (FQ CN RN) (CSym CN RN) (RSym RN) D}
      (hms : MarkSound (Front.tr intro O rs) Rb Mk) (htr : Model (resI K) (Front.tr intro O rs))
      (hR : RModel K Rb) : ∃ m : MK → D → Prop, Model (extM K m) Mk := hms D K htr hR

/-- **The encoding with an ABox: consistency.** -/
theorem sri_abox_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab) :
    SGConsistentA O [] Rb Ab [] ↔ ConsistentA (frS intro O rs Mk) (trAS Ab) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, -⟩ := kmA_of_src intro hms hab hI
    exact ⟨D, J, ind, hJ⟩
  · rintro ⟨D, J, ind, hJ⟩
    obtain ⟨I, hI, -⟩ := src_of_kmA intro hcov hneg hadm hsubO hinv hab hJ
    exact ⟨D, I, ind, hI⟩

/-- **The encoding with an ABox: subsumption between class names.** -/
theorem sri_abox_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk) (hinv : InvBridged Rb rs)
    (hms : MarkSound (Front.tr intro O rs) Rb Mk) (hab : AtomicAB rs Ab) (A B : CN) :
    SGEntailsA O [] Rb Ab [] A B ↔
      EntailsA (frS intro O rs Mk) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J ind hJ d hA
    obtain ⟨I, hI, hc⟩ := src_of_kmA intro hcov hneg hadm hsubO hinv hab hJ
    have := h D I ind hI d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D I ind hI d hA
    obtain ⟨J, hJ, hc⟩ := kmA_of_src intro hms hab hI
    have := h D J ind hJ d (by rw [hc]; exact hA)
    rwa [hc] at this

/-! ## Interning and the engine's run -/

section Run

variable {F Con Rol : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]

def conSymG : GA F Con Rol Ind → Option Con
  | .c B _ => some B
  | _ => none

def rolSymG : GA F Con Rol Ind → Option Rol
  | .r R _ _ => some R
  | _ => none

variable (L : List (OClause F Con Rol)) (Af : List (GA F Con Rol Ind)) (extra : Finset Con)

/-- Interned concept symbols: those of the clauses, of the facts, and `extra`. -/
def symsCG : Finset Con := symsC L ∪ (Af.filterMap conSymG).toFinset ∪ extra

def symsRG : Finset Rol := symsR L ∪ (Af.filterMap rolSymG).toFinset

def finLG : List (OClause (FinOf (symsF L)) (FinOf (symsCG L Af extra)) (FinOf (symsRG L Af))) :=
  L.map (mapOC (pull _) (pull _) (pull _))

def finAG : List (GA (FinOf (symsF L)) (FinOf (symsCG L Af extra)) (FinOf (symsRG L Af)) Ind) :=
  Af.map (mapGA (pull _) (pull _) (pull _))

variable {L Af extra}

theorem symOK_finLG : ∀ oc ∈ L, ∀ a ∈ oc.body ++ oc.head,
    SymOK (fun f => f ∈ symsF L) (fun c => c ∈ symsCG L Af extra) (fun r => r ∈ symsRG L Af) a := by
  intro oc hoc a ha
  have h := symOK_of_mem (symsCG L Af extra)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)) oc hoc a ha
  have hR : ∀ r, r ∈ symsR L → r ∈ symsRG L Af := fun r hr => Finset.mem_union_left _ hr
  cases a with
  | cx B => exact h
  | cn B t => exact h
  | out R t => exact ⟨hR R h.1, h.2⟩
  | inn R t => exact ⟨hR R h.1, h.2⟩

theorem symOK_finAG (hi : ∀ a ∈ Af, IndAtom a) : ∀ a ∈ Af, IndAtom a ∧
    GSymOK (fun c => c ∈ symsCG L Af extra) (fun r => r ∈ symsRG L Af) a := by
  intro a ha
  refine ⟨hi a ha, ?_⟩
  rcases a with ⟨B, t⟩ | ⟨R, s, t⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩)))
  · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, ha, rfl⟩))

theorem finLG_guarded (hg : ∀ oc ∈ L, oc.Guarded) : ∀ oc ∈ finLG L Af extra, oc.Guarded := by
  intro oc hoc
  obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 hoc
  exact guarded_map _ _ _ (hg oc0 h0)

theorem finAG_ind (hi : ∀ a ∈ Af, IndAtom a) : ∀ a ∈ finAG L Af extra, IndAtom a := by
  intro a ha
  obtain ⟨a0, h0, rfl⟩ := List.mem_map.1 ha
  have := hi a0 h0
  rcases a0 with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with o | ⟨k, o⟩
    · trivial
    · exact this.elim
  · rcases s with o | ⟨k, o⟩ <;> rcases t with o' | ⟨k', o'⟩
    · trivial
    all_goals exact this.elim

variable [Fintype Ind] in
/-- The engine's run with the ground context on interned clauses and facts. -/
noncomputable abbrev kmGRun (L : List (OClause F Con Rol)) (Af : List (GA F Con Rol Ind))
    (E : Finset Con) (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ)
    (bwd fwd : FinOf (symsRG L Af) → Bool)
    (ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af E)) (FinOf (symsRG L Af)) Ind →
      GA (FinOf (symsF L)) (FinOf (symsCG L Af E)) (FinOf (symsRG L Af)) Ind → Prop) :=
  gsaturate (kmG fr rr bwd fwd incomparable (finLG L Af E) (finAG L Af E) ordG)

end Run

theorem trAS_ind : ∀ a ∈ trAS (CN := CN) (RN := RN) (MK := MK) Ab, IndAtom a := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; trivial
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; trivial

theorem frS_guarded {encs : List (Enc CN RN)} :
    ∀ oc ∈ frS intro O rs (mkS encs), oc.Guarded := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact guarded_map _ _ _ (tr_guarded intro O rs oc0 h0)
  · exact mkS_guarded encs oc h

section EndToEnd

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] {encs : List (Enc CN RN)}

variable (CN RN) in
/-- Every class name is interned. -/
def namesEX : Finset (MCon CN RN) :=
  Finset.univ.image (fun A : CN => (Sum.inl (Sum.inl A) : MCon CN RN))

theorem mem_EX {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
    {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)} (A : CN) :
    (.inl (.inl A) : MCon CN RN) ∈ symsCG L Af (namesEX CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

variable {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **An RBox with an ABox, end to end: consistency.**  For ALCHI axioms with
an RBox of chains and transitivity (mirrored, inverse roles bridged), encoded
by KM's marker families meeting `EncOK`/`EncAdm` with every clause of `tr`
admitted, and an ABox of class-name and role assertions, the ontology is
consistent iff the saturated ground context of the engine's run on the
interned clauses `L = frS …` and facts `Af = trAS Ab` does not hold the
empty clause. -/
theorem km_sri_abox_run_consistent (hL : L = frS intro O rs (mkS encs)) (hAf : Af = trAS Ab)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentA O [] Rb Ab [] ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  rw [sri_abox_consistent_iff hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) hab, ← hL, ← hAf,
    ← consistentA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind))]
  exact km_ground_consistent_iff (finLG_guarded (hL ▸ frS_guarded)) (fun _ h => h)
    (fun _ _ _ h _ => h) (finAG_ind (hAf ▸ trAS_ind)) hirr htrans

/-- **An RBox with an ABox, end to end: subsumption.**  `A ⊑ B` holds with
the RBox and the ABox iff the saturated ground context holds the empty
clause, or the query context of `A` holds the empty clause or `→ B(x)`. -/
theorem km_sri_abox_run_entails (hL : L = frS intro O rs (mkS encs)) (hAf : Af = trAS Ab)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsA O [] Rb Ab [] A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [sri_abox_entails_iff hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) hab, ← hL, ← hAf,
    ← entailsA_map (pull_injOn _) (pull_injOn _) (pull_injOn _) symOK_finLG
      (symOK_finAG (hAf ▸ trAS_ind)) (mem_EX A) (mem_EX B)]
  exact km_ground_entailsA_iff (finLG_guarded (hL ▸ frS_guarded)) (fun _ h => h) (fun _ _ _ h _ => h)
    (finAG_ind (hAf ▸ trAS_ind)) hirr htrans _ _ (fun _ h => h)

end EndToEnd

end ContextCalculus.CBAlg.GroundSRI
