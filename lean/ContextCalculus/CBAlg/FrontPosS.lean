import ContextCalculus.CBAlg.FrontPos
import ContextCalculus.CBAlg.FrontSRIQ

/-!
# Positive nominals with KM's SRIQ encodings (role inclusions, chains,
transitivity, inverses)

`FrontSRIQ` encodes an SRIQ RBox by `frS intro O rs Mk` (`Front.tr`'s clauses
renamed into the marker language, plus marker clauses `Mk`, e.g. `mkS encs`)
and proves that its models and the source's models correspond with the class
names fixed (`km_of_src`, `src_of_km`).  Because the names are fixed, the
nominal semantics transfers.

* **`posS_entails_iff`**, **`posS_consistent_iff`**: an SRIQ source without
  number restrictions (`X = []`) and with nominals of any polarity has exactly
  the answers of `frS` under the nominal semantics (`EntailsNom`,
  `ConsistentNom`), under the hypotheses of `sriq_entails_iff`.
* **`rshape_map`**: renaming symbols keeps `RShape`; **`frS_rshape`**: every
  clause of `frS` has the shape, given that the marker clauses have it.
* **`km_posnomS_entails`**, **`km_posnomS_consistent`**: the positive route
  for SRIQ-with-nominals without number restrictions and without Self, as
  one statement over a bundled run state.

The marker clauses' shape is a hypothesis (`hMk`); `mkS_rshape` proves it for
KM's encodings `mkS encs`.
-/

namespace ContextCalculus.CBAlg.FrontPosS

open ContextCalculus.CBAlg ContextCalculus.PropRes Front FrontQ FrontSRIQ FrontRIA FrontTrans
  EqGlobal Redirect EngineLoop SoundB GroundSk PredK FrontPos

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Renaming keeps the shape -/

section Map

variable {F Con Rol F' Con' Rol' : Type} (φF : F → F') (φC : Con → Con') (φR : Rol → Rol')

theorem term_map (a : OA F Con Rol) : (mapOA φF φC φR a).term? = (a.term?).map (mapOT φF) := by
  cases a <;> rfl

theorem guards_map (a : OA F Con Rol) (j : ℕ) : (mapOA φF φC φR a).guards j ↔ a.guards j := by
  cases a with
  | cx _ => exact Iff.rfl
  | cn _ _ => exact Iff.rfl
  | out _ t => cases t <;> exact Iff.rfl
  | inn _ t => cases t <;> exact Iff.rfl

theorem hasF_map (a : OA F Con Rol) : (mapOA φF φC φR a).hasF = a.hasF := by
  unfold OA.hasF
  rw [term_map]
  rcases a.term? with _ | t
  · rfl
  · cases t <;> rfl

theorem rshape_map {oc : OClause F Con Rol} (h : RShape oc) : RShape (mapOC φF φC φR oc) := by
  refine ⟨guarded_map φF φC φR h.guarded, ?_, ?_, ?_⟩
  · intro a ha j hj
    have ha' : a ∈ (oc.body ++ oc.head).map (mapOA φF φC φR) := by
      simpa [mapOC, List.map_append] using ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
    rw [term_map] at hj
    rcases ht : a0.term? with _ | t
    · rw [ht] at hj; cases hj
    · rw [ht] at hj
      cases t with
      | z k => cases hj; exact h.zero a0 ha0 j ht
      | f i => cases hj
  · intro a ha b hb hga hgb
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    rw [h.oneRole a0 ha0 b0 hb0 ((guards_map φF φC φR a0 0).1 hga)
      ((guards_map φF φC φR b0 0).1 hgb)]
  · rintro ⟨g, hg, hgg⟩ a ha
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    rw [hasF_map]
    exact h.noF ⟨g0, hg0, (guards_map φF φC φR g0 0).1 hgg⟩ a0 ha0

end Map

variable {CN RN Ind MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
  [DecidableEq MK]

/-! ## The source semantics with an RBox -/

section Sem

variable (nom : Ind → CN)

/-- A model of the SRIQ source (no number restrictions) in which `nom o`
denotes `{ind o}`. -/
def SModelPS {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (Rb : RBox (RSym RN)) : Prop :=
  SModel I O [] Rb ∧ ∀ o d, I.conc (nom o) d ↔ d = ind o

def SEntailsPS (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) (A B : CN) : Prop :=
  ∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelPS nom I ind O Rb →
    ∀ d, I.conc A d → I.conc B d

def SConsistentPS (O : List (Axiom CN RN)) (Rb : RBox (RSym RN)) : Prop :=
  ∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelPS nom I ind O Rb

/-- The clause name of a nominal in the marker language. -/
def nomS : Ind → CM CN RN MK := fun o => .inl (.inl (nom o))

end Sem

variable {nom : Ind → CN} (intro : Concept CN RN → Bool) {O : List (Axiom CN RN)} {rs : List RN}
  {Rb : RBox (RSym RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

theorem kmS_nil_iff {D : Type} {J : Interp (FQ CN RN) (CM CN RN MK) (RSym RN) D} :
    ModelE J (kmS intro O rs [] Mk) ↔ Model J (frS intro O rs Mk) := by
  unfold kmS
  rw [modelE_app, model_embE]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun oc hoc => by simp [cardQ] at hoc⟩

theorem cardSimple_nil : CardSimple Rb ([] : List (CAx CN RN)) := fun _ h => by cases h

/-- **Subsumption with an RBox.** -/
theorem posS_entails_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) (A B : CN) :
    SEntailsPS nom O Rb A B ↔
      EntailsNom (frS intro O rs Mk) (nomS (MK := MK) nom) (.inl (.inl A)) (.inl (.inl B)) := by
  constructor
  · intro h D J hJ hN d hA
    obtain ⟨I, hI, hc⟩ := src_of_km intro hcov hneg hadm hsubO cardSimple_nil hinv
      ((kmS_nil_iff intro).2 hJ)
    choose ind hind using hN
    have := h D I ind ⟨hI, fun o e => by rw [hc]; exact hind o e⟩ d (by rw [hc]; exact hA)
    rwa [hc] at this
  · intro h D I ind hI d hA
    obtain ⟨J, hJ, hc⟩ := km_of_src intro hms hI.1
    have := h D J ((kmS_nil_iff intro).1 hJ) (fun o => ⟨ind o, fun e => by rw [nomS, hc]; exact hI.2 o e⟩)
      d (by rw [hc]; exact hA)
    rwa [hc] at this

/-- **Consistency with an RBox.** -/
theorem posS_consistent_iff (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk) :
    SConsistentPS nom O Rb ↔ ConsistentNom (frS intro O rs Mk) (nomS (MK := MK) nom) := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    obtain ⟨J, hJ, hc⟩ := km_of_src intro hms hI.1
    exact ⟨D, J, (kmS_nil_iff intro).1 hJ,
      fun o => ⟨ind o, fun e => by rw [nomS, hc]; exact hI.2 o e⟩⟩
  · rintro ⟨D, J, hJ, hN⟩
    obtain ⟨I, hI, hc⟩ := src_of_km intro hcov hneg hadm hsubO cardSimple_nil hinv
      ((kmS_nil_iff intro).2 hJ)
    choose ind hind using hN
    exact ⟨D, I, ind, hI, fun o e => by rw [hc]; exact hind o e⟩

/-- **Every clause of `frS` has the shape**, given the marker clauses'. -/
theorem frS_rshape (hMk : ∀ oc ∈ Mk, RShape oc) : ∀ oc ∈ frS intro O rs Mk, RShape oc := by
  intro oc hoc
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    exact rshape_map _ _ _ (tr_rshape intro O rs oc0 h0)
  · exact hMk oc h

/-- **The positive-nominal route with an SRIQ RBox (no number restrictions,
no Self), subsumption**: `km_posnom_entails` over KM's encoded clauses
`frS intro O rs Mk`. -/
theorem km_posnomS_entails (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk)
    (hMk : ∀ oc ∈ Mk, RShape oc) {A B : CN} {E : Type}
    {R : PosRun (FQ CN RN) (CM CN RN MK) (RSym RN) Ind E}
    (h : PosRunOK (frS intro O rs Mk) (nomS nom) R) {e0 : E} (he0 : R.par e0 = none)
    (hQ : R.VB e0 (.a (.l (.cx (.inl (.inl A))))))
    (hsound : ∀ c ∈ R.SE e0,
      ValidB (frS intro O rs Mk) (nomS nom) {.a (.l (.cx (.inl (.inl A))))} c)
    (hB : ∀ c ∈ R.SE e0, MaxA (R.lt e0) c (.a (.l (.cx (.inl (.inl B))))) →
      c.pos ⊆ {.a (.l (.cx (.inl (.inl B))))} ∧ c.neg ⊆ {.a (.l (.cx (.inl (.inl A))))}) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx (.inl (.inl A))))} ∧
        c.pos ⊆ {.a (.l (.cx (.inl (.inl B))))}) ↔ SEntailsPS nom O Rb A B :=
  (posRun_entails_iff (frS_rshape intro hMk) h he0 hQ hsound hB).trans
    (posS_entails_iff intro hcov hneg hadm hsubO hinv hms A B).symm

/-- **The positive-nominal route with an SRIQ RBox, consistency.** -/
theorem km_posnomS_consistent (hcov : Covers O rs) (hneg : NegCover intro O)
    (hadm : ∀ oc ∈ frS intro O rs Mk, AdmS ivS Rb (frS intro O rs Mk) oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ frS intro O rs Mk)
    (hinv : InvBridged Rb rs) (hms : MarkSound (Front.tr intro O rs) Rb Mk)
    (hMk : ∀ oc ∈ Mk, RShape oc) (o : Ind)
    {SG : Finset (PClause (XB (FQ CN RN) (CM CN RN MK) (RSym RN) Ind))}
    (hsound : ∀ c ∈ SG, ValidB (frS intro O rs Mk) (nomS nom) ∅ c)
    (hcomp : PClause.bot ∉ SG → ∃ (E : Type) (R : PosRun (FQ CN RN) (CM CN RN MK) (RSym RN) Ind E),
      PosRunOK (frS intro O rs Mk) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    PClause.bot ∉ SG ↔ SConsistentPS nom O Rb :=
  (posRun_consistent_iff o (frS_rshape intro hMk) hsound hcomp).trans
    (posS_consistent_iff intro hcov hneg hadm hsubO hinv hms).symm

/-! ## The marker clauses have the shape -/

theorem rshape_of' {F Con Rol : Type} {oc : OClause F Con Rol} (hg : oc.Guarded)
    (ht : ∀ a ∈ oc.body ++ oc.head, a.term? = none ∨ a.term? = some (.z 0))
    (h1 : ∀ a ∈ oc.body, ∀ b ∈ oc.body, a.guards 0 → b.guards 0 → a = b) : RShape oc := by
  refine ⟨hg, fun a ha j hj => ?_, h1, fun _ a ha => ?_⟩
  · rcases ht a ha with h | h <;> rw [h] at hj <;> cases hj; rfl
  · unfold OA.hasF
    rcases ht a (List.mem_append_right _ ha) with h | h <;> rw [h]

theorem onX_ng {F Con Rol : Type} (L : List Con) :
    ∀ a ∈ (onX L : List (OA F Con Rol)), ¬ a.guards 0 := by
  intro a ha; simp only [onX, List.mem_map] at ha; obtain ⟨b, -, rfl⟩ := ha; exact id

theorem onZ_ng {F Con Rol : Type} (L : List Con) :
    ∀ a ∈ (onZ L : List (OA F Con Rol)), ¬ a.guards 0 := by
  intro a ha; simp only [onZ, List.mem_map] at ha; obtain ⟨b, -, rfl⟩ := ha; exact id

/-- At most one body atom guards `z₀`. -/
theorem one_of {F Con Rol : Type} {body : List (OA F Con Rol)} (g : OA F Con Rol)
    (h : ∀ a ∈ body, a.guards 0 → a = g) :
    ∀ a ∈ body, ∀ b ∈ body, a.guards 0 → b.guards 0 → a = b :=
  fun a ha b hb hga hgb => (h a ha hga).trans (h b hb hgb).symm

/-- **KM's marker clauses have the shape** (each has at most one body role
atom, over `z₀`, and no Skolem term). -/
theorem mkS_rshape (encs : List (Enc CN RN)) : ∀ oc ∈ mkS encs, RShape oc := by
  intro oc hoc
  have hG := mkS_guarded encs oc hoc
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hoc
  generalize encs.get k = e at hk
  have hX := @onX_term (FQ CN RN) (MCon CN RN) (RSym RN)
  have hZ := @onZ_term (FQ CN RN) (MCon CN RN) (RSym RN)
  have hXg := @onX_ng (FQ CN RN) (MCon CN RN) (RSym RN)
  have hZg := @onZ_ng (FQ CN RN) (MCon CN RN) (RSym RN)
  cases e with
  | ria Gs Cs Ds R A =>
    simp only [encCl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | (hk | rfl)
    · refine rshape_of' hG (fun a ha => Or.inl ?_) (one_of (.cx (mkK k 1)) fun a ha hg => ?_)
      · rcases List.mem_append.1 ha with ha | ha
        · exact hX _ a ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
      · exact absurd hg (hXg _ a ha)
    · simp only [markerMv, List.mem_append, List.mem_map] at hk
      rcases hk with ⟨m, -, rfl⟩ | ⟨p, -, rfl⟩
      · refine rshape_of' hG (fun a ha => ?_) (one_of (.out m.2.1 (.z 0)) fun a ha hg => ?_)
        · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> simp [OA.term?]
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · rfl
          · exact absurd hg id
      · refine rshape_of' hG (fun a ha => Or.inl ?_) (one_of (.cx (mkK k p.2)) fun a ha _ => ?_)
        · simp only [List.singleton_append, List.nil_append, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> rfl
        · simp only [List.mem_singleton] at ha; exact ha
    · refine rshape_of' hG (fun a ha => Or.inl ?_) (one_of (.cx (mkK k 0)) fun a ha hg => ?_)
      · rcases List.mem_append.1 ha with ha | ha
        · rcases List.mem_append.1 ha with ha | ha
          · exact hX _ a ha
          · simp only [List.mem_singleton] at ha; subst ha; rfl
        · exact hX _ a ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact absurd hg (hXg _ a ha)
        · simp only [List.mem_singleton] at ha; exact ha
  | trans Gs Cs Ds T =>
    simp only [encCl, transMarker, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine rshape_of' hG (fun a ha => ?_) (one_of (.out T (.z 0)) fun a ha hg => ?_)
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | (ha | rfl)
        · exact Or.inr rfl
        · exact Or.inr (hZ _ a ha)
        · exact Or.inl rfl
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · rfl
        · exact absurd hg (hZg _ a ha)
    · refine rshape_of' hG (fun a ha => ?_) (one_of (.out T (.z 0)) fun a ha hg => ?_)
      · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [OA.term?]
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rfl
        · exact absurd hg id
    · refine rshape_of' hG (fun a ha => Or.inl ?_) (fun a ha _ _ hg => ?_)
      · rcases List.mem_append.1 ha with ha | ha
        · rcases List.mem_append.1 ha with ha | ha
          · exact hX _ a ha
          · simp only [List.mem_singleton] at ha; subst ha; rfl
        · exact hX _ a ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact absurd hg (hXg _ a ha)
        · simp only [List.mem_singleton] at ha; subst ha; exact absurd hg id
  | fall Gs Ds Cs R T Ls =>
    simp only [encCl, forallMarker, List.mem_cons, List.mem_flatMap, List.mem_singleton,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | ⟨L, -, rfl | rfl⟩
    · refine rshape_of' hG (fun a ha => Or.inl ?_) (fun a ha _ _ hg => absurd hg (hXg _ a ha))
      · rcases List.mem_append.1 ha with ha | ha
        · exact hX _ a ha
        · simp only [List.mem_singleton] at ha; subst ha; rfl
    · refine rshape_of' hG (fun a ha => ?_) (one_of (.out L (.z 0)) fun a ha hg => ?_)
      · simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
        rcases ha with rfl | rfl | ha | ha
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (hZ _ a ha)
        · exact Or.inr (hZ _ a ha)
      · simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact absurd hg id
        · rfl
        · exact absurd hg (hZg _ a ha)
    · refine rshape_of' hG (fun a ha => ?_) (one_of (.out L (.z 0)) fun a ha hg => ?_)
      · simp only [List.cons_append, List.singleton_append, List.nil_append, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [OA.term?]
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact absurd hg id
        · rfl

/-- **SROIQ without Self and without number restrictions, positive route,
subsumption** — KM's encodings `mkS encs` of role inclusions, chains,
transitivity and universal propagation (the hypotheses of
`km_sriq_enc_entails_iff`), nominals of any polarity, and a run state meeting
`PosRunOK`. -/
theorem km_posnom_sroiq_entails [Fintype CN] [Fintype RN] {encs : List (Enc CN RN)} (hcov : Covers O rs)
    (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) {A B : CN} {E : Type}
    {R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E}
    (h : PosRunOK (frS intro O rs (mkS encs)) (nomS nom) R) {e0 : E} (he0 : R.par e0 = none)
    (hQ : R.VB e0 (.a (.l (.cx (.inl (.inl A))))))
    (hsound : ∀ c ∈ R.SE e0,
      ValidB (frS intro O rs (mkS encs)) (nomS nom) {.a (.l (.cx (.inl (.inl A))))} c)
    (hB : ∀ c ∈ R.SE e0, MaxA (R.lt e0) c (.a (.l (.cx (.inl (.inl B))))) →
      c.pos ⊆ {.a (.l (.cx (.inl (.inl B))))} ∧ c.neg ⊆ {.a (.l (.cx (.inl (.inl A))))}) :
    (∃ c ∈ R.SE e0, c.neg ⊆ {.a (.l (.cx (.inl (.inl A))))} ∧
        c.pos ⊆ {.a (.l (.cx (.inl (.inl B))))}) ↔ SEntailsPS nom O Rb A B :=
  km_posnomS_entails intro hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) (mkS_rshape encs) h he0 hQ
    hsound hB

/-- **SROIQ without Self and without number restrictions, positive route,
consistency.** -/
theorem km_posnom_sroiq_consistent [Fintype CN] [Fintype RN] {encs : List (Enc CN RN)} (hcov : Covers O rs)
    (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (o : Ind)
    {SG : Finset (PClause (XB (FQ CN RN) (MCon CN RN) (RSym RN) Ind))}
    (hsound : ∀ c ∈ SG, ValidB (frS intro O rs (mkS encs)) (nomS nom) ∅ c)
    (hcomp : PClause.bot ∉ SG → ∃ (E : Type) (R : PosRun (FQ CN RN) (MCon CN RN) (RSym RN) Ind E),
      PosRunOK (frS intro O rs (mkS encs)) (nomS nom) R ∧ ∃ e0 Q, R.VB e0 (.a (.l (.cx Q)))) :
    PClause.bot ∉ SG ↔ SConsistentPS nom O Rb :=
  km_posnomS_consistent intro hcov hneg (adm_frS htr (fun e he => (henc e he).2) hmir)
    (hsub_frS hsubT) hinv (markSound_mkS (fun e he => (henc e he).1)) (mkS_rshape encs) o hsound
    hcomp

end ContextCalculus.CBAlg.FrontPosS
