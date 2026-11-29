import ContextCalculus.CBAlg.FrontSRIQX
import ContextCalculus.CBAlg.FrontSelfQ

/-!
# SRIQ with Self and number restrictions on any simple role

`FrontSRIQX` needs the loop-role condition (no counted role has loops)
whenever a positive Self axiom meets a number restriction.  With the merge
role of `FrontSelfQ` the condition goes: KM's clause set with loop atoms
(`kmSGX`) has head inequations only between Skolem terms (`kmSGX_hneF`), so
`elimQ` applies to it.

* **`km_sriqgxq_entails_iff`**, `km_sriqgxq_unsat_iff`,
  `km_sriqgxq_consistent_iff`: one run of the engine instance with equality
  on `elimQ (kmSGX …)` gives exactly the source's answers, for SRIQ (number
  restrictions with inverse roles and complex fillers on simple roles, role
  chains, transitivity, KM's marker encoding) with Self, reflexive and
  irreflexive axioms on simple roles, **with no condition on loops**.
-/

namespace ContextCalculus.CBAlg.FrontSRIQXQ

set_option linter.unusedSectionVars false

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontTrans FrontRIA Front FrontQ FrontCard
  EqGlobal FrontSRIQ FrontQG FrontSRIQG FrontSelf FrontSelfE FrontSRIQX FrontSelfQ

section Shape

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}
  {Xs : List (SelfAx CN RN)}

theorem cardClG_hneF (k : ℕ) (ax : CAxG CN RN) :
    ∀ oc ∈ cardClG k ax, ∀ q ∈ oc.hne, OT.IsF q.1 ∧ OT.IsF q.2 := by
  intro oc hoc q hq
  rcases ax with ⟨n, A, r, C⟩ | ⟨n, A, r, C⟩ | ⟨n, r, C, A⟩ | r <;>
    simp only [cardClG, List.mem_singleton] at hoc
  · simp only [atLeastCl, List.mem_append, List.mem_flatMap, List.mem_map] at hoc
    rcases hoc with ⟨i, -, hi⟩ | ⟨p, -, rfl⟩
    · simp at hi; rcases hi with rfl | rfl <;> simp at hq
    · simp at hq; subst hq; exact ⟨trivial, trivial⟩
  · subst hoc; simp [atMostCl] at hq
  · subst hoc; simp [atLeastRec] at hq
  · subst hoc; simp [functionalCl] at hq

/-- KM's head inequations are between Skolem terms. -/
theorem kmSGX_hneF : ∀ oc ∈ kmSGX intro O rs X Mk Xs, HneF oc := by
  intro oc hoc q hq
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, h0, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 h0 with h1 | h1
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h1
      simp [liftE, embE] at hq
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
      obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hc
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 (show q ∈ c.hne.map (mapOQ id) by
        simpa [liftE, mapOCE] using hq)
      obtain ⟨h1, h2⟩ := cardClG_hneF _ _ c hk q0 hq0
      rcases hq1 : q0.1 with j | i
      · rw [hq1] at h1; cases h1
      rcases hq2 : q0.2 with j' | i'
      · rw [hq2] at h2; cases h2
      simp [mapOQ, hq1, hq2, mapOT, OT.IsF]
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    cases x <;> simp [selfClG] at hq

end Shape

/-! ## One run of the engine instance with equality -/

section EndToEnd

open EqRust EqProc

variable {CN RN : Type} [DecidableEq CN] [DecidableEq RN] [Fintype CN]
variable {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN}
  {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)} {encs : List (Enc CN RN)} {Xs : List (SelfAx CN RN)}

variable (intro O rs X encs Xs) in
/-- The clause set of SRIQ with Self, loops named and `x ≈ z` as the merge role. -/
abbrev elimGXQ := elimQ (kmSGX intro O rs X (mkS encs) Xs)

variable (intro O rs X encs Xs) in
def symsGXQ : Finset (MCon CN RN ⊕ RSym RN) :=
  symsCE (elimGXQ intro O rs X encs Xs) ∪ Finset.univ.image (fun A => .inl (.inl (.inl A)))

variable (intro O rs X encs Xs) in
def gxqname (A : CN) : FinOf (symsGXQ intro O rs X encs Xs) := pull _ (.inl (.inl (.inl A)))

theorem mem_symsGXQ (A : CN) :
    (.inl (.inl (.inl A)) : MCon CN RN ⊕ RSym RN) ∈ symsGXQ intro O rs X encs Xs :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

attribute [local irreducible] saturateE runE

variable {fr : GF (elimGXQ intro O rs X encs Xs) → ℕ} {rid : GR (elimGXQ intro O rs X encs Xs) → ℕ}

local notation "RGQ" =>
  rustSetupE (finLE (elimGXQ intro O rs X encs Xs) (symsGXQ intro O rs X encs Xs)) fr rid

/-- **SRIQ with Self, end to end, subsumption for every pair, no loop-role
condition**: one run of the engine instance with equality on the clause set
with the merge role reads off exactly the source's subsumptions. -/
theorem km_sriqgxq_entails_iff
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A B : CN) :
    (PClause.bot ∈ saturateE RGQ (.inl (some (gxqname intro O rs X encs Xs A))) ∨
      unitG (.p (.c (gxqname intro O rs X encs Xs B)) none) ∈
        saturateE RGQ (.inl (some (gxqname intro O rs X encs Xs A)))) ↔ SGXEntails O X Rb Xs A B :=
  (km_selfQ_entails_iff (kmSGX_guarded (mkS_guarded encs)) kmSGX_hneF kmSGX_ineq
    Finset.subset_union_left hfr hrid (mem_symsGXQ A) (mem_symsGXQ B)).trans
    (sriqgx_entails_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)) A B)

theorem km_sriqgxq_unsat_iff
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) (A : CN) :
    PClause.bot ∈ saturateE RGQ (.inl (some (gxqname intro O rs X encs Xs A))) ↔
      SGXUnsat O X Rb Xs A :=
  (km_selfQ_unsat_iff (kmSGX_guarded (mkS_guarded encs)) kmSGX_hneF kmSGX_ineq
    Finset.subset_union_left hfr hrid (mem_symsGXQ A)).trans
    (sriqgx_unsat_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)) A)

theorem km_sriqgxq_consistent_iff
    (hfr : Function.Injective fr) (hrid : Function.Injective rid)
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax)
    (htr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hX : CardSimpleG Rb X) (hinv : InvBridged Rb rs) (hXs : SelfOK Rb rs Xs) :
    PClause.bot ∉ saturateE RGQ (.inl none) ↔ SGXConsistent O X Rb Xs :=
  (km_selfQ_consistent_iff (kmSGX_guarded (mkS_guarded encs)) kmSGX_hneF kmSGX_ineq
    Finset.subset_union_left hfr hrid).trans
    (sriqgx_consistent_iff hcov hneg hcg hng (adm_trG htr (fun e he => (henc e he).2) hmir)
      (hsub_frB hsubT) hX hinv hXs (markSound_mkS (fun e he => (henc e he).1)))

end EndToEnd

end ContextCalculus.CBAlg.FrontSRIQXQ
