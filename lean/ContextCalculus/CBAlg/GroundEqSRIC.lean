import ContextCalculus.CBAlg.GroundEqSRI
import ContextCalculus.CBAlg.AtLeastSRIC

/-!
# H5 with an RBox and complex class assertions

`GroundEqSRI` runs KM's ground context with equality on `kmSG` (the marker
encoding of the RBox) and the ABox facts `trAS`, for class assertions of
class names (`AtomicAB`).  `AtLeastSRIC` relates a source with complex class
assertions to `kmSGA` (`kmSG` with the definers of the asserted concepts;
KM's frontend writes `C(a)` as `qn (nnf C)(a)` with `qn (nnf C)`'s definer
clauses) for number restrictions of all four kinds over simple roles
(`sriqgAC_consistent_iff`, `sriqgAC_entails_iff`).  This file composes the
two, as `GroundEqSRI` does for `kmSG`:

* **`kmSGA_ineq`**: the definer clauses have no inequation, so `kmSGA` meets
  `IneqOK`.
* `SRIHypC`: the hypotheses of `AtLeastSRIC`'s model directions (the base
  list `trGA`, the asserted concepts admitted by `ABoxOK`).
* **`km_eqSC_consistent_iffN`**, **`km_eqSC_entails_iffN`**: with a tune
  meeting `TuneOKN` (KM's owner-major ranks) and no hypothesis on the run,
  the source with its RBox and its ABox of complex class assertions is
  consistent iff KM's saturated ground state has no empty clause; `A ⊑ B`
  iff the ground state or the query context of `A` has the empty clause,
  or the latter `→ B(x)`.
-/

namespace ContextCalculus.CBAlg.GroundEqSRIC

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround AtLeastSRI AtLeastSRIC
  GroundEqRoute GroundEqRun GroundEqSound GroundEqModel GroundEqKM GroundEqSRI

set_option linter.unusedSectionVars false

section Ineq

variable {CN RN MK Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK] [DecidableEq Ind]
  {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}
  {Ab : ABox CN RN Ind} {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

/-- **KM's clauses with the asserted concepts' definers meet `IneqOK`.** -/
theorem kmSGA_ineq : IneqOK (kmSGA intro O rs X Ab Mk) := by
  intro oc hoc p hp
  rcases List.mem_append.1 hoc with h | h
  · obtain ⟨oc0, -, rfl⟩ := List.mem_map.1 h
    simp [embE] at hp
  · have hc := ineqOK_map id Sum.inl id (cardG_ineq X) oc h p hp
    exact ⟨creates_mono (fun c hc => List.mem_append_right _ hc) hc.1,
      creates_mono (fun c hc => List.mem_append_right _ hc) hc.2⟩

end Ineq

section Run

attribute [local irreducible] Ground.gsaturate Ground.grun

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN]
  [Fintype Ind] {intro : Concept CN RN → Bool}
  {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {encs : List (Enc CN RN)}

variable (intro rs encs) in
/-- KM's clauses on the route: `kmSGA` with the marker families. -/
abbrev LC_ (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  kmSGA intro O rs X Ab (mkS encs)

variable (intro rs encs) in
abbrev SCF (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  FinOf (symsFE (LC_ intro rs encs O X Ab))
variable (intro rs encs) in
abbrev SCC (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  FinOf (eSC (LC_ intro rs encs O X Ab) (trAS (MK := ℕ × ℕ) Ab) (namesEX CN RN))
variable (intro rs encs) in
abbrev SCR (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  FinOf (eSR (LC_ intro rs encs O X Ab) (trAS (MK := ℕ × ℕ) Ab))

variable (intro rs encs) in
/-- KM's run with equality on the interned clauses (with the asserted
concepts' definers) and facts. -/
noncomputable abbrev kmSC (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)
    (t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind) :=
  kmK (eO (LC_ intro rs encs O X Ab) (trAS Ab) (namesEX CN RN))
    (eA (LC_ intro rs encs O X Ab) (trAS Ab) (namesEX CN RN)) t

variable (intro rs encs) in
/-- The interned name of a class. -/
def snameC (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) (A : CN) :
    SCC intro rs encs O X Ab :=
  pull _ (.inl (.inl A))

theorem mem_eSCC (A : CN) :
    (.inl (.inl A) : MCon CN RN) ∈ eSC (LC_ intro rs encs O X Ab) (trAS (MK := ℕ × ℕ) Ab) (namesEX CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

/-- The hypotheses of `AtLeastSRIC`'s two model directions. -/
structure SRIHypC (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind) :
    Prop where
  cov : Covers O rs
  neg : NegCover intro O
  cg : ∀ ax ∈ X, CovG rs ax
  ng : ∀ ax ∈ X, NegG intro ax
  tr : ∀ oc ∈ trGA intro O rs X Ab, TrAdm encs Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trGA intro O rs X Ab) Rb e ∧ EncAdm Rb e
  mir : Mirror ivS Rb
  subT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs
  simple : CardSimpleG Rb X
  inv : InvBridged Rb rs
  ab : ABoxOK rs Ab

theorem SRIHypC.cons_iff (h : SRIHypC intro rs encs O X Rb Ab) :
    SGConsistentA O X Rb Ab [] ↔ ConsistentAE (LC_ intro rs encs O X Ab) (trAS Ab) :=
  sriqgAC_consistent_iff h.cov h.neg h.cg h.ng (adm_trGA h.tr (fun e he => (h.enc e he).2) h.mir)
    (hsub_frBA h.subT) h.simple h.inv (markSound_mkS (fun e he => (h.enc e he).1)) h.ab

theorem SRIHypC.ent_iff (h : SRIHypC intro rs encs O X Rb Ab) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      EntailsAE (LC_ intro rs encs O X Ab) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) :=
  sriqgAC_entails_iff h.cov h.neg h.cg h.ng (adm_trGA h.tr (fun e he => (h.enc e he).2) h.mir)
    (hsub_frBA h.subT) h.simple h.inv (markSound_mkS (fun e he => (h.enc e he).1)) h.ab A B

theorem lc_guarded : ∀ oc ∈ LC_ intro rs encs O X Ab, GuardedE oc :=
  kmSGA_guarded (mkS_guarded encs)

/-- **H5 with an RBox and complex class assertions, consistency** (tune
`TuneOKN`, no hypothesis on the run). -/
theorem km_eqSC_consistent_iffN (h : SRIHypC intro rs encs O X Rb Ab)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    SGConsistentA O X Rb Ab [] ↔ PClause.bot ∉ (ksat (kmSC intro rs encs O X Ab t)).1 := by
  rw [h.cons_iff, ← consistent_eO_iff (extra := namesEX CN RN) trAS_ind, ← consistentK_iff_AE]
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab))
  have h2 := eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSGA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab) (Mk := mkS encs))
  have h4 := kmK_consistent_iffN h1 h2 ht h3
  convert h4 using 4

/-- **H5 with an RBox and complex class assertions, subsumption** (tune
`TuneOKN`, no hypothesis on the run). -/
theorem km_eqSC_entails_iffN (h : SRIHypC intro rs encs O X Rb Ab)
    {t : TuneE (SCF intro rs encs O X Ab) (SCC intro rs encs O X Ab) (SCR intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      (PClause.bot ∈ (ksat (kmSC intro rs encs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmSC intro rs encs O X Ab t)).2 (.inl (some (snameC intro rs encs O X Ab A))) ∨
        unitG (.p (.c (snameC intro rs encs O X Ab B)) none) ∈
          (ksat (kmSC intro rs encs O X Ab t)).2 (.inl (some (snameC intro rs encs O X Ab A)))) := by
  have hC := km_eqSC_consistent_iffN h ht
  rw [h.cons_iff] at hC
  have hE := kmK_entails_iff (eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
      (lc_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X) (Ab := Ab)))
    (eA_indFact (L := LC_ intro rs encs O X Ab) (extra := namesEX CN RN)
      (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))) ht.toTuneOK
    (eO_ineq (kmSGA_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Ab := Ab) (Mk := mkS encs)))
    (snameC intro rs encs O X Ab A) (snameC intro rs encs O X Ab B)
  rw [h.ent_iff, entailsAE_sep lc_guarded, hC, not_not, ← hE]
  unfold snameC
  rw [entails_eO_iff (mem_eSCC A) (mem_eSCC B)]

end Run

end ContextCalculus.CBAlg.GroundEqSRIC
