import ContextCalculus.CBAlg.GroundEqRouteN
import ContextCalculus.CBAlg.AtLeastSRI

/-!
# H5 with an RBox: at-most restrictions, role hierarchy, chains and an ABox

`GroundEqRoute` proves KM's run with equality (`kmK`) right for any guarded
clause list with `IneqOK` and facts between individuals, and applies it to
`trQA` (no RBox).  `AtLeastSRI` relates a source with an RBox of role
inclusions, chains and transitivity (KM's marker encoding) and an ABox of
class-name and role assertions to KM's clause set `kmSG` with the facts
`trAS`, for number restrictions of all four kinds over simple roles
(`sriqgA_consistent_iff`, `sriqgA_entails_iff`).  This file composes the
two: the run with equality on the interned `kmSG` and `trAS`.

* **`kmSG_ineq`**: KM's clauses with the marker families
  meet `IneqOK` (the marker and definer clauses have no inequation; the
  cardinality clauses create both terms of every head inequation).
* `trAS_conc`: without role assertions the facts are concept facts.
* **`km_eqS_consistent_iff`**, **`km_eqS_entails_iff`**: an ALCHI ontology
  with number restrictions over simple roles (at-most and functionality
  included), an RBox of role inclusions, chains and transitivity encoded by
  KM's marker families, and an ABox of class-name and role assertions is
  consistent iff KM's saturated ground state (run with equality on the
  interned clauses) has no empty clause; `A ⊑ B` iff the ground state or the
  query context of `A` has the empty clause, or the latter `→ B(x)`.  With
  role assertions the run hypothesis is `NoIndK` (no two individuals
  merged), as on the RBox-free route.
* **`km_eqS_consistent_iffN`**, **`km_eqS_entails_iffN`**: the same with a
  tune meeting `TuneOKN` (KM's owner-major ranks, `tuneOKN_O`) and no
  hypothesis on the run.
-/

namespace ContextCalculus.CBAlg.GroundEqSRI

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ
  FrontQG FrontSRIQG FrontABox AboxSep Ground GroundSRI AtLeastGround AtLeastSRI GroundEqRoute
  GroundEqRun GroundEqSound GroundEqModel GroundEqKM

set_option linter.unusedSectionVars false

section Ineq

variable {CN RN MK : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq MK]
  {intro : Concept CN RN → Bool} {O : List (Axiom CN RN)} {rs : List RN} {X : List (CAxG CN RN)}
  {Mk : List (OClause (FQ CN RN) (CM CN RN MK) (RSym RN))}

/-- **KM's clauses with the marker families meet `IneqOK`.** -/
theorem kmSG_ineq : IneqOK (kmSG intro O rs X Mk) := by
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

theorem trAS_conc (h : Ab.ras = []) :
    ∀ a ∈ trAS (CN := CN) (RN := RN) (MK := ℕ × ℕ) Ab, ∃ B o, a = .c B (.i o) := by
  intro a ha
  simp only [trAS, h, List.map_nil, List.append_nil, List.mem_map] at ha
  obtain ⟨p, -, rfl⟩ := ha
  exact ⟨_, p.2, rfl⟩

variable (intro rs encs) in
/-- KM's clauses on the route: `kmSG` with the marker families. -/
abbrev LE_ (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) :=
  kmSG intro O rs X (mkS encs)

variable (intro rs encs) in
abbrev SEF (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) := FinOf (symsFE (LE_ intro rs encs O X))
variable (intro rs encs) in
abbrev SEC (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  FinOf (eSC (LE_ intro rs encs O X) (trAS (MK := ℕ × ℕ) Ab) (namesEX CN RN))
variable (intro rs encs) in
abbrev SER (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) :=
  FinOf (eSR (LE_ intro rs encs O X) (trAS (MK := ℕ × ℕ) Ab))

variable (intro rs encs) in
/-- KM's run with equality on the interned clauses and facts. -/
noncomputable abbrev kmS (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind)
    (t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind) :=
  kmK (eO (LE_ intro rs encs O X) (trAS Ab) (namesEX CN RN))
    (eA (LE_ intro rs encs O X) (trAS Ab) (namesEX CN RN)) t

variable (intro rs encs) in
/-- The interned name of a class. -/
def sname (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) (A : CN) :
    SEC intro rs encs O X Ab :=
  pull _ (.inl (.inl A))

theorem mem_eSCX (A : CN) :
    (.inl (.inl A) : MCon CN RN) ∈ eSC (LE_ intro rs encs O X) (trAS (MK := ℕ × ℕ) Ab) (namesEX CN RN) :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨A, Finset.mem_univ _, rfl⟩)

/-- The hypotheses of `AtLeastSRI`'s two model directions, for every kind of
number restriction (`CardSimpleG`: at-most restrictions and functionality
over simple roles, as OWL 2 DL asks). -/
structure SRIHyp (intro : Concept CN RN → Bool) (rs : List RN) (encs : List (Enc CN RN))
    (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Rb : RBox (RSym RN)) (Ab : ABox CN RN Ind) :
    Prop where
  cov : Covers O rs
  neg : NegCover intro O
  cg : ∀ ax ∈ X, CovG rs ax
  ng : ∀ ax ∈ X, NegG intro ax
  tr : ∀ oc ∈ trG intro O rs X, TrAdm encs Rb rs oc
  enc : ∀ e ∈ encs, EncOK (trG intro O rs X) Rb e ∧ EncAdm Rb e
  mir : Mirror ivS Rb
  subT : ∀ p ∈ Rb.sub,
    (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs
  simple : CardSimpleG Rb X
  inv : InvBridged Rb rs
  ab : AtomicAB rs Ab

theorem SRIHyp.cons_iff (h : SRIHyp intro rs encs O X Rb Ab) :
    SGConsistentA O X Rb Ab [] ↔ ConsistentAE (LE_ intro rs encs O X) (trAS Ab) :=
  sriqgA_consistent_iff h.cov h.neg h.cg h.ng (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir)
    (hsub_frB h.subT) h.simple h.inv (markSound_mkS (fun e he => (h.enc e he).1)) h.ab

theorem SRIHyp.ent_iff (h : SRIHyp intro rs encs O X Rb Ab) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      EntailsAE (LE_ intro rs encs O X) (trAS Ab) (.inl (.inl A)) (.inl (.inl B)) :=
  sriqgA_entails_iff h.cov h.neg h.cg h.ng (adm_trG h.tr (fun e he => (h.enc e he).2) h.mir)
    (hsub_frB h.subT) h.simple h.inv (markSound_mkS (fun e he => (h.enc e he).1)) h.ab A B

theorem le_guarded : ∀ oc ∈ LE_ intro rs encs O X, GuardedE oc :=
  kmSG_guarded (mkS_guarded encs)

/-- **H5 with an RBox, consistency.**  The source with its RBox and ABox is
consistent iff KM's saturated ground state has no empty clause.  Without
role assertions no hypothesis on the run. -/
theorem km_eqS_consistent_iff (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t)
    (hrun : Ab.ras ≠ [] → GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) :
    SGConsistentA O X Rb Ab [] ↔ PClause.bot ∉ (ksat (kmS intro rs encs O X Ab t)).1 := by
  rw [h.cons_iff, ← consistent_eO_iff (extra := namesEX CN RN) trAS_ind, ← consistentK_iff_AE]
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs))
  have h4 := kmK_consistent_iff h1 h2 ht h3
  convert h4 ?_ using 4
  intro hn
  have := hrun (fun hr => hn (eA_conc (trAS_conc hr)))
  convert this using 4

/-- **H5 with an RBox, subsumption.**  `A ⊑ B` holds with the RBox and the
ABox iff KM's saturated ground state has the empty clause, or the query
context of `A` in the same saturation has the empty clause or `→ B(x)`. -/
theorem km_eqS_entails_iff (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOK t)
    (hrun : Ab.ras ≠ [] → GroundEqRole.NoIndK (ksat (kmS intro rs encs O X Ab t)).1) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      (PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (sname intro rs encs O X Ab B)) none) ∈
          (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A)))) := by
  have hC := km_eqS_consistent_iff h ht hrun
  rw [h.cons_iff] at hC
  have hE := kmK_entails_iff (eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
      (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X)))
    (eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
      (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))) ht
    (eO_ineq (kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs)))
    (sname intro rs encs O X Ab A) (sname intro rs encs O X Ab B)
  rw [h.ent_iff, entailsAE_sep le_guarded, hC, not_not, ← hE]
  unfold sname
  rw [entails_eO_iff (mem_eSCX A) (mem_eSCX B)]

/-- **H5 with an RBox, consistency, no run hypothesis** (tune `TuneOKN`). -/
theorem km_eqS_consistent_iffN (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) :
    SGConsistentA O X Rb Ab [] ↔ PClause.bot ∉ (ksat (kmS intro rs encs O X Ab t)).1 := by
  rw [h.cons_iff, ← consistent_eO_iff (extra := namesEX CN RN) trAS_ind, ← consistentK_iff_AE]
  have h1 := eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X))
  have h2 := eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
    (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))
  have h3 := eO_ineq (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
    (kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs))
  have h4 := kmK_consistent_iffN h1 h2 ht h3
  convert h4 using 4

/-- **H5 with an RBox, subsumption, no run hypothesis** (tune `TuneOKN`). -/
theorem km_eqS_entails_iffN (h : SRIHyp intro rs encs O X Rb Ab)
    {t : TuneE (SEF intro rs encs O X) (SEC intro rs encs O X Ab) (SER intro rs encs O X Ab) Ind}
    (ht : TuneOKN t) (A B : CN) :
    SGEntailsA O X Rb Ab [] A B ↔
      (PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).1 ∨
        PClause.bot ∈ (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A))) ∨
        unitG (.p (.c (sname intro rs encs O X Ab B)) none) ∈
          (ksat (kmS intro rs encs O X Ab t)).2 (.inl (some (sname intro rs encs O X Ab A)))) := by
  have hC := km_eqS_consistent_iffN h ht
  rw [h.cons_iff] at hC
  have hE := kmK_entails_iff (eO_guarded (Af := trAS (MK := ℕ × ℕ) Ab) (extra := namesEX CN RN)
      (le_guarded (intro := intro) (rs := rs) (encs := encs) (O := O) (X := X)))
    (eA_indFact (L := LE_ intro rs encs O X) (extra := namesEX CN RN)
      (trAS_ind (CN := CN) (RN := RN) (MK := ℕ × ℕ) (Ab := Ab))) ht.toTuneOK
    (eO_ineq (kmSG_ineq (intro := intro) (O := O) (rs := rs) (X := X) (Mk := mkS encs)))
    (sname intro rs encs O X Ab A) (sname intro rs encs O X Ab B)
  rw [h.ent_iff, entailsAE_sep le_guarded, hC, not_not, ← hE]
  unfold sname
  rw [entails_eO_iff (mem_eSCX A) (mem_eSCX B)]

end Run

end ContextCalculus.CBAlg.GroundEqSRI
