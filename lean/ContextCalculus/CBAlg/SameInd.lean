import ContextCalculus.CBAlg.GroundSRI

/-!
# `SameIndividual`: the engine's eager quotient

engine.rs `merge_asserted_ground_equalities` takes every unit ground
equation `→ a ≈ b` (KM's `SameIndividual`), computes the union-find closure,
and rewrites every individual to the least one of its class before
saturation (collapsed inequalities become empty clauses).  This module
proves that the quotient is exact, for any TBox language of `AboxSep`
(ALCHI axioms, number restrictions with inverse roles and complex fillers,
an RBox of inclusions and chains):

* `quot_consistent_iff`, `quot_entails_iff`: with a quotient map `ρ`
  (`QuotOK`: the two individuals of a `SameIndividual` pair have one
  representative, every individual is linked to its representative by a
  chain of `SameIndividual` pairs), the ontology with its ABox and identity
  assertions has exactly the answers of the renamed ABox with the renamed
  `DifferentIndividuals` pairs and no `SameIndividual` pair;
* `km_same_run_consistent`, `km_same_run_entails`: with an RBox of chains
  and transitivity and `SameIndividual` assertions, the run of the ground
  context on the renamed ABox (section 4.22) gives consistency and every
  subsumption.
-/

namespace ContextCalculus.CBAlg.SameInd

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontSRIQ FrontQG
  FrontSRIQG FrontABox AboxSep Ground GroundSRI

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type}

/-- The ABox with every individual renamed. -/
def ren (ρ : Ind → Ind) (Ab : ABox CN RN Ind) : ABox CN RN Ind :=
  ⟨Ab.cas.map (fun p => (p.1, ρ p.2)), Ab.ras.map (fun p => (p.1, ρ p.2.1, ρ p.2.2))⟩

/-- The renamed `DifferentIndividuals` pairs. -/
def renD (ρ : Ind → Ind) (idn : List (Ind × Ind × Bool)) : List (Ind × Ind × Bool) :=
  (idn.filter (fun t => t.2.2 = false)).map (fun t => (ρ t.1, ρ t.2.1, false))

/-- Two individuals joined by a `SameIndividual` pair. -/
def SameR (idn : List (Ind × Ind × Bool)) (a b : Ind) : Prop :=
  (a, b, true) ∈ idn ∨ (b, a, true) ∈ idn

/-- A quotient map for the `SameIndividual` pairs (the union-find
representatives). -/
structure QuotOK (ρ : Ind → Ind) (idn : List (Ind × Ind × Bool)) : Prop where
  same : ∀ t ∈ idn, t.2.2 = true → ρ t.1 = ρ t.2.1
  cls : ∀ x, Relation.ReflTransGen (SameR idn) x (ρ x)

variable {O : List (Axiom CN RN)} {X : List (CAxG CN RN)} {Rb : RBox (RSym RN)}
  {Ab : ABox CN RN Ind} {idn : List (Ind × Ind × Bool)} {ρ : Ind → Ind}

theorem ind_cls {D : Type} {ind : Ind → D} (h : IdHolds ind idn) {x y : Ind}
    (hxy : Relation.ReflTransGen (SameR idn) x y) : ind x = ind y := by
  induction hxy with
  | refl => rfl
  | tail _ hb ih =>
    rw [ih]
    rcases hb with hb | hb
    · exact (h _ hb).1 rfl
    · exact ((h _ hb).1 rfl).symm

theorem quot_fwd (hq : QuotOK ρ idn) {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : SModelGA I ind O X Rb Ab idn) : SModelGA I ind O X Rb (ren ρ Ab) (renD ρ idn) := by
  have hc : ∀ x, ind (ρ x) = ind x := fun x => (ind_cls hI.2.2.2 (hq.cls x)).symm
  refine ⟨hI.1, fun p hp => ?_, fun p hp => ?_, fun t ht => ?_⟩
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hI.2.1 q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    simpa [hc] using hI.2.2.1 q hq'
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 ht
    have hf := (List.mem_filter.1 hq').2
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    rw [hc, hc]
    exact (hI.2.2.2 q (List.mem_filter.1 hq').1).2 (by simpa using hf)

theorem quot_bwd (hq : QuotOK ρ idn) {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : SModelGA I ind O X Rb (ren ρ Ab) (renD ρ idn)) :
    SModelGA I (ind ∘ ρ) O X Rb Ab idn := by
  refine ⟨hI.1, fun p hp => hI.2.1 _ (List.mem_map.2 ⟨p, hp, rfl⟩),
    fun p hp => hI.2.2.1 _ (List.mem_map.2 ⟨p, hp, rfl⟩), fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact congrArg ind (hq.same t ht h)
  · exact (hI.2.2.2 _ (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp [h]⟩, rfl⟩)).2 rfl

/-- **The quotient is exact: consistency.** -/
theorem quot_consistent_iff (hq : QuotOK ρ idn) :
    SGConsistentA O X Rb Ab idn ↔ SGConsistentA O X Rb (ren ρ Ab) (renD ρ idn) :=
  ⟨fun ⟨D, I, ind, hI⟩ => ⟨D, I, ind, quot_fwd hq hI⟩,
    fun ⟨D, I, ind, hI⟩ => ⟨D, I, ind ∘ ρ, quot_bwd hq hI⟩⟩

/-- **The quotient is exact: subsumption.** -/
theorem quot_entails_iff (hq : QuotOK ρ idn) (A B : CN) :
    SGEntailsA O X Rb Ab idn A B ↔ SGEntailsA O X Rb (ren ρ Ab) (renD ρ idn) A B :=
  ⟨fun h D I ind hI => h D I (ind ∘ ρ) (quot_bwd hq hI),
    fun h D I ind hI => h D I ind (quot_fwd hq hI)⟩

theorem renD_nil (h : ∀ t ∈ idn, t.2.2 = true) : renD ρ idn = [] := by
  unfold renD
  rw [List.filter_eq_nil_iff.2 (fun t ht => by simp [h t ht])]
  rfl

theorem atomic_ren {rs : List RN} (hab : AtomicAB rs Ab) : AtomicAB rs (ren ρ Ab) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hab.1 q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact hab.2 q hq

/-! ## With the engine's run -/

section EndToEnd

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind] [Fintype CN] [Fintype Ind]
  {intro : Concept CN RN → Bool} {rs : List RN} {encs : List (Enc CN RN)}
  {L : List (OClause (FQ CN RN) (MCon CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (MCon CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesEX CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

/-- **`SameIndividual` with an RBox, end to end: consistency.**  With only
`SameIndividual` pairs (`hs`) and the engine's quotient `ρ`, the ontology
is consistent iff the ground context of the run on the renamed ABox lacks
the empty clause. -/
theorem km_same_run_consistent (hq : QuotOK ρ idn) (hs : ∀ t ∈ idn, t.2.2 = true)
    (hL : L = frS intro O rs (mkS encs)) (hAf : Af = trAS (ren ρ Ab))
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    SGConsistentA O [] Rb Ab idn ↔
      PClause.bot ∉ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 := by
  rw [quot_consistent_iff hq, renD_nil hs]
  exact km_sri_abox_run_consistent hL hAf hcov hneg htr henc hmir hsubT hinv (atomic_ren hab)
    hirr htrans

/-- **End to end: subsumption.** -/
theorem km_same_run_entails (hq : QuotOK ρ idn) (hs : ∀ t ∈ idn, t.2.2 = true)
    (hL : L = frS intro O rs (mkS encs)) (hAf : Af = trAS (ren ρ Ab))
    (hcov : Covers O rs) (hneg : NegCover intro O)
    (htr : ∀ oc ∈ Front.tr intro O rs, TrAdm encs Rb rs oc)
    (henc : ∀ e ∈ encs, EncOK (Front.tr intro O rs) Rb e ∧ EncAdm Rb e) (hmir : Mirror ivS Rb)
    (hsubT : ∀ p ∈ Rb.sub,
      (inclC p.1 p.2 : OClause (FSym CN RN) (CSym CN RN) (RSym RN)) ∈ Front.tr intro O rs)
    (hinv : InvBridged Rb rs) (hab : AtomicAB rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) (A B : CN) :
    SGEntailsA O [] Rb Ab idn A B ↔
      (PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl (.inl A))))) ∨
        unitC (.cx (pull _ (.inl (.inl B)))) ∈
          (kmGRun L Af (namesEX CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl (.inl A)))))) := by
  rw [quot_entails_iff hq, renD_nil hs]
  exact km_sri_abox_run_entails hL hAf hcov hneg htr henc hmir hsubT hinv (atomic_ren hab)
    hirr htrans A B

end EndToEnd

/-! ## Non-vacuity -/

/-- `SameIndividual(a, b)` with `A(a)`, `A ⊑ ⊥`-free TBox: the map `b ↦ a`
is a quotient map, and with `DifferentIndividuals(a, b)` added the
renamed pair `(a, a)` makes the ontology inconsistent. -/
theorem nv_quot : QuotOK (fun _ : Bool => false) [(false, true, true)] ∧
    ¬ SGConsistentA ([] : List (Axiom Unit Unit)) [] ⟨[], []⟩ (⟨[], []⟩ : ABox Unit Unit Bool)
      [(false, true, true), (false, true, false)] := by
  refine ⟨⟨fun t ht _ => rfl, fun x => ?_⟩, fun ⟨D, I, ind, hI⟩ => ?_⟩
  · cases x
    · exact .refl
    · exact .single (Or.inr (by simp))
  · exact (hI.2.2.2 (false, true, false) (by simp)).2 rfl ((hI.2.2.2 (false, true, true) (by simp)).1 rfl)

end ContextCalculus.CBAlg.SameInd
