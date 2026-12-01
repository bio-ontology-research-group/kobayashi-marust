import ContextCalculus.CBAlg.AtLeastGround
import ContextCalculus.CBAlg.NomNeg

/-!
# At-least restrictions with an ABox and nominals of negative polarity
(`docs/CB-ALGORITHM-PROOF.md` section 4.52)

`AtLeastGround` covers at-least restrictions with an ABox but no nominals:
KM writes a nominal `{o}` as the class name `__nom__o` with DL7
`→ __nom__o(o)` and DL8 `__nom__o(x) → x ≈ o`, and DL8 is a head equation,
so the inequation pass (`engine/src/ineqdrop.rs`) declined. When every
nominal occurs only negatively (`NomNeg`: on a left-hand side, under a
negation, `∃r.{o} ⊑ A`), DL8 can be left out: a model of the rest becomes a
model with `__nom__o = {o}` by shrinking every nominal name to its
individual. Here the same holds with at-least restrictions `A ⊑ ≥ n r.C`
whose `A` has no negated nominal name and whose `C` has no positive one
(`AtlNeg`), so the theorems of `AtLeastGround` apply to KM's clauses without
DL8, with DL7 as class assertions (`abN`).

* **`atlN_consistent_iff`**, **`atlN_entails_iff`**: the nominal semantics
  (`NomOK`) of an ontology of ALCHI axioms, at-least restrictions and an
  ABox, with nominals only negatively, has the consistency and the
  subsumptions (between non-nominal names) of the same ontology without
  the nominal semantics, with the DL7 assertions.
* **`km_atlN_run_consistent`**, **`km_atlN_run_entails`**: these are read off
  one run of the engine's ground context on `dropNe (trQA …)` of that
  ontology (KM's clauses without DL8 and without the inequation clauses).
-/

namespace ContextCalculus.CBAlg.AtLeastNomNeg

open ContextCalculus.PropRes ContextCalculus.CBAlg FrontRIA Front FrontQ FrontCard EqGlobal FrontSRIQ FrontQG
  FrontABox AboxSep Ground GroundSRI FrontSRIQG NomNeg AtLeastGround

set_option linter.unusedSectionVars false

variable {CN RN Ind : Type} [DecidableEq CN] [DecidableEq RN] [DecidableEq Ind]
variable (nom : Ind → CN) (S : List Ind)

/-- No negated occurrence of a name in `P` (NNF). -/
def NoNeg (P : CN → Prop) : Concept CN RN → Prop
  | .top => True
  | .bot => True
  | .atom _ => True
  | .natom A => ¬ P A
  | .and C E => NoNeg P C ∧ NoNeg P E
  | .or C E => NoNeg P C ∧ NoNeg P E
  | .ex _ C => NoNeg P C
  | .all _ C => NoNeg P C

/-- An at-least restriction `A ⊑ ≥ n r.C` whose nominal names occur only
negatively: none negated in `A`, none positive in `C`. -/
def AtlNeg (P : CN → Prop) : CAxG CN RN → Prop
  | .atLeast _ A _ C => NoNeg P A ∧ NoPos P C
  | _ => False

/-- The ABox with the DL7 assertions `__nom__o(o)`. -/
def abN (Ab : ABox CN RN Ind) : ABox CN RN Ind :=
  ⟨Ab.cas ++ S.map (fun o => (.atom (nom o), o)), Ab.ras⟩

section Shrink

variable {D : Type} {P : CN → Prop}

/-- Shrinking names of `P` keeps every concept without a negated occurrence
of `P` false where it was false. -/
theorem ext_shrink_rev {I I' : DInterp CN RN D} (hr : I'.role = I.role)
    (hs : ∀ A d, I'.conc A d → I.conc A d) (he : ∀ A, ¬ P A → ∀ d, I.conc A d → I'.conc A d) :
    ∀ C : Concept CN RN, NoNeg P C → ∀ d, ext I' C d → ext I C d := by
  intro C
  induction C with
  | top => intro _ _ _; trivial
  | bot => intro _ _ h; exact h
  | atom A => intro _ d h; exact hs A d h
  | natom A => intro hp d h h'; exact h (he A hp d h')
  | and C E ih1 ih2 => intro hp d h; exact ⟨ih1 hp.1 d h.1, ih2 hp.2 d h.2⟩
  | or C E ih1 ih2 =>
    intro hp d h; rcases h with h | h
    · exact Or.inl (ih1 hp.1 d h)
    · exact Or.inr (ih2 hp.2 d h)
  | ex R C ih =>
    intro hp d h; obtain ⟨e, he', hc⟩ := h
    exact ⟨e, (evalR_congr hr R d e).1 he', ih hp e hc⟩
  | all R C ih =>
    intro hp d h e he'; exact ih hp e (h e ((evalR_congr hr R d e).2 he'))

theorem ghold_shrink {I I' : DInterp CN RN D} (hr : I'.role = I.role)
    (hs : ∀ A d, I'.conc A d → I.conc A d) (he : ∀ A, ¬ P A → ∀ d, I.conc A d → I'.conc A d)
    {ax : CAxG CN RN} (hax : AtlNeg P ax) (h : GHolds I ax) : GHolds I' ax := by
  cases ax with
  | atLeast n A r C =>
    intro d hA
    obtain ⟨s, hinj, hs'⟩ := h d (ext_shrink_rev hr hs he A hax.1 d hA)
    exact ⟨s, hinj, fun i => ⟨(evalR_congr hr r d (s i)).2 (hs' i).1,
      ext_shrink hr hs he C hax.2 (s i) (hs' i).2⟩⟩
  | atMost => exact hax.elim
  | atLeastRec => exact hax.elim
  | func => exact hax.elim

end Shrink

/-- The admitted source: nominals only negatively in the axioms, the
at-least restrictions and the class assertions. -/
def SrcAtlNeg (O : List (Axiom CN RN)) (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) : Prop :=
  (∀ ax ∈ O, AxNeg (NomName nom S) ax) ∧ (∀ ax ∈ X, AtlNeg (NomName nom S) ax) ∧
    ∀ p ∈ Ab.cas, NoPos (NomName nom S) (nnf true p.1)

/-- A model with the nominal semantics. -/
def SModelN {D : Type} (I : DInterp CN RN D) (ind : Ind → D) (O : List (Axiom CN RN))
    (X : List (CAxG CN RN)) (Ab : ABox CN RN Ind) : Prop :=
  SModelGA I ind O X ⟨[], []⟩ Ab [] ∧ NomOK nom S I ind

variable {nom S}
variable {O : List (Axiom CN RN)} {X : List (CAxG CN RN)} {Ab : ABox CN RN Ind}

theorem shrink_conc_le {D : Type} (I : DInterp CN RN D) (ind : Ind → D)
    (h7 : ∀ o ∈ S, I.conc (nom o) (ind o)) : ∀ A d, (shrink nom S I ind).conc A d → I.conc A d := by
  classical
  intro A d h
  unfold shrink at h
  simp only at h
  split at h
  · obtain ⟨o, ho, rfl, rfl⟩ := h
    exact h7 o ho
  · exact h

theorem shrink_conc_keep {D : Type} (I : DInterp CN RN D) (ind : Ind → D) :
    ∀ A, ¬ NomName nom S A → ∀ d, I.conc A d → (shrink nom S I ind).conc A d := by
  classical
  intro A hA d h
  unfold shrink
  simp only [if_neg hA]
  exact h

/-- A model of the ontology with the DL7 assertions becomes, shrunk, a model
with the nominal semantics. -/
theorem shrink_modelN (hinj : Function.Injective nom) (hsrc : SrcAtlNeg nom S O X Ab) {D : Type}
    {I : DInterp CN RN D} {ind : Ind → D} (hI : SModelGA I ind O X ⟨[], []⟩ (abN nom S Ab) []) :
    SModelN nom S (shrink nom S I ind) ind O X Ab := by
  obtain ⟨⟨⟨hO, hX⟩, -⟩, hcas, hras, -⟩ := hI
  have h7 : ∀ o ∈ S, I.conc (nom o) (ind o) := fun o ho =>
    hcas _ (List.mem_append_right _ (List.mem_map.2 ⟨o, ho, rfl⟩))
  have hr : (shrink nom S I ind).role = I.role := rfl
  have hs := shrink_conc_le I ind h7
  have he := shrink_conc_keep (nom := nom) (S := S) I ind
  refine ⟨⟨⟨⟨model_shrink hr hs he hsrc.1 hO, fun ax hax => ghold_shrink hr hs he (hsrc.2.1 ax hax)
    (hX ax hax)⟩, rmodel_nil _⟩, fun p hp => ?_, fun p hp => ?_, fun t ht => by cases ht⟩,
    shrink_nomOK hinj I ind⟩
  · have h1 := (ext_nnf I p.1 true (ind p.2)).2 (hcas p (List.mem_append_left _ hp))
    have h2 := ext_shrink hr hs he _ (hsrc.2.2 p hp) _ (by simpa using h1)
    simpa using (ext_nnf (shrink nom S I ind) p.1 true (ind p.2)).1 h2
  · have := hras p hp
    cases hp' : p.1 <;> simp_all [evalR]

/-- A model with the nominal semantics is a model with the DL7 assertions. -/
theorem modelN_abN {D : Type} {I : DInterp CN RN D} {ind : Ind → D}
    (hI : SModelN nom S I ind O X Ab) : SModelGA I ind O X ⟨[], []⟩ (abN nom S Ab) [] := by
  obtain ⟨⟨hG, hcas, hras, hid⟩, hN⟩ := hI
  refine ⟨hG, fun p hp => ?_, hras, hid⟩
  rcases List.mem_append.1 hp with h | h
  · exact hcas p h
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    exact (hN o ho (ind o)).2 rfl

/-- **Nominals of negative polarity with at-least restrictions:
consistency.** -/
theorem atlN_consistent_iff (hinj : Function.Injective nom) (hsrc : SrcAtlNeg nom S O X Ab) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O X Ab) ↔
      SGConsistentA O X ⟨[], []⟩ (abN nom S Ab) [] := by
  constructor
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, I, ind, modelN_abN hI⟩
  · rintro ⟨D, I, ind, hI⟩
    exact ⟨D, shrink nom S I ind, ind, shrink_modelN hinj hsrc hI⟩

/-- **… and subsumption between names that are not nominals.** -/
theorem atlN_entails_iff (hinj : Function.Injective nom) (hsrc : SrcAtlNeg nom S O X Ab) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O X Ab →
      ∀ d, I.conc A d → I.conc B d) ↔ SGEntailsA O X ⟨[], []⟩ (abN nom S Ab) [] A B := by
  classical
  constructor
  · intro h D I ind hI d hd
    have := h D _ ind (shrink_modelN hinj hsrc hI) d (shrink_conc_keep I ind A hA d hd)
    unfold shrink at this
    simpa [if_neg hB] using this
  · intro h D I ind hI d hd
    exact h D I ind (modelN_abN hI) d hd

/-! ## The engine's run -/

section Run

attribute [local irreducible] Ground.gsaturate Ground.grun

variable [Fintype CN] [Fintype Ind] {intro : Concept CN RN → Bool} {rs : List RN}
variable {L : List (OClause (FQ CN RN) (CSym CN RN) (RSym RN))}
  {Af : List (GA (FQ CN RN) (CSym CN RN) (RSym RN) Ind)}
  {fr : FinOf (symsF L) → ℕ} {rr : FinOf (symsRG L Af) → ℕ}
  {bwd fwd : FinOf (symsRG L Af) → Bool}
  {ordG : GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesE CN RN))) (FinOf (symsRG L Af)) Ind →
    GA (FinOf (symsF L)) (FinOf (symsCG L Af (namesE CN RN))) (FinOf (symsRG L Af)) Ind → Prop}

theorem abN_ok (hab : ABoxOK rs Ab) : ABoxOK rs (abN nom S Ab) := by
  refine ⟨fun p hp => ?_, hab.2⟩
  rcases List.mem_append.1 hp with h | h
  · exact hab.1 p h
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 h
    simp [nnf, ConOK]

/-- **At-least restrictions, an ABox and nominals of negative polarity, end to
end: consistency.** The ontology with the nominal semantics is consistent
iff the ground context of the engine's run on KM's clauses without DL8 and
without the inequation clauses, with KM's facts and DL7, lacks the empty
clause. -/
theorem km_atlN_run_consistent (hL : L = dropNe (trQA intro O rs X (abN nom S Ab)))
    (hAf : Af = trAQ (abN nom S Ab)) (hinj : Function.Injective nom) (hsrc : SrcAtlNeg nom S O X Ab)
    (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) :
    (∃ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O X Ab) ↔
      PClause.bot ∉ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).1 :=
  (atlN_consistent_iff hinj hsrc).trans
    (km_atl_abox_run_consistent hL hAf hX hcov hneg hcg hng (abN_ok hab) hirr htrans)

/-- **… subsumption.** -/
theorem km_atlN_run_entails (hL : L = dropNe (trQA intro O rs X (abN nom S Ab)))
    (hAf : Af = trAQ (abN nom S Ab)) (hinj : Function.Injective nom) (hsrc : SrcAtlNeg nom S O X Ab)
    (hX : AtLeastOnly X) (hcov : Covers O rs) (hneg : NegCover intro O)
    (hcg : ∀ ax ∈ X, CovG rs ax) (hng : ∀ ax ∈ X, NegG intro ax) (hab : ABoxOK rs Ab)
    (hirr : ∀ a, ¬ ordG a a) (htrans : ∀ a b c, ordG a b → ordG b c → ordG a c) {A B : CN}
    (hA : ¬ NomName nom S A) (hB : ¬ NomName nom S B) :
    (∀ (D : Type) (I : DInterp CN RN D) (ind : Ind → D), SModelN nom S I ind O X Ab →
      ∀ d, I.conc A d → I.conc B d) ↔
      (PClause.bot ∈ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).1 ∨
        PClause.bot ∈ (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).2
          (.inl (some (pull _ (.inl A)))) ∨
        unitC (.cx (pull _ (.inl B))) ∈
          (kmGRun L Af (namesE CN RN) fr rr bwd fwd ordG).2 (.inl (some (pull _ (.inl A))))) :=
  (atlN_entails_iff hinj hsrc hA hB).trans
    (km_atl_abox_run_entails hL hAf hX hcov hneg hcg hng (abN_ok hab) hirr htrans A B)

end Run

end ContextCalculus.CBAlg.AtLeastNomNeg
