import ContextCalculus.OWLFrontend.SROIQGeneralReference
import ContextCalculus.SROIQ.RankedNominalChain

/-!
# General nominal OWL reference with automatically ranked role listings

The finite role-state listing is generated from proved synthesized ranks,
without round or state cutoffs. Admission retains regularity screening,
simple counting roles, supported datatype atoms, and source translation
checks. This explicitly ranked domain need not contain every regular
hierarchy. Legacy reference functions are not changed.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

abbrev rankedEncC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Ranked.encodeDN (dosnC T L E)

def sroiqRankedBound (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Nat :=
  SRIQD.dbnd (SRIQN.dbase (SRIQN.Proc.encTransDN (rankedEncC T L E))) *
    (SRIQD.allG (allFrees (spec T.tab)).length).length

/-- **The checks**: regularity, the conditions of chain elimination, and supported data atoms. No C2a check is used. -/
def sroiqRankedOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.Proc.regularB (objC T L E) && SROIQ.Ranked.admittedB (objC T L E) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

/-- Some part of the data theory accepts the encoded ontology. -/
def sroiqRankedParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsGeneralN (rankedEncC T L E) cs (cellSize as)
    (ContextCalculus.SRIQD.splitCell cs (cellSize as) (sroiqRankedBound T L E) (owlE sp)) (owlE sp)
    (hint.bind fun h => h.toHintN _ _)

theorem sroiqRankedParts_iff (pat : String → String → Prop) {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqRankedOK T L E = true) (hint : Option RawHint) :
    sroiqRankedParts T L E hint = true ↔
      SRIQN.ConsistentDN (owlTheory pat (spec T.tab)) (dosnC T L E) := by
  simp only [sroiqRankedOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, h1⟩, h3⟩ := hok
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h3 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = ContextCalculus.SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  rw [heq, SROIQ.Ranked.encodeDN_consistent h1]
  exact SRIQN.consistentPartsGeneralN_iff (cellSpec _) (le_refl (sroiqRankedBound T L E))
    ContextCalculus.SRIQD.splitCell_ok.1 ContextCalculus.SRIQD.splitCell_ok.2
    (SROIQ.Ranked.encodeDN_shape _) (le_refl _) _

/-! ## The route -/

/-- **Consistency with general nominals at the admitted chain boundary** at the OWL 2
datatype map. -/
def owlRankedNominalCore (O : OWL.Ontology) (hint : Option RawHint) : Option Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => none
    | some T =>
      match roleCls T O with
      | none => none
      | some E =>
        if sroiqRankedOK T (nomNames (roleOff O) []) E then
          some (sroiqRankedParts T (nomNames (roleOff O) []) E hint)
        else none
  else none

/-- **Soundness.** Every answer is consistency at `owl2MapP pat`, for every
reading of `xsd:pattern` and every hint. -/
theorem owlRankedNominalCore_sound (pat : String → String → Prop) {O : OWL.Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlRankedNominalCore O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlRankedNominalCore at h
  split_ifs at h with hO
  split at h
  · cases h
  next T hT =>
    split at h
    · cases h
    next E hE =>
      split_ifs at h with hok
      simp only [Option.some.injEq] at h
      subst h
      rw [sroiqRankedParts_iff pat hok, ← sroiq_consistent pat hO hT hE]

/-- The checks of the route on the translation. -/
def RankedNominalChecks (O : OWL.Ontology) : Prop :=
  ∀ T, translateSHOIQD (roleOff O) [] = some T →
    ∃ E, roleCls T O = some E ∧ sroiqRankedOK T (nomNames (roleOff O) []) E = true

/-- **Completeness.** The route answers exactly on the SROIQ(D)
knowledge-base part with the checks passed, for every hint. -/
theorem owlRankedNominalCore_isSome_iff (O : OWL.Ontology) (hint : Option RawHint) :
    (owlRankedNominalCore O hint).isSome = true ↔ O.isSROIQDKB = true ∧ RankedNominalChecks O := by
  constructor
  · intro h
    unfold owlRankedNominalCore at h
    split_ifs at h with hO
    · refine ⟨hO, fun T' hT' => ?_⟩
      split at h
      · simp at h
      next T hT =>
        rw [hT] at hT'; cases hT'
        split at h
        · simp at h
        next E hE =>
          split_ifs at h with hok
          · exact ⟨E, hE, hok⟩
          · simp at h
    · simp at h
  · rintro ⟨hO, hc⟩
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
      (translateSHOIQD_isSome (roleOff_isSHOIQDKB hO) [])
    obtain ⟨E, hE, hok⟩ := hc T hT
    unfold owlRankedNominalCore
    rw [if_pos hO, hT]
    dsimp only
    rw [hE]
    dsimp only
    rw [if_pos hok]
    rfl



/-- Disjoint unions and typed anonymous individuals use existing proved
source transformations; the solver always receives the transformed source. -/
def rankedNominalPrep (O : Ontology) : Ontology := anonOff [] (duOff O)

/-- Explicit admission boundary. Role-language closure and supported
literal/datatype cells remain checked; no nominal C2a condition remains. -/
def RankedNominalAdmitted (O : Ontology) : Prop :=
  (rankedNominalPrep O).isSROIQDKB = true ∧ RankedNominalChecks (rankedNominalPrep O)

def owlRankedNominalConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlRankedNominalCore (rankedNominalPrep O) hint

theorem owlRankedNominalConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlRankedNominalConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlRankedNominalConsistent rankedNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOff (W := [])
    ((owlRankedNominalCore_isSome_iff _ hint).1 (by rw [h]; rfl)).1
  rw [owlRankedNominalCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlRankedNominalConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlRankedNominalConsistent O hint).isSome = true ↔ RankedNominalAdmitted O :=
  owlRankedNominalCore_isSome_iff _ hint

/-- Admission checks without running the exhaustive solver. -/
def rankedNominalCoreAdmittedB (O : Ontology) : Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => false
    | some T => match roleCls T O with
      | none => false
      | some E => sroiqRankedOK T (nomNames (roleOff O) []) E
  else false

theorem rankedNominalCoreAdmittedB_eq (O : Ontology) (hint : Option RawHint) :
    rankedNominalCoreAdmittedB O = (owlRankedNominalCore O hint).isSome := by
  unfold rankedNominalCoreAdmittedB owlRankedNominalCore
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> simp_all
  · rfl

def rankedNominalAdmittedB (O : Ontology) : Bool :=
  rankedNominalCoreAdmittedB (rankedNominalPrep O)

theorem rankedNominalAdmittedB_iff (O : Ontology) :
    rankedNominalAdmittedB O = true ↔ RankedNominalAdmitted O := by
  rw [rankedNominalAdmittedB, rankedNominalCoreAdmittedB_eq _ none]
  exact owlRankedNominalConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqRankedParts_iff
#print axioms ContextCalculus.OWLFrontend.owlRankedNominalCore_sound
#print axioms ContextCalculus.OWLFrontend.owlRankedNominalCore_isSome_iff
#print axioms ContextCalculus.OWLFrontend.owlRankedNominalConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlRankedNominalConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.rankedNominalAdmittedB_iff
