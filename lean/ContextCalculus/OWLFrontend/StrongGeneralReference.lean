import ContextCalculus.OWLFrontend.SROIQGeneralReference
import ContextCalculus.SROIQ.RankedNominalChain
import ContextCalculus.SROIQ.StrongRoleNominal

/-!
# General nominal OWL procedure with automatically compiled role DFAs

The source guard checks strong-order synthesis after role equivalence
normalization, source simple counting roles, and supported datatype atoms.
The compiler produces its finite automata internally; no state list, fuel,
or model certificate is required for completeness on this admitted domain.
Legacy and ranked routes are untouched. This is not completeness for the
historical overpermissive Regular predicate.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

abbrev strongEncC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.StrongRoleCompiler.Numeric.encChainDN (dosnC T L E)

def sroiqStrongBound (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Nat :=
  SRIQD.dbnd (SRIQN.dbase (SRIQN.Proc.encTransDN (strongEncC T L E))) *
    (SRIQD.allG (allFrees (spec T.tab)).length).length

/-- Automatic strong role compilation, source counting simplicity, and data support. -/
def sroiqStrongOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.StrongRoleCompiler.admittedB (objC T L E) && SROIQ.Ranked.countingSimpleB (objC T L E) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

/-- Some part of the data theory accepts the encoded ontology. -/
def sroiqStrongParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsGeneralN (strongEncC T L E) cs (cellSize as)
    (ContextCalculus.SRIQD.splitCell cs (cellSize as) (sroiqStrongBound T L E) (owlE sp)) (owlE sp)
    (hint.bind fun h => h.toHintN _ _)

theorem sroiqStrongParts_iff (pat : String → String → Prop) {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqStrongOK T L E = true) (hint : Option RawHint) :
    sroiqStrongParts T L E hint = true ↔
      SRIQN.ConsistentDN (owlTheory pat (spec T.tab)) (dosnC T L E) := by
  simp only [sroiqStrongOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hr, hs⟩, h3⟩ := hok
  have hc : SROIQ.StrongRoleCompiler.Numeric.CondCD (dosnC T L E) :=
    ⟨hr, (SROIQ.Ranked.countingSimpleB_iff _).1 hs⟩
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h3 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = ContextCalculus.SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  rw [heq, SROIQ.StrongRoleCompiler.Numeric.consistentDN_encChainDN hc]
  exact SRIQN.consistentPartsGeneralN_iff (cellSpec _) (le_refl (sroiqStrongBound T L E))
    ContextCalculus.SRIQD.splitCell_ok.1 ContextCalculus.SRIQD.splitCell_ok.2
    (SROIQ.StrongRoleCompiler.Numeric.isSHIQD_encChainDN _) (le_refl _) _

/-! ## The route -/

/-- **Consistency with general nominals at the admitted chain boundary** at the OWL 2
datatype map. -/
def owlStrongNominalCore (O : OWL.Ontology) (hint : Option RawHint) : Option Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => none
    | some T =>
      match roleCls T O with
      | none => none
      | some E =>
        if sroiqStrongOK T (nomNames (roleOff O) []) E then
          some (sroiqStrongParts T (nomNames (roleOff O) []) E hint)
        else none
  else none

/-- **Soundness.** Every answer is consistency at `owl2MapP pat`, for every
reading of `xsd:pattern` and every hint. -/
theorem owlStrongNominalCore_sound (pat : String → String → Prop) {O : OWL.Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlStrongNominalCore O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlStrongNominalCore at h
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
      rw [sroiqStrongParts_iff pat hok, ← sroiq_consistent pat hO hT hE]

/-- The checks of the route on the translation. -/
def StrongNominalChecks (O : OWL.Ontology) : Prop :=
  ∀ T, translateSHOIQD (roleOff O) [] = some T →
    ∃ E, roleCls T O = some E ∧ sroiqStrongOK T (nomNames (roleOff O) []) E = true

/-- **Completeness.** The route answers exactly on the SROIQ(D)
knowledge-base part with the checks passed, for every hint. -/
theorem owlStrongNominalCore_isSome_iff (O : OWL.Ontology) (hint : Option RawHint) :
    (owlStrongNominalCore O hint).isSome = true ↔ O.isSROIQDKB = true ∧ StrongNominalChecks O := by
  constructor
  · intro h
    unfold owlStrongNominalCore at h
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
    unfold owlStrongNominalCore
    rw [if_pos hO, hT]
    dsimp only
    rw [hE]
    dsimp only
    rw [if_pos hok]
    rfl



/-- Disjoint unions and typed anonymous individuals use existing proved
source transformations; the solver always receives the transformed source. -/
def strongNominalPrep (O : Ontology) : Ontology := anonOff [] (duOff O)

/-- Explicit admission boundary. Role-language closure and supported
literal/datatype cells remain checked; no nominal C2a condition remains. -/
def StrongNominalAdmitted (O : Ontology) : Prop :=
  (strongNominalPrep O).isSROIQDKB = true ∧ StrongNominalChecks (strongNominalPrep O)

def owlStrongNominalConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlStrongNominalCore (strongNominalPrep O) hint

theorem owlStrongNominalConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlStrongNominalConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlStrongNominalConsistent strongNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOff (W := [])
    ((owlStrongNominalCore_isSome_iff _ hint).1 (by rw [h]; rfl)).1
  rw [owlStrongNominalCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlStrongNominalConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlStrongNominalConsistent O hint).isSome = true ↔ StrongNominalAdmitted O :=
  owlStrongNominalCore_isSome_iff _ hint

/-- Admission checks without running the exhaustive solver. -/
def strongNominalCoreAdmittedB (O : Ontology) : Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => false
    | some T => match roleCls T O with
      | none => false
      | some E => sroiqStrongOK T (nomNames (roleOff O) []) E
  else false

theorem strongNominalCoreAdmittedB_eq (O : Ontology) (hint : Option RawHint) :
    strongNominalCoreAdmittedB O = (owlStrongNominalCore O hint).isSome := by
  unfold strongNominalCoreAdmittedB owlStrongNominalCore
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> simp_all
  · rfl

def strongNominalAdmittedB (O : Ontology) : Bool :=
  strongNominalCoreAdmittedB (strongNominalPrep O)

theorem strongNominalAdmittedB_iff (O : Ontology) :
    strongNominalAdmittedB O = true ↔ StrongNominalAdmitted O := by
  rw [strongNominalAdmittedB, strongNominalCoreAdmittedB_eq _ none]
  exact owlStrongNominalConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqStrongParts_iff
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalCore_sound
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalCore_isSome_iff
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlStrongNominalConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.strongNominalAdmittedB_iff
