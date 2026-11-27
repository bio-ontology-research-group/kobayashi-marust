import ContextCalculus.OWLFrontend.SROIQDC2aReference
import ContextCalculus.OWLFrontend.SROIQAnon
import ContextCalculus.OWLFrontend.DisjointUnion
import ContextCalculus.SRIQN.GeneralDataParts
import ContextCalculus.SRIQN.ProjectedDataRuntime

/-!
General nominal OWL reference consistency. This removes the C2a solver
restriction while retaining explicit datatype support, simple counting
roles, regularity screening, and closed role-language exploration. It
makes no claim that the role guards admit every regular hierarchy.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

/-- **The checks**: regularity, the conditions of chain elimination, and supported data atoms. No C2a check is used. -/
def sroiqGeneralOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.Proc.regularB (objC T L E) && SROIQ.Proc.condB (objC T L E) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

/-- Some part of the data theory accepts the encoded ontology. -/
def sroiqGeneralParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsGeneralN (encC T L E) cs (cellSize as)
    (ContextCalculus.SRIQD.splitCell cs (cellSize as) (sroiqBound T L E) (owlE sp)) (owlE sp)
    (hint.bind fun h => h.toHintN _ _)

theorem sroiqGeneralParts_iff (pat : String → String → Prop) {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqGeneralOK T L E = true) (hint : Option RawHint) :
    sroiqGeneralParts T L E hint = true ↔
      SRIQN.ConsistentDN (owlTheory pat (spec T.tab)) (dosnC T L E) := by
  simp only [sroiqGeneralOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, h1⟩, h3⟩ := hok
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h3 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = ContextCalculus.SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  rw [heq, SROIQ.Proc.consistentDN_encChainDN (SROIQ.Proc.condC_of_condB h1)]
  exact SRIQN.consistentPartsGeneralN_iff (cellSpec _) (le_refl (sroiqBound T L E))
    ContextCalculus.SRIQD.splitCell_ok.1 ContextCalculus.SRIQD.splitCell_ok.2
    (SROIQ.Proc.isSHIQD_encChainDN _) (le_refl _) _

/-! ## The route -/

/-- **Consistency with general nominals at the admitted chain boundary** at the OWL 2
datatype map. -/
def owlGeneralNominalCore (O : OWL.Ontology) (hint : Option RawHint) : Option Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => none
    | some T =>
      match roleCls T O with
      | none => none
      | some E =>
        if sroiqGeneralOK T (nomNames (roleOff O) []) E then
          some (sroiqGeneralParts T (nomNames (roleOff O) []) E hint)
        else none
  else none

/-- **Soundness.** Every answer is consistency at `owl2MapP pat`, for every
reading of `xsd:pattern` and every hint. -/
theorem owlGeneralNominalCore_sound (pat : String → String → Prop) {O : OWL.Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlGeneralNominalCore O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlGeneralNominalCore at h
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
      rw [sroiqGeneralParts_iff pat hok, ← sroiq_consistent pat hO hT hE]

/-- The checks of the route on the translation. -/
def GeneralNominalChecks (O : OWL.Ontology) : Prop :=
  ∀ T, translateSHOIQD (roleOff O) [] = some T →
    ∃ E, roleCls T O = some E ∧ sroiqGeneralOK T (nomNames (roleOff O) []) E = true

/-- **Completeness.** The route answers exactly on the SROIQ(D)
knowledge-base part with the checks passed, for every hint. -/
theorem owlGeneralNominalCore_isSome_iff (O : OWL.Ontology) (hint : Option RawHint) :
    (owlGeneralNominalCore O hint).isSome = true ↔ O.isSROIQDKB = true ∧ GeneralNominalChecks O := by
  constructor
  · intro h
    unfold owlGeneralNominalCore at h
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
    unfold owlGeneralNominalCore
    rw [if_pos hO, hT]
    dsimp only
    rw [hE]
    dsimp only
    rw [if_pos hok]
    rfl



/-- Disjoint unions and typed anonymous individuals use existing proved
source transformations; the solver always receives the transformed source. -/
def generalNominalPrep (O : Ontology) : Ontology := anonOff [] (duOff O)

/-- Explicit admission boundary. Role-language closure and supported
literal/datatype cells remain checked; no nominal C2a condition remains. -/
def GeneralNominalAdmitted (O : Ontology) : Prop :=
  (generalNominalPrep O).isSROIQDKB = true ∧ GeneralNominalChecks (generalNominalPrep O)

def owlGeneralNominalConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlGeneralNominalCore (generalNominalPrep O) hint

theorem owlGeneralNominalConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlGeneralNominalConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlGeneralNominalConsistent generalNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOff (W := [])
    ((owlGeneralNominalCore_isSome_iff _ hint).1 (by rw [h]; rfl)).1
  rw [owlGeneralNominalCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlGeneralNominalConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlGeneralNominalConsistent O hint).isSome = true ↔ GeneralNominalAdmitted O :=
  owlGeneralNominalCore_isSome_iff _ hint

/-- Admission checks without running the exhaustive solver. -/
def generalNominalCoreAdmittedB (O : Ontology) : Bool :=
  if O.isSROIQDKB then
    match translateSHOIQD (roleOff O) [] with
    | none => false
    | some T => match roleCls T O with
      | none => false
      | some E => sroiqGeneralOK T (nomNames (roleOff O) []) E
  else false

theorem generalNominalCoreAdmittedB_eq (O : Ontology) (hint : Option RawHint) :
    generalNominalCoreAdmittedB O = (owlGeneralNominalCore O hint).isSome := by
  unfold generalNominalCoreAdmittedB owlGeneralNominalCore
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> simp_all
  · rfl

def generalNominalAdmittedB (O : Ontology) : Bool :=
  generalNominalCoreAdmittedB (generalNominalPrep O)

theorem generalNominalAdmittedB_iff (O : Ontology) :
    generalNominalAdmittedB O = true ↔ GeneralNominalAdmitted O := by
  rw [generalNominalAdmittedB, generalNominalCoreAdmittedB_eq _ none]
  exact owlGeneralNominalConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqGeneralParts_iff
#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalCore_sound
#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalCore_isSome_iff
#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlGeneralNominalConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.generalNominalAdmittedB_iff
