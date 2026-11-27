import ContextCalculus.OWLFrontend.HasSelfClass
import ContextCalculus.OWLFrontend.GeneralNominalRows
import ContextCalculus.SRIQN.GeneralLoopFreeDataParts

/-! General nominal Self reference: the existing number-shift encoding
is checked with selected core diagonals forbidden, rather than assuming
that all core elements are named nominals. All independent role-language,
simple-role, loop-role, and datatype admission checks remain explicit. -/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

def sroiqGeneralSelfOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.Proc.regularB (objC T L E) && SROIQ.Proc.condB (objC T L E) &&
    SROIQ.Proc.selfSimpleB (objC T L E) SC &&
    SROIQ.Proc.lamOKB (SRIQD.objPart (SRIQN.dbase (chC T L E))) (scC T L E SC)
      (lamC T L E SC) (irrC T L E SC) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

def sroiqGeneralSelfBound (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Nat :=
  SRIQD.dbnd (SRIQN.dbase (encS T L E SC)) *
    (SRIQD.allG (allFrees (spec T.tab)).length).length

def sroiqGeneralSelfParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsLoopFreeGeneralN (encS T L E SC) cs (cellSize as)
    (SRIQD.splitCell cs (cellSize as) (sroiqGeneralSelfBound T L E SC) (owlE sp))
    (owlE sp) (lamC T L E SC) (hint.bind fun h => h.toHintN _ _)

theorem sroiqGeneralSelfParts_iff (pat : String → String → Prop)
    {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    {SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqGeneralSelfOK T L E SC = true) (hint : Option RawHint) :
    sroiqGeneralSelfParts T L E SC hint = true ↔
      SRIQN.ConsistentDS (owlTheory pat (spec T.tab)) (dosnC T L E) SC := by
  simp only [sroiqGeneralSelfOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h6⟩ := hok
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h6 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  have hA1 : SRIQ.IsALCHIQ (SRIQD.objPart (SRIQN.dbase (chC T L E))) := by
    rw [SROIQ.Proc.dbase_encChainDN, SROIQ.Proc.objPart_encChainQD]
    exact SROIQ.Proc.encChain_isALCHIQ _
  rw [heq, SROIQ.Proc.consistentDS_encChainDN (SROIQ.Proc.condC_of_condB h1) (selfSimple_of h2),
    SRIQN.consistentDS_iff_encSelf_loopFree (SROIQ.Proc.lamOK_of_lamOKB h3) hA1]
  exact SRIQN.consistentPartsLoopFreeGeneralN_iff (cellSpec _)
    (le_refl (sroiqGeneralSelfBound T L E SC))
    SRIQD.splitCell_ok.1 SRIQD.splitCell_ok.2
    (SRIQN.isALCHIQ_encSelfD hA1) (le_refl _) _ _

/-- The route on a rewritten ontology `O` with pairs `P`. -/
def owlGeneralSelfCoreOn (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) : Option Bool :=
  if O.isSROIQDSKB then
    match translateSHOIQD (roleOff (selfOff O)) (pairNames P) with
    | none => none
    | some T =>
      match roleCls T (selfOff O) with
      | none => none
      | some E =>
        match selfCls T O with
        | none => none
        | some SC =>
          match pairCls T P with
          | none => none
          | some PC =>
            if sroiqGeneralSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) then
              some (sroiqGeneralSelfParts T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) hint)
            else none
  else none

theorem owlGeneralSelfCoreOn_sound (pat : String → String → Prop) {O : Ontology} {P : List (IRI × ObjProp)}
    {hint : Option RawHint} {v : Bool} (h : owlGeneralSelfCoreOn O P hint = some v) :
    v = true ↔ ∃ (Dom : Type) (_ : Nonempty Dom) (I : Interp (owl2MapP pat) Dom),
      OWL.Model O I ∧ PairsHold P I := by
  unfold owlGeneralSelfCoreOn at h
  split_ifs at h with hO'
  have hO : O.isSROIQDSKB = true := hO'
  split at h
  · cases h
  next T hT =>
    split at h
    · cases h
    next E hE =>
      split at h
      · cases h
      next SC hS =>
        split at h
        · cases h
        next PC hP =>
          split_ifs at h with hok
          simp only [Option.some.injEq] at h
          subst h
          rw [sroiqGeneralSelfParts_iff pat hok, ← sroiqH_consistent pat hO hT hE hS hP]

/-- The checks of the route on the translation. -/
def GeneralSelfChecks (O : Ontology) (P : List (IRI × ObjProp)) : Prop :=
  ∀ T, translateSHOIQD (roleOff (selfOff O)) (pairNames P) = some T →
    ∃ E, roleCls T (selfOff O) = some E ∧ ∃ SC, selfCls T O = some SC ∧
      ∃ PC, pairCls T P = some PC ∧
        sroiqGeneralSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) = true

theorem owlGeneralSelfCoreOn_isSome_iff (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) :
    (owlGeneralSelfCoreOn O P hint).isSome = true ↔
      (O.isSROIQDSKB) = true ∧ GeneralSelfChecks O P := by
  constructor
  · intro h
    unfold owlGeneralSelfCoreOn at h
    split_ifs at h with hO
    · refine ⟨hO, fun T' hT' => ?_⟩
      split at h
      · simp at h
      next T hT =>
        rw [hT] at hT'; cases hT'
        split at h
        · simp at h
        next E hE =>
          split at h
          · simp at h
          next SC hS =>
            split at h
            · simp at h
            next PC hP =>
              split_ifs at h with hok
              · exact ⟨E, hE, SC, hS, PC, hP, hok⟩
              · simp at h
    · simp at h
  · rintro ⟨hO, hc⟩
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
      (translateSHOIQD_isSome (roleOff_isSHOIQDKB (selfOff_isSROIQDKB
        hO)) (pairNames P))
    obtain ⟨E, hE, SC, hS, PC, hP, hok⟩ := hc T hT
    unfold owlGeneralSelfCoreOn
    rw [if_pos hO, hT]
    dsimp only
    rw [hE]
    dsimp only
    rw [hS]
    dsimp only
    rw [hP]
    dsimp only
    rw [if_pos hok]
    rfl

/-- **The route with `ObjectHasSelf` in class expressions**, on an ontology
without anonymous individuals. -/
def owlGeneralSelfCore (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlGeneralSelfCoreOn (hsOff O) (selfPairs O) hint

theorem owlGeneralSelfCore_noKey {O : Ontology} {hint : Option RawHint}
    (h : (owlGeneralSelfCore O hint).isSome = true) : O.noKey = true :=
  noKey_hsOff (noKey_of_isSROIQDSKB_O ((owlGeneralSelfCoreOn_isSome_iff _ _ hint).1 h).1)

theorem owlGeneralSelfCore_sound (pat : String → String → Prop) {O : Ontology} {hint : Option RawHint}
    {v : Bool} (h : owlGeneralSelfCore O hint = some v) : v = true ↔ ConsistentAt (owl2MapP pat) O := by
  rw [consistentAt_hsOff (owlGeneralSelfCore_noKey (by rw [h]; rfl))]
  exact owlGeneralSelfCoreOn_sound pat h

theorem owlGeneralSelfCore_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlGeneralSelfCore O hint).isSome = true ↔
      (hsOff O).isSROIQDSKB = true ∧ GeneralSelfChecks (hsOff O) (selfPairs O) :=
  owlGeneralSelfCoreOn_isSome_iff _ _ hint


def owlGeneralSelfConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlGeneralSelfCore (generalNominalPrep O) hint

def GeneralSelfAdmitted (O : Ontology) : Prop :=
  (hsOff (generalNominalPrep O)).isSROIQDSKB = true ∧
    GeneralSelfChecks (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem owlGeneralSelfConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlGeneralSelfConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlGeneralSelfConsistent generalNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOffK (W := [])
    (owlGeneralSelfCore_noKey (hint := hint) (by rw [h]; rfl))
  rw [owlGeneralSelfCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlGeneralSelfConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlGeneralSelfConsistent O hint).isSome = true ↔ GeneralSelfAdmitted O :=
  owlGeneralSelfCore_isSome_iff _ hint

/-- Inspect all source and encoding guards without running core search. -/
def generalSelfCoreOnAdmittedB (O : Ontology) (P : List (IRI × ObjProp)) : Bool :=
  if O.isSROIQDSKB then
    match translateSHOIQD (roleOff (selfOff O)) (pairNames P) with
    | none => false
    | some T => match roleCls T (selfOff O) with
      | none => false
      | some E => match selfCls T O with
        | none => false
        | some SC => match pairCls T P with
          | none => false
          | some PC => sroiqGeneralSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC)
  else false

theorem generalSelfCoreOnAdmittedB_eq (O : Ontology) (P : List (IRI × ObjProp))
    (hint : Option RawHint) :
    generalSelfCoreOnAdmittedB O P = (owlGeneralSelfCoreOn O P hint).isSome := by
  unfold generalSelfCoreOnAdmittedB owlGeneralSelfCoreOn
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> simp_all
  · rfl

def generalSelfAdmittedB (O : Ontology) : Bool :=
  generalSelfCoreOnAdmittedB (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem generalSelfAdmittedB_iff (O : Ontology) :
    generalSelfAdmittedB O = true ↔ GeneralSelfAdmitted O := by
  rw [generalSelfAdmittedB, generalSelfCoreOnAdmittedB_eq _ _ none]
  exact owlGeneralSelfConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqGeneralSelfParts_iff
#print axioms ContextCalculus.OWLFrontend.owlGeneralSelfConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlGeneralSelfConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.generalSelfAdmittedB_iff
