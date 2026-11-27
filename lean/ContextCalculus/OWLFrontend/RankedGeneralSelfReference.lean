import ContextCalculus.OWLFrontend.GeneralSelfReference
import ContextCalculus.OWLFrontend.RankedGeneralReference

/-!
# General nominal Self reference with uncapped ranked role listings

Rank synthesis replaces arbitrary state/round exploration cutoffs on the
explicitly rankable domain. Source shape, regularity, counting/Self role
simplicity, encoded loop-role admission and datatype guards remain checked.
Selected encoded diagonal roles are excluded by the general loop-free solver.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

abbrev rankedChC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Ranked.encodeDN (dosnC T L E)

abbrev rankedScC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Ranked.liftSelf (dosnC T L E) SC

abbrev rankedLamC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Proc.lamOf (SRIQD.objPart (SRIQN.dbase (rankedChC T L E))) (rankedScC T L E SC)

abbrev rankedIrrC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Proc.irrOf (SRIQD.objPart (SRIQN.dbase (rankedChC T L E))) (rankedScC T L E SC)

abbrev rankedEncS (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SRIQN.encSelfD (rankedChC T L E) (rankedScC T L E SC)
    (rankedLamC T L E SC) (rankedIrrC T L E SC)

def sroiqRankedSelfOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.Proc.regularB (objC T L E) && SROIQ.Ranked.admittedB (objC T L E) &&
    SROIQ.Proc.selfSimpleB (objC T L E) SC &&
    SROIQ.Proc.lamOKB (SRIQD.objPart (SRIQN.dbase (rankedChC T L E))) (rankedScC T L E SC)
      (rankedLamC T L E SC) (rankedIrrC T L E SC) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

def sroiqRankedSelfBound (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Nat :=
  SRIQD.dbnd (SRIQN.dbase (rankedEncS T L E SC)) *
    (SRIQD.allG (allFrees (spec T.tab)).length).length

def sroiqRankedSelfParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsLoopFreeGeneralN (rankedEncS T L E SC) cs (cellSize as)
    (SRIQD.splitCell cs (cellSize as) (sroiqRankedSelfBound T L E SC) (owlE sp))
    (owlE sp) (rankedLamC T L E SC) (hint.bind fun h => h.toHintN _ _)

theorem sroiqRankedSelfParts_iff (pat : String → String → Prop)
    {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    {SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqRankedSelfOK T L E SC = true) (hint : Option RawHint) :
    sroiqRankedSelfParts T L E SC hint = true ↔
      SRIQN.ConsistentDS (owlTheory pat (spec T.tab)) (dosnC T L E) SC := by
  simp only [sroiqRankedSelfOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h6⟩ := hok
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h6 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  have hA1 : SRIQ.IsALCHIQ (SRIQD.objPart (SRIQN.dbase (rankedChC T L E))) := by
    unfold rankedChC SROIQ.Ranked.encodeDN
    rw [SROIQ.Proc.WithListing.dbase_encChainDN, SROIQ.Proc.WithListing.objPart_encChainQD]
    exact SROIQ.Proc.WithListing.encChain_isALCHIQ _
  rw [heq, SROIQ.Ranked.encodeDN_self_consistent h1 (selfSimple_of h2),
    SRIQN.consistentDS_iff_encSelf_loopFree (SROIQ.Proc.lamOK_of_lamOKB h3) hA1]
  exact SRIQN.consistentPartsLoopFreeGeneralN_iff (cellSpec _)
    (le_refl (sroiqRankedSelfBound T L E SC))
    SRIQD.splitCell_ok.1 SRIQD.splitCell_ok.2
    (SRIQN.isALCHIQ_encSelfD hA1) (le_refl _) _ _

/-- The route on a rewritten ontology `O` with pairs `P`. -/
def owlRankedSelfCoreOn (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) : Option Bool :=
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
            if sroiqRankedSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) then
              some (sroiqRankedSelfParts T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) hint)
            else none
  else none

theorem owlRankedSelfCoreOn_sound (pat : String → String → Prop) {O : Ontology} {P : List (IRI × ObjProp)}
    {hint : Option RawHint} {v : Bool} (h : owlRankedSelfCoreOn O P hint = some v) :
    v = true ↔ ∃ (Dom : Type) (_ : Nonempty Dom) (I : Interp (owl2MapP pat) Dom),
      OWL.Model O I ∧ PairsHold P I := by
  unfold owlRankedSelfCoreOn at h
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
          rw [sroiqRankedSelfParts_iff pat hok, ← sroiqH_consistent pat hO hT hE hS hP]

/-- The checks of the route on the translation. -/
def RankedSelfChecks (O : Ontology) (P : List (IRI × ObjProp)) : Prop :=
  ∀ T, translateSHOIQD (roleOff (selfOff O)) (pairNames P) = some T →
    ∃ E, roleCls T (selfOff O) = some E ∧ ∃ SC, selfCls T O = some SC ∧
      ∃ PC, pairCls T P = some PC ∧
        sroiqRankedSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) = true

theorem owlRankedSelfCoreOn_isSome_iff (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) :
    (owlRankedSelfCoreOn O P hint).isSome = true ↔
      (O.isSROIQDSKB) = true ∧ RankedSelfChecks O P := by
  constructor
  · intro h
    unfold owlRankedSelfCoreOn at h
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
    unfold owlRankedSelfCoreOn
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
def owlRankedSelfCore (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlRankedSelfCoreOn (hsOff O) (selfPairs O) hint

theorem owlRankedSelfCore_noKey {O : Ontology} {hint : Option RawHint}
    (h : (owlRankedSelfCore O hint).isSome = true) : O.noKey = true :=
  noKey_hsOff (noKey_of_isSROIQDSKB_O ((owlRankedSelfCoreOn_isSome_iff _ _ hint).1 h).1)

theorem owlRankedSelfCore_sound (pat : String → String → Prop) {O : Ontology} {hint : Option RawHint}
    {v : Bool} (h : owlRankedSelfCore O hint = some v) : v = true ↔ ConsistentAt (owl2MapP pat) O := by
  rw [consistentAt_hsOff (owlRankedSelfCore_noKey (by rw [h]; rfl))]
  exact owlRankedSelfCoreOn_sound pat h

theorem owlRankedSelfCore_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlRankedSelfCore O hint).isSome = true ↔
      (hsOff O).isSROIQDSKB = true ∧ RankedSelfChecks (hsOff O) (selfPairs O) :=
  owlRankedSelfCoreOn_isSome_iff _ _ hint


def owlRankedSelfConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlRankedSelfCore (generalNominalPrep O) hint

def RankedSelfAdmitted (O : Ontology) : Prop :=
  (hsOff (generalNominalPrep O)).isSROIQDSKB = true ∧
    RankedSelfChecks (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem owlRankedSelfConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlRankedSelfConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlRankedSelfConsistent generalNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOffK (W := [])
    (owlRankedSelfCore_noKey (hint := hint) (by rw [h]; rfl))
  rw [owlRankedSelfCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlRankedSelfConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlRankedSelfConsistent O hint).isSome = true ↔ RankedSelfAdmitted O :=
  owlRankedSelfCore_isSome_iff _ hint

/-- Inspect all source and encoding guards without running core search. -/
def rankedSelfCoreOnAdmittedB (O : Ontology) (P : List (IRI × ObjProp)) : Bool :=
  if O.isSROIQDSKB then
    match translateSHOIQD (roleOff (selfOff O)) (pairNames P) with
    | none => false
    | some T => match roleCls T (selfOff O) with
      | none => false
      | some E => match selfCls T O with
        | none => false
        | some SC => match pairCls T P with
          | none => false
          | some PC => sroiqRankedSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC)
  else false

theorem rankedSelfCoreOnAdmittedB_eq (O : Ontology) (P : List (IRI × ObjProp))
    (hint : Option RawHint) :
    rankedSelfCoreOnAdmittedB O P = (owlRankedSelfCoreOn O P hint).isSome := by
  unfold rankedSelfCoreOnAdmittedB owlRankedSelfCoreOn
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

def rankedSelfAdmittedB (O : Ontology) : Bool :=
  rankedSelfCoreOnAdmittedB (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem rankedSelfAdmittedB_iff (O : Ontology) :
    rankedSelfAdmittedB O = true ↔ RankedSelfAdmitted O := by
  rw [rankedSelfAdmittedB, rankedSelfCoreOnAdmittedB_eq _ _ none]
  exact owlRankedSelfConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqRankedSelfParts_iff
#print axioms ContextCalculus.OWLFrontend.owlRankedSelfConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlRankedSelfConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.rankedSelfAdmittedB_iff
