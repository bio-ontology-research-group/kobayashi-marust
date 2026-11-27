import ContextCalculus.OWLFrontend.GeneralSelfReference
import ContextCalculus.OWLFrontend.StrongGeneralReference
import ContextCalculus.SROIQ.StrongRoleSelf

/-!
# General nominal and Self OWL procedure using automatic finite role automata

Source strong-order compilation, counting/Self simplicity, encoded loop-role
conditions, and datatype guards are checked before any answer. The general
loop-free model solver enforces the required encoded diagonal restrictions.
No externally supplied role automaton or raw-stack closure premise is used.
-/
namespace ContextCalculus.OWLFrontend
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes SHIQD SHOIQ

abbrev strongChC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.StrongRoleCompiler.Numeric.encChainDN (dosnC T L E)

abbrev strongScC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.StrongRoleCompiler.Numeric.liftSC (dosnC T L E) SC

abbrev strongLamC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Proc.lamOf (SRIQD.objPart (SRIQN.dbase (strongChC T L E))) (strongScC T L E SC)

abbrev strongIrrC (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SROIQ.Proc.irrOf (SRIQD.objPart (SRIQN.dbase (strongChC T L E))) (strongScC T L E SC)

abbrev strongEncS (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) :=
  SRIQN.encSelfD (strongChC T L E) (strongScC T L E SC)
    (strongLamC T L E SC) (strongIrrC T L E SC)

def sroiqStrongSelfOK (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Bool :=
  SROIQ.StrongRoleCompiler.admittedB (objC T L E) && SROIQ.Ranked.countingSimpleB (objC T L E) &&
    SROIQ.Proc.selfSimpleB (objC T L E) SC &&
    SROIQ.Proc.lamOKB (SRIQD.objPart (SRIQN.dbase (strongChC T L E))) (strongScC T L E SC)
      (strongLamC T L E SC) (strongIrrC T L E SC) &&
    (List.finRange T.tab.length).all fun p => drSupported (spec T.tab p)

def sroiqStrongSelfBound (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))) : Nat :=
  SRIQD.dbnd (SRIQN.dbase (strongEncS T L E SC)) *
    (SRIQD.allG (allFrees (spec T.tab)).length).length

def sroiqStrongSelfParts (T : SRIQDKBTranslation) (L : List IRI)
    (E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount)))
    (hint : Option RawHint) : Bool :=
  let sp := spec T.tab
  let as := allBases sp
  let cs := cellsOf as
  SRIQN.consistentPartsLoopFreeGeneralN (strongEncS T L E SC) cs (cellSize as)
    (SRIQD.splitCell cs (cellSize as) (sroiqStrongSelfBound T L E SC) (owlE sp))
    (owlE sp) (strongLamC T L E SC) (hint.bind fun h => h.toHintN _ _)

theorem sroiqStrongSelfParts_iff (pat : String → String → Prop)
    {T : SRIQDKBTranslation} {L : List IRI}
    {E : List (SRIQ.Clause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    {SC : List (SRIQN.SClause (Fin T.obj.conceptCount) (Fin T.obj.roleCount))}
    (hok : sroiqStrongSelfOK T L E SC = true) (hint : Option RawHint) :
    sroiqStrongSelfParts T L E SC hint = true ↔
      SRIQN.ConsistentDS (owlTheory pat (spec T.tab)) (dosnC T L E) SC := by
  simp only [sroiqStrongSelfOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hr, hs⟩, h2⟩, h3⟩, h6⟩ := hok
  have hc : SROIQ.StrongRoleCompiler.Numeric.CondCD (dosnC T L E) :=
    ⟨hr, (SROIQ.Ranked.countingSimpleB_iff _).1 hs⟩
  have hsup : ∀ p, drSupported (spec T.tab p) = true := fun p =>
    List.all_eq_true.1 h6 p (List.mem_finRange p)
  have heq : owlTheory pat (spec T.tab) = SRIQD.cellTheory
      (cellOf (allBases (spec T.tab))) (owlE (spec T.tab)) := by
    funext V atom
    exact propext (owlTheory_iff pat hsup V atom)
  have hA1 : SRIQ.IsALCHIQ (SRIQD.objPart (SRIQN.dbase (strongChC T L E))) := by
    unfold strongChC
    rw [SROIQ.StrongRoleCompiler.Numeric.dbase_encChainDN, SROIQ.StrongRoleCompiler.Numeric.objPart_encChainQD]
    exact SROIQ.StrongRoleCompiler.Numeric.encChain_isALCHIQ _
  rw [heq, SROIQ.StrongRoleCompiler.Numeric.consistentDS_encChainDN hc (selfSimple_of h2),
    SRIQN.consistentDS_iff_encSelf_loopFree (SROIQ.Proc.lamOK_of_lamOKB h3) hA1]
  exact SRIQN.consistentPartsLoopFreeGeneralN_iff (cellSpec _)
    (le_refl (sroiqStrongSelfBound T L E SC))
    SRIQD.splitCell_ok.1 SRIQD.splitCell_ok.2
    (SRIQN.isALCHIQ_encSelfD hA1) (le_refl _) _ _

/-- The route on a rewritten ontology `O` with pairs `P`. -/
def owlStrongSelfCoreOn (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) : Option Bool :=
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
            if sroiqStrongSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) then
              some (sroiqStrongSelfParts T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) hint)
            else none
  else none

theorem owlStrongSelfCoreOn_sound (pat : String → String → Prop) {O : Ontology} {P : List (IRI × ObjProp)}
    {hint : Option RawHint} {v : Bool} (h : owlStrongSelfCoreOn O P hint = some v) :
    v = true ↔ ∃ (Dom : Type) (_ : Nonempty Dom) (I : Interp (owl2MapP pat) Dom),
      OWL.Model O I ∧ PairsHold P I := by
  unfold owlStrongSelfCoreOn at h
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
          rw [sroiqStrongSelfParts_iff pat hok, ← sroiqH_consistent pat hO hT hE hS hP]

/-- The checks of the route on the translation. -/
def StrongSelfChecks (O : Ontology) (P : List (IRI × ObjProp)) : Prop :=
  ∀ T, translateSHOIQD (roleOff (selfOff O)) (pairNames P) = some T →
    ∃ E, roleCls T (selfOff O) = some E ∧ ∃ SC, selfCls T O = some SC ∧
      ∃ PC, pairCls T P = some PC ∧
        sroiqStrongSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC) = true

theorem owlStrongSelfCoreOn_isSome_iff (O : Ontology) (P : List (IRI × ObjProp)) (hint : Option RawHint) :
    (owlStrongSelfCoreOn O P hint).isSome = true ↔
      (O.isSROIQDSKB) = true ∧ StrongSelfChecks O P := by
  constructor
  · intro h
    unfold owlStrongSelfCoreOn at h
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
    unfold owlStrongSelfCoreOn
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
def owlStrongSelfCore (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlStrongSelfCoreOn (hsOff O) (selfPairs O) hint

theorem owlStrongSelfCore_noKey {O : Ontology} {hint : Option RawHint}
    (h : (owlStrongSelfCore O hint).isSome = true) : O.noKey = true :=
  noKey_hsOff (noKey_of_isSROIQDSKB_O ((owlStrongSelfCoreOn_isSome_iff _ _ hint).1 h).1)

theorem owlStrongSelfCore_sound (pat : String → String → Prop) {O : Ontology} {hint : Option RawHint}
    {v : Bool} (h : owlStrongSelfCore O hint = some v) : v = true ↔ ConsistentAt (owl2MapP pat) O := by
  rw [consistentAt_hsOff (owlStrongSelfCore_noKey (by rw [h]; rfl))]
  exact owlStrongSelfCoreOn_sound pat h

theorem owlStrongSelfCore_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlStrongSelfCore O hint).isSome = true ↔
      (hsOff O).isSROIQDSKB = true ∧ StrongSelfChecks (hsOff O) (selfPairs O) :=
  owlStrongSelfCoreOn_isSome_iff _ _ hint


def owlStrongSelfConsistent (O : Ontology) (hint : Option RawHint) : Option Bool :=
  owlStrongSelfCore (generalNominalPrep O) hint

def StrongSelfAdmitted (O : Ontology) : Prop :=
  (hsOff (generalNominalPrep O)).isSROIQDSKB = true ∧
    StrongSelfChecks (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem owlStrongSelfConsistent_sound (pat : String → String → Prop) {O : Ontology}
    {hint : Option RawHint} {v : Bool} (h : owlStrongSelfConsistent O hint = some v) :
    v = true ↔ ConsistentAt (owl2MapP pat) O := by
  unfold owlStrongSelfConsistent generalNominalPrep at h
  have hk : (duOff O).noKey = true := noKey_of_anonOffK (W := [])
    (owlStrongSelfCore_noKey (hint := hint) (by rw [h]; rfl))
  rw [owlStrongSelfCore_sound pat h, consistentAt_anonOff hk, consistentAt_duOff]

theorem owlStrongSelfConsistent_isSome_iff (O : Ontology) (hint : Option RawHint) :
    (owlStrongSelfConsistent O hint).isSome = true ↔ StrongSelfAdmitted O :=
  owlStrongSelfCore_isSome_iff _ hint

/-- Inspect all source and encoding guards without running core search. -/
def strongSelfCoreOnAdmittedB (O : Ontology) (P : List (IRI × ObjProp)) : Bool :=
  if O.isSROIQDSKB then
    match translateSHOIQD (roleOff (selfOff O)) (pairNames P) with
    | none => false
    | some T => match roleCls T (selfOff O) with
      | none => false
      | some E => match selfCls T O with
        | none => false
        | some SC => match pairCls T P with
          | none => false
          | some PC => sroiqStrongSelfOK T (nomNames (roleOff (selfOff O)) (pairNames P)) E (SC ++ PC)
  else false

theorem strongSelfCoreOnAdmittedB_eq (O : Ontology) (P : List (IRI × ObjProp))
    (hint : Option RawHint) :
    strongSelfCoreOnAdmittedB O P = (owlStrongSelfCoreOn O P hint).isSome := by
  unfold strongSelfCoreOnAdmittedB owlStrongSelfCoreOn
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

def strongSelfAdmittedB (O : Ontology) : Bool :=
  strongSelfCoreOnAdmittedB (hsOff (generalNominalPrep O)) (selfPairs (generalNominalPrep O))

theorem strongSelfAdmittedB_iff (O : Ontology) :
    strongSelfAdmittedB O = true ↔ StrongSelfAdmitted O := by
  rw [strongSelfAdmittedB, strongSelfCoreOnAdmittedB_eq _ _ none]
  exact owlStrongSelfConsistent_isSome_iff O none

end ContextCalculus.OWLFrontend

#print axioms ContextCalculus.OWLFrontend.sroiqStrongSelfParts_iff
#print axioms ContextCalculus.OWLFrontend.owlStrongSelfConsistent_sound
#print axioms ContextCalculus.OWLFrontend.owlStrongSelfConsistent_isSome_iff

#print axioms ContextCalculus.OWLFrontend.strongSelfAdmittedB_iff
