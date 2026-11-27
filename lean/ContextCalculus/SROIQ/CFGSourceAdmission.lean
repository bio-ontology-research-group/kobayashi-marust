import ContextCalculus.SROIQ.CFGOWLSource
import ContextCalculus.SROIQ.CFGGrammarPair
import ContextCalculus.OWLFrontend.SROIQDNom

/-! The effective source reduction belongs to the actual source syntax
fragment. Regularity is separately proved on its exact normalized counterpart;
this is not a theorem that a bounded runtime route publishes an answer. -/
namespace ContextCalculus.SROIQ.CFG.Source
variable {n m : Nat}

@[simp] theorem prop_basic (R : SRI.RoleT (Fin m)) : (prop R).isBasic = true := by
  cases R <;> rfl

theorem conjunction_allowed (xs : List (Fin n)) : (conjunction xs).isALCOIQD = true := by
  cases xs with
  | nil => simp [conjunction,disjunction,OWL.ClassExpr.isALCOIQD]
  | cons x xs =>
    cases xs with
    | nil => simp [conjunction,disjunction,OWL.ClassExpr.isALCOIQD]
    | cons y ys => simp [conjunction,OWL.ClassExpr.isALCOIQD,List.all_eq_true]

theorem disjunction_allowed (xs : List (Fin n)) : (disjunction xs).isALCOIQD = true := by
  cases xs with
  | nil => simp [conjunction,disjunction,OWL.ClassExpr.isALCOIQD]
  | cons x xs =>
    cases xs with
    | nil => simp [conjunction,disjunction,OWL.ClassExpr.isALCOIQD]
    | cons y ys => simp [disjunction,OWL.ClassExpr.isALCOIQD,List.all_eq_true]

private theorem property_chain_allowed (rs : List OWL.ObjProp) (R : OWL.ObjProp)
    (hne : rs ≠ []) (hb : rs.all OWL.ObjProp.isBasic = true) (hR : R.isBasic = true) :
    (OWL.Axiom.subObjectPropertyOf rs R).isSROIQDKB = true := by
  cases R <;> simp_all [OWL.Axiom.isSROIQDKB,OWL.Axiom.isRoleC3,
    OWL.Axiom.isSHOIQDKB,OWL.Axiom.isSHIQD,OWL.Axiom.isSHI,OWL.ObjProp.isBasic] <;> tauto

theorem sourceAx_allowed (cl : SRIQ.Clause (Fin n) (Fin m)) : (sourceAx cl).isSROIQDKB = true := by
  cases cl with
  | gci body head => simp [sourceAx,OWL.Axiom.isSROIQDKB,OWL.Axiom.isRoleC3,
      OWL.Axiom.isSHOIQDKB,conjunction_allowed,disjunction_allowed]
  | exRight A R B | allRight A R B | atLeast A k R B | atMost A k R B =>
    simp [sourceAx,OWL.Axiom.isSROIQDKB,OWL.Axiom.isRoleC3,
      OWL.Axiom.isSHOIQDKB,OWL.ClassExpr.isALCOIQD]
  | chain body R =>
    cases body with
    | nil => simp [sourceAx,OWL.Axiom.isSROIQDKB,OWL.Axiom.isRoleC3]
    | cons S body =>
      apply property_chain_allowed
      · simp
      · simp [List.all_eq_true]
      · exact prop_basic R

theorem ontology_allowed (O : SRIQ.Ontology (Fin n) (Fin m)) : (ontology O).isSROIQDKB = true := by
  simp only [ontology,OWL.Ontology.isSROIQDKB,List.all_eq_true,List.mem_map]
  rintro _ ⟨cl,_,rfl⟩
  exact sourceAx_allowed cl

/-- Explicit declarations make the source document self-contained; they do
not affect the mathematical reduction or add domain elements. -/
def declaredOntology (O : SRIQ.Ontology (Fin n) (Fin m)) : OWL.Ontology :=
  ⟨((List.finRange n).map (fun a => .declareClass (clsName a))) ++
   ((List.finRange m).map (fun r => .declareObjectProperty (roleName r))) ++ (ontology O).axioms⟩

theorem declared_model_iff {DM : OWL.DatatypeMap} {D : Type} (I : OWL.Interp DM D)
    (O : SRIQ.Ontology (Fin n) (Fin m)) :
    OWL.Model (declaredOntology O) I ↔ SRIQ.models (down I) O := by
  constructor
  · intro h cl hc
    apply (axiom_sat I _ cl).1
    exact h _ (List.mem_append_right _ (List.mem_map.2 ⟨cl,hc,rfl⟩))
  · intro h ax hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨a,_,rfl⟩ := List.mem_map.1 hx
        trivial
      · obtain ⟨r,_,rfl⟩ := List.mem_map.1 hx
        trivial
    · obtain ⟨cl,hc,rfl⟩ := List.mem_map.1 hx
      exact (axiom_sat I _ cl).2 (h cl hc)

theorem declared_consistency_iff (DM : OWL.DatatypeMap)
    (O : SRIQ.Ontology (Fin n) (Fin m)) :
    (∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D, OWL.Model (declaredOntology O) I) ↔
      Satisfiable O := by
  constructor
  · rintro ⟨D,hn,I,hI⟩
    exact ⟨D,hn,down I,(declared_model_iff I O).1 hI⟩
  · rintro ⟨D,⟨point⟩,I,hI⟩
    refine ⟨D,⟨point⟩,up DM I point,(declared_model_iff _ O).2 ?_⟩
    simpa only [down_up] using hI

theorem declared_allowed (O : SRIQ.Ontology (Fin n) (Fin m)) :
    (declaredOntology O).isSROIQDKB = true := by
  simp only [declaredOntology,OWL.Ontology.isSROIQDKB,List.all_append,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,ontology_allowed O⟩
  all_goals simp [List.all_eq_true,OWL.Axiom.isSROIQDKB,OWL.Axiom.isRoleC3,
    OWL.Axiom.isSHOIQDKB,OWL.Axiom.isSHIQD,OWL.Axiom.isSHI,OWL.Axiom.isSRI]

/-- Independently described finite CFGs, arbitrary recursion, and arbitrary
fixed datatype maps; the source syntax and exact normalized order are checked. -/
theorem pair_source_iff (DM : OWL.DatatypeMap) {t k l : Nat}
    (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    (∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D,
      OWL.Model (ontology (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b))) I) ↔
      ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar ss b).language) :=
  (source_consistency_iff DM _).trans (pair_consistency_iff rs ss a b)

theorem pair_declared_source_iff (DM : OWL.DatatypeMap) {t k l : Nat}
    (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    (∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D,
      OWL.Model (declaredOntology (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b))) I) ↔
      ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar ss b).language) :=
  (declared_consistency_iff DM _).trans (pair_consistency_iff rs ss a b)

/-- This executable composition transforms a proposed source solver into a
CFG-disjointness solver. The theorem below states its specification and makes
no false claim that noncomputable Boolean selectors do not exist. -/
def disjointViaSource (solve : OWL.Ontology → Bool) {t k l : Nat}
    (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) : Bool :=
  solve (ontology (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b)))

theorem disjointViaSource_correct (DM : OWL.DatatypeMap) (solve : OWL.Ontology → Bool)
    (hsolve : ∀ {n m} (O : SRIQ.Ontology (Fin n) (Fin m)), Proc.regularB O = true →
      (solve (ontology O) = true ↔
        ∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D, OWL.Model (ontology O) I))
    {t k l : Nat} (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    disjointViaSource solve rs ss a b = true ↔
      ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar ss b).language) :=
  (hsolve _ (reduction_regular _ _ _)).trans (pair_source_iff DM rs ss a b)

end ContextCalculus.SROIQ.CFG.Source
#print axioms ContextCalculus.SROIQ.CFG.Source.ontology_allowed
#print axioms ContextCalculus.SROIQ.CFG.Source.pair_source_iff
#print axioms ContextCalculus.SROIQ.CFG.Source.disjointViaSource_correct

#print axioms ContextCalculus.SROIQ.CFG.Source.pair_declared_source_iff
