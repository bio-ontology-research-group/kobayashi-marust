import ContextCalculus.OWLFrontend.FiniteInterpretation

/-!
# Direct finite-model checking for object-only OWL axioms

No class or property symbol is discarded. Missing table entries have the
Boolean interpretation supplied by the caller, which is checked against
every source axiom. Unsupported semantic constructors cause rejection.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover

open ContextCalculus.OWL

/-- Object axioms supported by the source-level finite-model checker. -/
def supportedAxiom : Axiom → Bool
  | .subClassOf c d => supportedClass c && supportedClass d
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.all supportedClass
  | .domain _ c | .range _ c | .classAssertion c _ => supportedClass c
  | .subObjectPropertyOf .. | .equivalentObjectProperties _ | .inverseObjectProperties ..
  | .transitive _ | .symmetric _ | .disjointObjectProperties _
  | .functional _ | .inverseFunctional _ | .reflexive _ | .irreflexive _ | .asymmetric _
  | .sameIndividual _ | .differentIndividuals _ | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. => true
  | .declareClass _ | .declareObjectProperty _ | .declareDataProperty _
  | .declareNamedIndividual _ | .declareDatatype _ | .declareAnnotationProperty _ => true
  | .subDataPropertyOf .. | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataDomain .. | .dataRange .. | .functionalData _ | .datatypeDefinition ..
  | .hasKey .. | .dataPropertyAssertion .. | .negativeDataPropertyAssertion .. => false

namespace FiniteInterpretation

variable {n : Nat} (I : FiniteInterpretation n)

/-- Direct interpretation of an arbitrary finite object-property chain. -/
def evalChain : List ObjProp → Fin n → Fin n → Bool
  | [], x, y => x == y
  | r :: rs, x, z => anyFin fun y => I.evalRole r x y && evalChain rs y z

@[simp] theorem evalChain_exact (DM : DatatypeMap) (rs : List ObjProp) (x z : Fin n) :
    I.evalChain rs x z = true ↔ (I.meaning DM).chain rs x z := by
  induction rs generalizing x with
  | nil => simp [evalChain, Interp.chain]
  | cons r rs ih =>
      simp only [evalChain, anyFin_eq_true, Bool.and_eq_true,
        evalRole_exact I DM, ih, Interp.chain]

/-- Evaluate an axiom; `checkModel` separately requires `supportedAxiom`.
Pairwise axioms keep duplicate operands, as required by the OWL semantics. -/
def evalAxiom : Axiom → Bool
  | .subClassOf c d => allFin fun x => !(I.evalClass c x) || I.evalClass d x
  | .equivalentClasses cs => cs.all fun c => cs.all fun d =>
      allFin fun x => !(I.evalClass c x) || I.evalClass d x
  | .disjointClasses cs => pairwiseB (fun c d =>
      allFin fun x => !(I.evalClass c x && I.evalClass d x)) cs
  | .domain r c => allFin fun x => allFin fun y =>
      !(I.evalRole r x y) || I.evalClass c x
  | .range r c => allFin fun x => allFin fun y =>
      !(I.evalRole r x y) || I.evalClass c y
  | .subObjectPropertyOf rs r => allFin fun x => allFin fun y =>
      !(I.evalChain rs x y) || I.evalRole r x y
  | .equivalentObjectProperties rs => rs.all fun r => rs.all fun s =>
      allFin fun x => allFin fun y => !(I.evalRole r x y) || I.evalRole s x y
  | .inverseObjectProperties r s => allFin fun x => allFin fun y =>
      I.evalRole r x y == I.evalRole s y x
  | .transitive r => allFin fun x => allFin fun y => allFin fun z =>
      !(I.evalRole r x y && I.evalRole r y z) || I.evalRole r x z
  | .symmetric r => allFin fun x => allFin fun y =>
      !(I.evalRole r x y) || I.evalRole r y x
  | .disjointUnion a cs =>
      (allFin fun x => I.cls a x == cs.any fun c => I.evalClass c x) &&
      pairwiseB (fun c d => allFin fun x => !(I.evalClass c x && I.evalClass d x)) cs
  | .disjointObjectProperties rs => pairwiseB (fun r s =>
      allFin fun x => allFin fun y => !(I.evalRole r x y && I.evalRole s x y)) rs
  | .functional r => allFin fun x => allFin fun y => allFin fun z =>
      !(I.evalRole r x y && I.evalRole r x z) || (y == z)
  | .inverseFunctional r => allFin fun x => allFin fun y => allFin fun z =>
      !(I.evalRole r y x && I.evalRole r z x) || (y == z)
  | .reflexive r => allFin fun x => I.evalRole r x x
  | .irreflexive r => allFin fun x => !(I.evalRole r x x)
  | .asymmetric r => allFin fun x => allFin fun y =>
      !(I.evalRole r x y) || !(I.evalRole r y x)
  | .sameIndividual inds => inds.all fun a => inds.all fun b => I.ind a == I.ind b
  | .differentIndividuals inds => pairwiseB (fun a b => !(I.ind a == I.ind b)) inds
  | .classAssertion c a => I.evalClass c (I.ind a)
  | .objectPropertyAssertion r a b => I.evalRole r (I.ind a) (I.ind b)
  | .negativeObjectPropertyAssertion r a b => !(I.evalRole r (I.ind a) (I.ind b))
  | .declareClass _ | .declareObjectProperty _ | .declareDataProperty _
  | .declareNamedIndividual _ | .declareDatatype _ | .declareAnnotationProperty _ => true
  | .subDataPropertyOf .. | .equivalentDataProperties _ | .disjointDataProperties _
  | .dataDomain .. | .dataRange .. | .functionalData _ | .datatypeDefinition ..
  | .hasKey .. | .dataPropertyAssertion .. | .negativeDataPropertyAssertion .. => false

/-- A successful check establishes every axiom in the source ontology. -/
def checkModel (O : Ontology) : Bool :=
  O.axioms.all fun ax => supportedAxiom ax && I.evalAxiom ax

@[simp] theorem bool_eq_iff (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

/-- Convert a pairwise Boolean test using operand-local semantic evidence. -/
theorem pairwise_exact {α : Type} (xs : List α) (r : α → α → Bool) (R : α → α → Prop)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, r a b = true ↔ R a b) :
    pairwiseB r xs = true ↔ xs.Pairwise R := by
  rw [pairwiseB_eq_true]
  exact ⟨fun hp => hp.imp_of_mem (fun ha hb hr => (h _ ha _ hb).1 hr),
    fun hp => hp.imp_of_mem (fun ha hb hr => (h _ ha _ hb).2 hr)⟩

/-- Direct evaluation of every accepted object axiom is exact. -/
theorem evalAxiom_exact (DM : DatatypeMap) (N : List IRI) (ax : Axiom)
    (h : supportedAxiom ax = true) :
    I.evalAxiom ax = true ↔ (I.meaning DM).sat N ax := by
  cases ax with
  | subClassOf c d =>
      have hc := (Bool.and_eq_true _ _ ▸ h).1
      have hd := (Bool.and_eq_true _ _ ▸ h).2
      simp only [evalAxiom, allFin_eq_true, bool_imp, Interp.sat,
        evalClass_exact I DM c hc, evalClass_exact I DM d hd]
  | equivalentClasses cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      simp only [evalAxiom, List.all_eq_true, allFin_eq_true, bool_imp, Interp.sat]
      apply forall_congr' fun c => forall_congr' fun hc =>
        forall_congr' fun d => forall_congr' fun hd => ?_
      simp only [evalClass_exact I DM c (hs c hc), evalClass_exact I DM d (hs d hd)]
  | disjointClasses cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      exact pairwise_exact cs _ _ (fun c hc d hd => by
        simp only [allFin_eq_true, bool_not,
          Bool.and_eq_true, evalClass_exact I DM c (hs c hc),
          evalClass_exact I DM d (hs d hd)])
  | domain r c | range r c =>
      simp only [evalAxiom, allFin_eq_true, bool_imp, Interp.sat,
        evalRole_exact I DM, evalClass_exact I DM c h]
  | subObjectPropertyOf rs r =>
      simp only [evalAxiom, allFin_eq_true, bool_imp, Interp.sat,
        evalChain_exact I DM, evalRole_exact I DM]
  | equivalentObjectProperties rs =>
      simp only [evalAxiom, List.all_eq_true, allFin_eq_true, bool_imp, Interp.sat,
        evalRole_exact I DM]
  | inverseObjectProperties r s =>
      simp only [evalAxiom, allFin_eq_true, bool_eq_iff, Interp.sat, evalRole_exact I DM]
  | transitive r | functional r | inverseFunctional r =>
      simp only [evalAxiom, allFin_eq_true, bool_imp, Bool.and_eq_true, and_imp,
        beq_iff_eq, Interp.sat, evalRole_exact I DM]
  | symmetric r | asymmetric r | reflexive r | irreflexive r =>
      simp only [evalAxiom, allFin_eq_true, bool_imp, bool_not,
        Interp.sat, evalRole_exact I DM]
  | disjointUnion a cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      simp only [evalAxiom, Bool.and_eq_true, Interp.sat]
      apply and_congr
      · simp only [allFin_eq_true, bool_eq_iff, List.any_eq_true, meaning]
        apply forall_congr' fun x => iff_congr Iff.rfl ?_
        exact exists_congr fun c => and_congr_right fun hc => evalClass_exact I DM c (hs c hc) x
      · exact pairwise_exact cs _ _ (fun c hc d hd => by
          simp only [allFin_eq_true, bool_not,
            Bool.and_eq_true, evalClass_exact I DM c (hs c hc),
            evalClass_exact I DM d (hs d hd)])
  | disjointObjectProperties rs =>
      exact pairwise_exact rs _ _ (fun r _ s _ => by
        simp only [allFin_eq_true, bool_not,
          Bool.and_eq_true, evalRole_exact I DM])
  | sameIndividual inds => simp [evalAxiom, Interp.sat, meaning]
  | differentIndividuals inds =>
      exact pairwise_exact inds _ _ (fun a _ b _ => by simp [meaning])
  | classAssertion c a =>
      exact evalClass_exact I DM c h (I.ind a)
  | objectPropertyAssertion r a b =>
      exact evalRole_exact I DM r (I.ind a) (I.ind b)
  | negativeObjectPropertyAssertion r a b =>
      simpa only [evalAxiom, Interp.sat, bool_not] using
        not_congr (evalRole_exact I DM r (I.ind a) (I.ind b))
  | declareClass _ | declareObjectProperty _ | declareDataProperty _
  | declareNamedIndividual _ | declareDatatype _ | declareAnnotationProperty _ =>
      simp only [evalAxiom, Interp.sat]
  | _ => simp [supportedAxiom] at h

/-- The executable source checker accepts exactly the supported finite models. -/
theorem checkModel_exact (DM : DatatypeMap) (O : Ontology) :
    I.checkModel O = true ↔
      (∀ ax ∈ O.axioms, supportedAxiom ax = true) ∧ Model O (I.meaning DM) := by
  simp only [checkModel, List.all_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun ax ha => (h ax ha).1,
      fun ax ha => (evalAxiom_exact I DM O.namedIndividuals ax (h ax ha).1).1 (h ax ha).2⟩
  · rintro ⟨hs, hm⟩ ax ha
    exact ⟨hs ax ha, (evalAxiom_exact I DM O.namedIndividuals ax (hs ax ha)).2 (hm ax ha)⟩

/-- Public model-checker soundness at any datatype map. -/
theorem checkModel_sound (DM : DatatypeMap) (O : Ontology) (h : I.checkModel O = true) :
    Model O (I.meaning DM) := (checkModel_exact I DM O).1 h |>.2

/-- Check a concrete counterexample to an arbitrary object-class inclusion. -/
def checkNonSub (O : Ontology) (A B : ClassExpr) : Bool :=
  I.checkModel O && supportedClass A && supportedClass B &&
    anyFin (fun x => I.evalClass A x && !(I.evalClass B x))

/-- Check a concrete counterexample to an individual class assertion. -/
def checkNonType (O : Ontology) (C : ClassExpr) (a : Individual) : Bool :=
  I.checkModel O && supportedClass C && !(I.evalClass C (I.ind a))

/-- A checked non-subsumption has an actual source-model counterexample,
including when either query expression is Thing or Nothing. -/
theorem checkNonSub_sound (DM : DatatypeMap) (O : Ontology) (A B : ClassExpr)
    (h : I.checkNonSub O A B = true) :
    Model O (I.meaning DM) ∧ ∃ x,
      (I.meaning DM).ext A x ∧ ¬ (I.meaning DM).ext B x := by
  simp only [checkNonSub, Bool.and_eq_true, anyFin_eq_true, bool_not] at h
  obtain ⟨⟨⟨hm, ha⟩, hb⟩, x, hx, hn⟩ := h
  exact ⟨I.checkModel_sound DM O hm, x, (I.evalClass_exact DM A ha x).1 hx,
    fun hB => hn ((I.evalClass_exact DM B hb x).2 hB)⟩

/-- A checked missing type has an actual source-model counterexample. -/
theorem checkNonType_sound (DM : DatatypeMap) (O : Ontology) (C : ClassExpr)
    (a : Individual) (h : I.checkNonType O C a = true) :
    Model O (I.meaning DM) ∧ ¬ (I.meaning DM).ext C ((I.meaning DM).ind a) := by
  simp only [checkNonType, Bool.and_eq_true, bool_not] at h
  exact ⟨I.checkModel_sound DM O h.1.1,
    fun hC => h.2 ((I.evalClass_exact DM C h.1.2 (I.ind a)).2 hC)⟩

theorem checkNonSub_not_entails (O : Ontology) (A B : ClassExpr)
    (h : I.checkNonSub O A B = true) : ¬ Entails O (.subClassOf A B) := by
  obtain ⟨hm, x, hx, hn⟩ := I.checkNonSub_sound DatatypeMap.trivial O A B h
  letI : Nonempty (Fin n) := ⟨x⟩
  intro he
  exact hn (he DatatypeMap.trivial (Fin n) (I.meaning _) hm x hx)

theorem checkNonType_not_entails (O : Ontology) (C : ClassExpr) (a : Individual)
    (h : I.checkNonType O C a = true) : ¬ Entails O (.classAssertion C a) := by
  obtain ⟨hm, hn⟩ := I.checkNonType_sound DatatypeMap.trivial O C a h
  letI : Nonempty (Fin n) := ⟨I.ind a⟩
  intro he
  exact hn (he DatatypeMap.trivial (Fin n) (I.meaning _) hm)

#print axioms checkNonSub_sound
#print axioms checkNonType_sound
#print axioms checkNonSub_not_entails
#print axioms checkNonType_not_entails
#print axioms evalAxiom_exact
#print axioms checkModel_exact
#print axioms checkModel_sound

end FiniteInterpretation
end ContextCalculus.OWLFrontend.FiniteCover
