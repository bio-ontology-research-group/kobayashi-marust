import ContextCalculus.OWLFrontend.FiniteModelCheck

/-!
# Completeness of finite Boolean interpretation checking under a nominal cover

Every object-only finite model has Boolean class and role tables with exactly
the same object semantics. Together with the nominal-cover model reduction,
this makes model existence and negative subclass queries equivalent to the
existence of an accepted finite Boolean interpretation of the bounded size.

The checker remains executable. `ofMeaning` uses classical choice only in the
existence proof that arbitrary semantic models have such Boolean tables; it
is not part of the runtime evaluator. Finite enumeration of the source symbol
tables and completeness of a Rust search are separate obligations.
-/

namespace ContextCalculus.OWLFrontend.FiniteCover

open ContextCalculus.OWL

section ObjectCongruence

variable {DM DM' : DatatypeMap} {D : Type} {I : Interp DM D} {J : Interp DM' D}

/-- Supported classes depend only on the object interpretation, not on data. -/
theorem supported_ext_congr (hc : I.cls = J.cls) (hr : I.role = J.role)
    (hi : I.ind = J.ind) : ∀ c, supportedClass c = true → I.ext c = J.ext c
  | .cls a, _ => by funext x; simp only [Interp.ext, hc]
  | .thing, _ | .nothing, _ => by funext x; simp only [Interp.ext]
  | .and cs, h => by
      simp only [supportedClass, List.all_eq_true, List.mem_attach, forall_const] at h
      funext x
      apply propext
      simp only [Interp.ext]
      exact forall_congr' fun c => forall_congr' fun hm => by
        rw [supported_ext_congr hc hr hi c (h ⟨c, hm⟩)]
  | .or cs, h => by
      simp only [supportedClass, List.all_eq_true, List.mem_attach, forall_const] at h
      funext x
      apply propext
      simp only [Interp.ext]
      exact exists_congr fun c => exists_congr fun hm => by
        rw [supported_ext_congr hc hr hi c (h ⟨c, hm⟩)]
  | .not c, h => by
      simp only [supportedClass] at h
      funext x
      rw [Interp.ext, Interp.ext, supported_ext_congr hc hr hi c h]
  | .some r c, h | .all r c, h | .min k r c, h | .max k r c, h | .exact k r c, h => by
      simp only [supportedClass] at h
      funext x
      rw [Interp.ext, Interp.ext, Interp.prop_congr' hr, supported_ext_congr hc hr hi c h]
  | .oneOf inds, _ => by funext x; simp only [Interp.ext, hi]
  | .hasValue r a, _ => by funext x; simp only [Interp.ext, Interp.prop_congr' hr, hi]
  | .hasSelf r, _ => by funext x; simp only [Interp.ext, Interp.prop_congr' hr]
  | .dataSome .., h | .dataAll .., h | .dataHasValue .., h
  | .dataMin .., h | .dataMax .., h | .dataExact .., h => by simp [supportedClass] at h
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

/-- Every supported axiom keeps its truth when only data fields change. -/
theorem supported_sat_congr (hc : I.cls = J.cls) (hr : I.role = J.role)
    (hi : I.ind = J.ind) (N : List IRI) (ax : Axiom) (h : supportedAxiom ax = true) :
    I.sat N ax ↔ J.sat N ax := by
  have he := supported_ext_congr hc hr hi
  have hp := Interp.prop_congr' hr
  cases ax with
  | subClassOf c d =>
      have h' : supportedClass c = true ∧ supportedClass d = true := Bool.and_eq_true_iff.1 h
      simp only [Interp.sat, he c h'.1, he d h'.2]
  | equivalentClasses cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      simp only [Interp.sat]
      apply forall_congr' fun c => forall_congr' fun hc =>
        forall_congr' fun d => forall_congr' fun hd => ?_
      rw [he c (hs c hc), he d (hs d hd)]
  | disjointClasses cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      exact ⟨fun h => h.imp_of_mem (fun hc hd h' => by
        simpa only [he _ (hs _ hc), he _ (hs _ hd)] using h'),
        fun h => h.imp_of_mem (fun hc hd h' => by
          simpa only [he _ (hs _ hc), he _ (hs _ hd)] using h')⟩
  | domain r c | range r c => simp only [Interp.sat, hp, he c h]
  | subObjectPropertyOf rs r => simp only [Interp.sat, hp, Interp.chain_congr' hr]
  | equivalentObjectProperties rs | inverseObjectProperties r s | transitive r | symmetric r
  | disjointObjectProperties rs | functional r | inverseFunctional r | reflexive r
  | irreflexive r | asymmetric r => simp only [Interp.sat, hp]
  | disjointUnion a cs =>
      have hs : ∀ c ∈ cs, supportedClass c = true := List.all_eq_true.1 h
      simp only [Interp.sat, hc]
      apply and_congr
      · apply forall_congr' fun x => iff_congr Iff.rfl ?_
        exact exists_congr fun c => and_congr_right fun hm => by rw [he c (hs c hm)]
      · exact ⟨fun h => h.imp_of_mem (fun hc hd h' => by
          simpa only [he _ (hs _ hc), he _ (hs _ hd)] using h'),
          fun h => h.imp_of_mem (fun hc hd h' => by
            simpa only [he _ (hs _ hc), he _ (hs _ hd)] using h')⟩
  | sameIndividual inds | differentIndividuals inds => simp only [Interp.sat, hi]
  | classAssertion c a => simp only [Interp.sat, hi, he c h]
  | objectPropertyAssertion r a b | negativeObjectPropertyAssertion r a b =>
      simp only [Interp.sat, hp, hi]
  | declareClass _ | declareObjectProperty _ | declareDataProperty _
  | declareNamedIndividual _ | declareDatatype _ | declareAnnotationProperty _ => simp [Interp.sat]
  | _ => simp [supportedAxiom] at h

end ObjectCongruence

namespace FiniteInterpretation

variable {n : Nat} {DM : DatatypeMap}

/-- A semantic finite object interpretation has equivalent Boolean tables.
This classical construction is only used to prove existence, never to run the checker. -/
noncomputable def ofMeaning (J : Interp DM (Fin n)) : FiniteInterpretation n := by
  classical
  exact ⟨fun a x => decide (J.cls a x), fun r x y => decide (J.role r x y), J.ind⟩

@[simp] theorem ofMeaning_cls (J : Interp DM (Fin n)) (DM' : DatatypeMap) :
    ((ofMeaning J).meaning DM').cls = J.cls := by
  funext a x
  simp [ofMeaning, meaning]

@[simp] theorem ofMeaning_role (J : Interp DM (Fin n)) (DM' : DatatypeMap) :
    ((ofMeaning J).meaning DM').role = J.role := by
  funext r x y
  simp [ofMeaning, meaning]

@[simp] theorem ofMeaning_ind (J : Interp DM (Fin n)) (DM' : DatatypeMap) :
    ((ofMeaning J).meaning DM').ind = J.ind := rfl

theorem ofMeaning_ext (J : Interp DM (Fin n)) (DM' : DatatypeMap)
    (c : ClassExpr) (hc : supportedClass c = true) :
    ((ofMeaning J).meaning DM').ext c = J.ext c :=
  supported_ext_congr (ofMeaning_cls J DM') (ofMeaning_role J DM') (ofMeaning_ind J DM') c hc

/-- Every finite semantic model of the supported source is accepted when
represented by its Boolean object tables. -/
theorem checkModel_ofMeaning (J : Interp DM (Fin n)) (O : Ontology)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true) :
    (ofMeaning J).checkModel O = true ↔ Model O J := by
  rw [checkModel_exact (ofMeaning J) DM O]
  have he := fun ax ha => supported_sat_congr (ofMeaning_cls J DM) (ofMeaning_role J DM)
    (ofMeaning_ind J DM) O.namedIndividuals ax (hs ax ha)
  exact ⟨fun h ax ha => (he ax ha).1 (h.2 ax ha),
    fun h => ⟨hs, fun ax ha => (he ax ha).2 (h ax ha)⟩⟩

/-- Every supported finite-model counterexample has an accepted Boolean witness. -/
theorem checkNonSub_ofMeaning (J : Interp DM (Fin n)) (O : Ontology) (A B : ClassExpr)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true)
    (hA : supportedClass A = true) (hB : supportedClass B = true) :
    (ofMeaning J).checkNonSub O A B = true ↔
      Model O J ∧ ∃ x, J.ext A x ∧ ¬ J.ext B x := by
  simp only [checkNonSub, Bool.and_eq_true, hA, hB, and_true, anyFin_eq_true, bool_not,
    checkModel_ofMeaning J O hs, evalClass_exact (ofMeaning J) DM A hA,
    evalClass_exact (ofMeaning J) DM B hB, ofMeaning_ext J DM A hA, ofMeaning_ext J DM B hB]

end FiniteInterpretation

/-- The nominal-cover bound now ranges over executable Boolean-model checks,
rather than over uninterpreted finite semantic models. -/
theorem consistent_iff_checked {DM : DatatypeMap} {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true) :
    (∃ (D : Type) (_ : Nonempty D) (I : Interp DM D), Model O I) ↔
      ∃ (m : Nat), 0 < m ∧ m ≤ cover.length ∧
        ∃ I : FiniteInterpretation m, I.checkModel O = true := by
  rw [consistent_iff_finite hc]
  constructor
  · rintro ⟨m, hm, hb, J, hJ⟩
    exact ⟨m, hm, hb, FiniteInterpretation.ofMeaning J,
      (FiniteInterpretation.checkModel_ofMeaning J O hs).2 hJ⟩
  · rintro ⟨m, hm, hb, I, hI⟩
    exact ⟨m, hm, hb, I.meaning DM, I.checkModel_sound DM O hI⟩

/-- Complete bounded Boolean-witness characterisation of a negative subclass
answer, relative to the source's nominal cover. -/
theorem not_entailsSubAt_iff_checked {DM : DatatypeMap} {O : Ontology} {cover : List Individual}
    (hc : Axiom.subClassOf .thing (.oneOf cover) ∈ O.axioms)
    (hs : ∀ ax ∈ O.axioms, supportedAxiom ax = true) (A B : IRI) :
    ¬ EntailsSubAt DM O A B ↔
      ∃ (m : Nat), 0 < m ∧ m ≤ cover.length ∧
        ∃ I : FiniteInterpretation m, I.checkNonSub O (.cls A) (.cls B) = true := by
  classical
  rw [entailsSubAt_iff_finite hc A B]
  simp only [not_forall, _root_.not_imp]
  constructor
  · rintro ⟨m, hm, hb, J, hJ, x, hx, hn⟩
    refine ⟨m, hm, hb, FiniteInterpretation.ofMeaning J, ?_⟩
    exact (FiniteInterpretation.checkNonSub_ofMeaning J O (.cls A) (.cls B) hs
      (by simp [supportedClass]) (by simp [supportedClass])).2
      ⟨hJ, x, by simpa only [Interp.ext] using hx, by simpa only [Interp.ext] using hn⟩
  · rintro ⟨m, hm, hb, I, hI⟩
    obtain ⟨hM, x, hx, hn⟩ := I.checkNonSub_sound DM O (.cls A) (.cls B) hI
    exact ⟨m, hm, hb, I.meaning DM, hM, x,
      by simpa only [Interp.ext] using hx, by simpa only [Interp.ext] using hn⟩

#print axioms supported_ext_congr
#print axioms supported_sat_congr
#print axioms FiniteInterpretation.checkModel_ofMeaning
#print axioms FiniteInterpretation.checkNonSub_ofMeaning
#print axioms consistent_iff_checked
#print axioms not_entailsSubAt_iff_checked

end ContextCalculus.OWLFrontend.FiniteCover
