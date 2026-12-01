import ContextCalculus.ELFlatDirect

/-!
# The empty-taxonomy screens of the flat route

`flat_nf1.rs::pure_leaf_source_screen` and
`positive_abox_empty_taxonomy_screen` publish an empty taxonomy (and
`consistent: true`) without normalizing when every TBox axiom is `A ⊑ E` with
`E` positive and without a named top-level conjunct (an existential, or an
intersection of such), and every ABox axiom is a positive class assertion.

`emptyScreen_exact` proves that publication exact: on such an ontology no
`a ⊑ b` with `a ≠ b` is entailed, and the ontology is consistent. The model:
one extra element `⋆` in every class, each class `a` also containing the
element `a`, every role the full relation, every individual `⋆`.
-/

namespace ContextCalculus.ELEmptyTaxonomy

open ContextCalculus
open ContextCalculus.OWL
open ContextCalculus.ELFlatDirect (ext_cls' ext_thing' ext_and' ext_some' notBot)

/-- Positive expressions: classes, `owl:Thing`, intersections and
existentials over named properties. -/
def Pos : ClassExpr → Bool
  | .cls _ | .thing => true
  | .and cs => cs.attach.all fun ⟨c, _⟩ => Pos c
  | .some (.named _) c => Pos c
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

/-- Leaves: positive, without a named top-level conjunct (Rust
`PositiveClassShape::Leaf`). -/
def Leaf : ClassExpr → Bool
  | .thing => true
  | .and cs => cs.attach.all fun ⟨c, _⟩ => Leaf c
  | .some (.named _) c => Pos c
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

/-- The axioms both screens accept. -/
def screenAxiom : Axiom → Bool
  | .subClassOf (.cls _) e => Leaf e
  | .classAssertion e _ => Pos e
  | .declareClass _ | .declareObjectProperty _ | .declareNamedIndividual _ => true
  | .subObjectPropertyOf rs r => notBot r && rs.all notBot
  | .equivalentObjectProperties rs => rs.all notBot
  | .inverseObjectProperties r s => notBot r && notBot s
  | .transitive r | .symmetric r | .reflexive r => notBot r
  | _ => false

/-- `none` is `⋆`. -/
def canon : Interp DatatypeMap.trivial (Option IRI) where
  cls a x := x = none ∨ x = some a
  role _ _ _ := True
  ind _ := none
  dprop _ _ _ := False
  dtype _ _ := True

theorem pos_star : ∀ (e : ClassExpr), Pos e = true → canon.ext e none
  | .cls a, _ => by rw [ext_cls']; exact Or.inl rfl
  | .thing, _ => by rw [ext_thing']; trivial
  | .and cs, h => by
      rw [ext_and']
      intro c hc
      rw [Pos] at h
      exact pos_star c (List.all_eq_true.mp h ⟨c, hc⟩ (List.mem_attach _ _))
  | .some (.named r) c, h => by
      rw [ext_some']
      rw [Pos] at h
      exact ⟨none, trivial, pos_star c h⟩
  | .some (.inv _) _, h | .some .top _, h | .some .bot _, h => by simp [Pos] at h
  | .nothing, h | .or _, h | .not _, h | .all _ _, h | .oneOf _, h | .hasValue _ _, h
  | .hasSelf _, h | .min _ _ _, h | .max _ _ _, h | .exact _ _ _, h | .dataSome _ _, h
  | .dataAll _ _, h | .dataHasValue _ _, h | .dataMin _ _ _, h | .dataMax _ _ _, h
  | .dataExact _ _ _, h => by simp [Pos] at h
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

theorem leaf_all : ∀ (e : ClassExpr), Leaf e = true → ∀ x, canon.ext e x
  | .thing, _, x => by rw [ext_thing']; trivial
  | .and cs, h, x => by
      rw [ext_and']
      intro c hc
      rw [Leaf] at h
      exact leaf_all c (List.all_eq_true.mp h ⟨c, hc⟩ (List.mem_attach _ _)) x
  | .some (.named r) c, h, x => by
      rw [ext_some']
      rw [Leaf] at h
      exact ⟨none, trivial, pos_star c h⟩
  | .some (.inv _) _, h, _ | .some .top _, h, _ | .some .bot _, h, _ => by simp [Leaf] at h
  | .cls _, h, _ | .nothing, h, _ | .or _, h, _ | .not _, h, _ | .all _ _, h, _
  | .oneOf _, h, _ | .hasValue _ _, h, _ | .hasSelf _, h, _ | .min _ _ _, h, _
  | .max _ _ _, h, _ | .exact _ _ _, h, _ | .dataSome _ _, h, _ | .dataAll _ _, h, _
  | .dataHasValue _ _, h, _ | .dataMin _ _ _, h, _ | .dataMax _ _ _, h, _
  | .dataExact _ _ _, h, _ => by simp [Leaf] at h
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

theorem prop_true {r : ObjProp} (hr : notBot r = true) (x y : Option IRI) : canon.prop r x y := by
  cases r <;> simp_all [notBot, Interp.prop, canon]

theorem canon_model {O : Ontology} (h : O.axioms.all screenAxiom = true) : Model O canon := by
  intro ax hax
  have hs := List.all_eq_true.mp h ax hax
  unfold screenAxiom at hs
  split at hs
  · rename_i a e
    intro x _
    exact leaf_all e hs x
  · rename_i e i
    exact pos_star e hs
  · trivial
  · trivial
  · trivial
  · simp only [Bool.and_eq_true] at hs; intro x y _; exact prop_true hs.1 x y
  · intro r _ s hs' x y _; exact prop_true (List.all_eq_true.mp hs s hs') x y
  · simp only [Bool.and_eq_true] at hs
    intro x y; exact ⟨fun _ => prop_true hs.2 y x, fun _ => prop_true hs.1 x y⟩
  · intro x _ z _ _; exact prop_true hs x z
  · intro x y _; exact prop_true hs y x
  · intro x; exact prop_true hs x x
  all_goals first | trivial | simp at hs

/-- **Exactness of the empty-taxonomy screens.** On an accepted ontology the
published reading "`a ⊑ b` iff `a = b`" is exactly OWL subsumption, and the
ontology is consistent. -/
theorem emptyScreen_exact {O : Ontology} (h : O.axioms.all screenAxiom = true) (a b : IRI) :
    a = b ↔ OWL.EntailsSub O a b := by
  constructor
  · rintro rfl DM D _ I _ x hx; exact hx
  · intro hent
    have := @hent DatatypeMap.trivial (Option IRI) ⟨none⟩ canon (canon_model h) (some a)
      ((ext_cls' canon a (some a)).mp (by rw [ext_cls']; exact Or.inr rfl))
    rcases this with h | h
    · cases h
    · exact Option.some.inj h

theorem emptyScreen_consistent {O : Ontology} (h : O.axioms.all screenAxiom = true) :
    ¬ OWL.Inconsistent O :=
  fun hinc => @hinc DatatypeMap.trivial (Option IRI) ⟨none⟩ canon (canon_model h)

#print axioms emptyScreen_exact
#print axioms emptyScreen_consistent

end ContextCalculus.ELEmptyTaxonomy
