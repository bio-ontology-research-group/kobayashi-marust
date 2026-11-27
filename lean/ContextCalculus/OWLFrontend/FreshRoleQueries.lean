import ContextCalculus.OWLFrontend.FreshIndividualTop

/-! Universal role inclusion through two query-only fresh individual names.
Original keys and DL-safe rules retain their source named domain. Built-in
roles are eliminated algebraically from the query class expression. -/
namespace ContextCalculus.OWLFrontend.FreshRoleQueries
open ContextCalculus.OWL ContextCalculus.OWL.Datatypes
open ContextCalculus.OWL.FreshIndividual

/-- Avoid unsupported builtin role syntax without changing its meaning. A
named IRI resembling a builtin remains an ordinary named property. -/
def valueClass (r : ObjProp) (b : IRI) : ClassExpr :=
  match r with
  | .top => .thing
  | .bot => .nothing
  | _ => .hasValue r (.named b)

@[simp] theorem ext_valueClass {DM : DatatypeMap} {D : Type} (I : Interp DM D)
    (r : ObjProp) (b : IRI) (x : D) :
    I.ext (valueClass r b) x ↔ I.prop r x (I.ind (.named b)) := by
  cases r <;> simp [valueClass, Interp.ext, Interp.prop]

def inclusionClass (r s : ObjProp) (b : IRI) : ClassExpr :=
  .or [.not (valueClass r b), valueClass s b]

theorem ext_inclusionClass {DM : DatatypeMap} {D : Type} (I : Interp DM D)
    (r s : ObjProp) (b : IRI) (x : D) :
    I.ext (inclusionClass r s b) x ↔
      (I.prop r x (I.ind (.named b)) → I.prop s x (I.ind (.named b))) := by
  classical
  simp only [inclusionClass, Interp.ext, List.mem_cons, List.not_mem_nil, or_false,
    exists_prop, or_and_right, exists_or, exists_eq_left]
  simp only [ext_valueClass, or_iff_not_imp_left, not_not]

theorem singleton_role_axiom {DM : DatatypeMap} {D : Type} (I : Interp DM D)
    (N : List IRI) (r s : ObjProp) :
    I.sat N (.subObjectPropertyOf [r] s) ↔
      ∀ x y, I.prop r x y → I.prop s x y := by
  simp [Interp.sat, Interp.chain]

/-- Names must be distinct and absent from the original source. Their values
may coincide; no unique-name assumption or finite object model is used. -/
theorem inclusion_iff_fresh_type (DM : DatatypeMap) (bi : BuiltIns DM)
    (R : OntologyR) (r s : ObjProp) (a b : IRI)
    (ha : a ∉ R.named) (hb : b ∉ R.named) (hab : a ≠ b) :
    EntailsAtR DM bi R (.subObjectPropertyOf [r] s) ↔
      EntailsAtR DM bi R (.classAssertion (inclusionClass r s b) (.named a)) := by
  constructor
  · intro h D _ I hI
    apply (ext_inclusionClass I r s b (I.ind (.named a))).2
    exact (singleton_role_axiom I R.named r s).1 (h D I hI) _ _
  · intro h D _ I hI
    apply (singleton_role_axiom I R.named r s).2
    intro x y hxy
    let J := reassign (reassign I b y) a x
    have hJ : ModelR bi R J :=
      (modelR_reassign bi (reassign I b y) a x ha).2
        ((modelR_reassign bi I b y hb).2 hI)
    have htype := h D J hJ
    have hrel := (ext_inclusionClass J r s b (J.ind (.named a))).1 htype
    have hxa : J.ind (.named a) = x := by simp [J]
    have hyb : J.ind (.named b) = y := by simp [J,reassign,Ne.symm hab]
    simp only [hxa,hyb,J,reassign_prop] at hrel
    exact hrel hxy

/-- The existing typed query checker certifies either Boolean polarity of the
original universal role inclusion. A failed check supplies no Boolean. -/
theorem checked_inclusion (pat : String → String → Prop)
    (bi : BuiltIns (owl2MapP pat)) (R : OntologyR) (r s : ObjProp)
    (a b : IRI) (hint : Option RawHint) (v : Bool)
    (ha : a ∉ R.named) (hb : b ∉ R.named) (hab : a ≠ b)
    (h : GeneralRules.typedQuery R (.type (inclusionClass r s b) (.named a)) hint = some v) :
    v = true ↔ EntailsAtR (owl2MapP pat) bi R (.subObjectPropertyOf [r] s) := by
  exact (GeneralRules.typedQuery_sound pat bi h).trans
    (inclusion_iff_fresh_type _ _ _ _ _ _ _ ha hb hab).symm

end ContextCalculus.OWLFrontend.FreshRoleQueries
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.ext_valueClass
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.ext_inclusionClass
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.singleton_role_axiom
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.inclusion_iff_fresh_type
#print axioms ContextCalculus.OWLFrontend.FreshRoleQueries.checked_inclusion
