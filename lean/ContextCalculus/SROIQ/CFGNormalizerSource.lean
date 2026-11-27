import ContextCalculus.SROIQ.CFGNormalizerDecoder

/-! The declared grammar source passes the actual preprocessing passes while
preserving exact role-chain provenance (plus identity inclusions). -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend
variable {m : Nat} [NeZero m]

def OneShape (P : List ObjProp → ObjProp → Prop) (ax : Axiom) : Prop :=
  BasicAx ax ∧ ∀ ps p, ax = .subObjectPropertyOf ps p → P ps p

private theorem off_identity {O : SRIQ.Ontology (Fin 4) (Fin m)} {ax : Axiom}
    (hax : ax.isRoleC3 = true) {a : Axiom} (ha : a ∈ offAx ax) :
    OneShape (SourceChain O) a := by
  simp only [offAx,hax,↓reduceIte] at ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.1 ha
  refine ⟨True.intro,?_⟩
  intro ps q he
  cases he
  exact Or.inl rfl

private theorem off_sourceAx {O : SRIQ.Ontology (Fin 4) (Fin m)} {cl : SRIQ.Clause (Fin 4) (Fin m)}
    (hc : cl ∈ O) {a : Axiom} (ha : a ∈ offAx (Source.sourceAx cl)) :
    OneShape (SourceChain O) a := by
  by_cases hC : (Source.sourceAx cl).isRoleC3 = true
  · exact off_identity hC ha
  · simp [offAx,hC] at ha
    subst a
    cases cl with
    | gci xs ys | exRight A R B | allRight A R B | atLeast A k R B | atMost A k R B =>
      exact ⟨True.intro,fun ps p h => by cases h⟩
    | chain body R =>
      cases body with
      | nil => simp [Source.sourceAx,Axiom.isRoleC3,Source.prop_basic] at hC
      | cons S body =>
        refine ⟨True.intro,?_⟩
        intro ps p he
        cases he
        exact Or.inr ⟨S::body,R,hc,rfl,rfl⟩

private theorem off_declareClass (O : SRIQ.Ontology (Fin 4) (Fin m)) (a : IRI) :
    ∀ ax ∈ offAx (.declareClass a), OneShape (SourceChain O) ax := by
  intro ax hx
  simp [offAx,Axiom.isRoleC3] at hx
  subst ax
  exact ⟨True.intro,fun _ _ h => by cases h⟩

private theorem off_declareRole (O : SRIQ.Ontology (Fin 4) (Fin m)) (a : IRI) :
    ∀ ax ∈ offAx (.declareObjectProperty a), OneShape (SourceChain O) ax := by
  intro ax hx
  simp [offAx,Axiom.isRoleC3] at hx
  subst ax
  exact ⟨True.intro,fun _ _ h => by cases h⟩

theorem source_off_shape (O : SRIQ.Ontology (Fin 4) (Fin m)) :
    AxiomsShape (SourceChain O) (roleOff (Source.declaredOntology O)).axioms := by
  intro ax hx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨c,_,rfl⟩ := List.mem_map.1 ha
      exact off_declareClass O _ ax hx
    · obtain ⟨r,_,rfl⟩ := List.mem_map.1 ha
      exact off_declareRole O _ ax hx
  · obtain ⟨cl,hcl,rfl⟩ := List.mem_map.1 ha
    exact off_sourceAx hcl hx

/-- Exact full TBox handed to the structural translator inside the production
nominal/data/knowledge-base normalizer. -/
def objectTBox (O : OWL.Ontology) : OWL.Ontology :=
  let N := SHOIQ.nomOntD (roleOff O) []
  let requested := SHOIQ.nomNames (roleOff O) []
  let base := SRIQKB.defBase N requested
  let X := SHIQD.objOntK N base
  let req := requested ++ SHIQD.freshNames base (SHIQD.tableK N)
  SRIQKB.kbTBox X (SRIQKB.defBase X req)

theorem objectTBox_shape (O : SRIQ.Ontology (Fin 4) (Fin m)) :
    AxiomsShape (SourceChain O) (objectTBox (Source.declaredOntology O)).axioms :=
  shape_kb (shape_data (shape_nominal (source_off_shape O) []) _) _

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.source_off_shape
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.objectTBox_shape
