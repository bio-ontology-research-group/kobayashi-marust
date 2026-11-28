import ContextCalculus.ELKMClausifyTotal
import ContextCalculus.ELRoleMarkers
import ContextCalculus.ELSparseHornUnion
import ContextCalculus.ELAcyclicNF1
import ContextCalculus.ELEmptyTaxonomy

/-!
# Non-vacuity of the EL proof's conditional theorems

Each main theorem of the EL proof that assumes a state, fragment or acceptance
condition is shown here to have that condition satisfied, on a concrete small
input or for every input, so none of the theorems is vacuous.
-/

namespace ContextCalculus.ELNonVacuity

open ContextCalculus
open ContextCalculus.ELCompletion

/-! ## Closed and sound states -/

/-- For every ontology, the derivable facts form a closed and sound state, so
`entails_iff_materialized` applies to a real materialization. -/
theorem derivable_closed_sound {C R : Type} (top bottom : C) (O : Ontology C R) :
    ClosedState ⟨Sub top bottom O, Edge top bottom O⟩ top bottom O ∧
      SoundState ⟨Sub top bottom O, Edge top bottom O⟩ top bottom O :=
  ⟨{ initRefl := Sub.refl
     initTop := Sub.top
     closeNf1 := fun h hc => Sub.nf1 h hc
     closeNf2 := fun h1 h2 hc => Sub.nf2 h1 h2 hc
     closeNf5 := fun h hc => Sub.nf5 h hc
     closeNf4 := fun he hs hc => Sub.nf4 he hs hc
     closeBottomEdge := fun he hs => Sub.bottomEdge he hs
     closeNf3 := fun h hc => Edge.nf3 h hc
     closeNf6 := fun he hc => Edge.nf6 he hc
     closeNf7 := fun h1 h2 hc => Edge.nf7 h1 h2 hc
     closeReflexive := fun a _ hc => Edge.reflexive a hc },
   { subSound := id, edgeSound := id }⟩

/-- A concrete normal-form ontology with every clause kind but NF5:
`2 ⊑ ∃5.3`, `∃5.3 ⊑ 4`, `2 ⊓ 4 ⊑ 6`, `5 ⊑ 7`, `5 ∘ 7 ⊑ 7`, reflexive `7`,
`6 ⊑ 8` (top `0`, bottom `1`). -/
def O₀ : ELWorklist.Ontology :=
  [.nf3 2 5 3, .nf4 5 3 4, .nf2 2 4 6, .nf6 5 7, .nf7 5 7 7, .reflexive 7, .nf1 6 8]

/-- The worklist's universe condition holds for every requested list (here a
concrete one), so `saturate_closedOn`, `saturate_sound`,
`saturate_entails_iff` apply. -/
example : ELWorklist.UniverseOK 0 1 O₀ (ELReference.contextUniverse 0 1 [2, 8] O₀) :=
  ELWorklist.universeOK_contextUniverse 0 1 [2, 8] O₀

example : ClosedStateOn (fun a => a ∈ ELReference.contextUniverse 0 1 [2, 8] O₀)
      (ELWorklist.saturate 0 1 O₀ (ELReference.contextUniverse 0 1 [2, 8] O₀)).toMat 0 1 O₀ ∧
    SoundState
      (ELWorklist.saturate 0 1 O₀ (ELReference.contextUniverse 0 1 [2, 8] O₀)).toMat 0 1 O₀ :=
  ⟨ELWorklist.saturate_closedOn (ELWorklist.universeOK_contextUniverse 0 1 [2, 8] O₀),
   ELWorklist.saturate_sound (ELWorklist.universeOK_contextUniverse 0 1 [2, 8] O₀)⟩

/-! ## OWL EL through KM's clausification and the recognizer -/

open ContextCalculus.OWL

/-- `A ⊑ ∃r.B`, `∃r.B ⊑ C`, `transitive r`, `A ⊓ C ⊑ D`. -/
def owl₀ : Ontology :=
  ⟨[.subClassOf (.cls "A") (.some (.named "r") (.cls "B")),
    .subClassOf (.some (.named "r") (.cls "B")) (.cls "C"),
    .transitive (.named "r"),
    .subClassOf (.and [.cls "A", .cls "C"]) (.cls "D")]⟩

theorem owl₀_isEL : owl₀.isEL = true := by
  simp [owl₀, Ontology.isEL, Axiom.isEL, ClassExpr.isEL, ObjProp.isNamed]

/-- The hypothesis of `kmClassify_exact` (the pipeline answers) holds. -/
example : ∃ K R ws, ELKMClausify.kmClassify owl₀ ["A", "C", "D"] = some (K, R, ws) := by
  obtain ⟨K, R, ws, h, _⟩ := ELKMClausifyTotal.kmClassify_total_exact owl₀_isEL ["A", "C", "D"]
  exact ⟨K, R, ws, h⟩

/-- The hypothesis of `clauseELClassify_exact` and `recognizeEL_entails_iff`
(the recognizer accepts) holds on KM's clauses for this ontology. -/
example : ∃ K, ELKMClausify.kmClausify owl₀ ["A"] = some K ∧
    (ELCommonSourceRecognizer.recognizeEL [K.U.idxOf (.cls "A")] K.clauses).isSome = true := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (ELKMClausifyTotal.kmClausify_isSome owl₀_isEL ["A"])
  exact ⟨K, hK, ELKMClausifyTotal.recognizeEL_kmClausify hK _⟩

/-! ## Flat direct route, empty-taxonomy screens -/

/-- `flatDirect_exact`: the route answers on a named taxonomy with an
existential leaf. -/
example : (ELFlatDirect.flatDirect
    ⟨[.subClassOf (.cls "A") (.cls "B"),
      .subClassOf (.cls "B") (.some (.named "r") (.cls "C"))]⟩).isSome = true := by
  decide

/-- `emptyScreen_exact`: the screen accepts an existential-leaf ontology. -/
example : (⟨[.subClassOf (.cls "A") (.some (.named "r") (.cls "B")),
    .declareClass "A"]⟩ : Ontology).axioms.all ELEmptyTaxonomy.screenAxiom = true := by
  simp [ELEmptyTaxonomy.screenAxiom, ELEmptyTaxonomy.Leaf, ELEmptyTaxonomy.Pos]

/-! ## Acyclic NF1 fast path -/

/-- `acyclicNF1_exact`: all hypotheses hold on `2 ⊑ 3 ⊑ 4` (top `0`,
bottom `1`), and the fast path answers. -/
example : (ELAcyclicNF1.acyclicNF1 0 [0, 2, 3, 4] [(2, 3), (3, 4)]).isSome = true ∧
    [0, 2, 3, 4].Nodup ∧ (∀ e ∈ [(2, 3), (3, 4)], e.1 ∈ [0, 2, 3, 4] ∧ e.2 ∈ [0, 2, 3, 4]) ∧
    (0 : Nat) ≠ 1 ∧ (∀ {t : Nat}, ((0 : Nat), t) ∉ [(2, 3), (3, 4)]) ∧
    (∀ {s : Nat}, (s, (1 : Nat)) ∉ [(2, 3), (3, 4)]) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> intro _ <;> simp

/-! ## Sparse-Horn reader -/

/-- `sparseHorn_exact`: a well-formed rule set with a conjunctive rule and an
existential-left rule on which the reader answers. -/
def sh₀ : ELSparseHorn.SH where
  V := [0, 1, 2, 3, 4]
  E := [(0, 1), (0, 2)]
  ex := [(0, 7, 4)]
  horn := [([1, 2], some 3)]
  exr := [(7, 4, 2)]
  mixed := []
  trans := []

example : ELSparseHorn.WF sh₀ ∧ (ELSparseHorn.sparseHorn sh₀).isSome = true := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by decide⟩ <;> simp [ELSparseHorn.InV, sh₀]

/-- `sparseUnion_exact`: a union fragment on which the reader answers and adds
a common-super edge (`2 ≡ 0 ⊔ 1`, `0 ⊑ 3`, `1 ⊑ 3`). -/
def shu₀ : ELSparseHornUnion.SHU where
  V := [0, 1, 2, 3]
  E := [(0, 3), (1, 3)]
  ex := [(2, 5, 0)]
  unions := [(2, [0, 1])]
  trans := [5]

example : ELSparseHornUnion.WF shu₀ ∧
    ∃ rows, ELSparseHornUnion.sparseUnion shu₀ = some rows ∧ 3 ∈ rows 2 := by
  refine ⟨⟨by decide⟩, ?_⟩
  obtain ⟨rows, h⟩ := Option.isSome_iff_exists.mp (show (ELSparseHornUnion.sparseUnion shu₀).isSome = true by decide)
  refine ⟨rows, h, ?_⟩
  have : ((ELSparseHornUnion.sparseUnion shu₀).map fun r => decide (3 ∈ r 2)) = some true := by
    decide
  rw [h] at this
  simpa using this

/-! ## Role-chain elimination and pruning -/

open ContextCalculus.ELRoleMarkers

/-- The hypotheses of `transEncode_entailsSub_iff` hold for `∃0.2 ⊑ 3` with
`0` transitive (marker `4`, top `5`, bottom `6`). -/
def T₀ : Ontology Nat Nat := [.nf7 0 0 0, .nf4 0 2 3]

example : Clause.nf7 0 0 0 ∈ T₀ ∧ Clause.nf4 0 2 3 ∈ T₀ ∧ TransOnlyBelow T₀ 0 ∧
    (∀ t c' d', Clause.nf4 t c' d' ∈ T₀ → (t = 0 ∧ c' = 2 ∧ d' = 3) ∨ Simple T₀ t) ∧
    (∀ cl ∈ T₀, (4 : Nat) ∉ clauseConcepts cl) := by
  refine ⟨by simp [T₀], by simp [T₀], ?_, ?_, ?_⟩
  · intro r s u h _
    simp [T₀] at h
    omega
  · intro t c' d' h
    simp [T₀] at h
    exact Or.inl h
  · intro cl hcl
    simp only [T₀, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;> simp [clauseConcepts]

/-- The rewriting of `T₀` therefore preserves `2 ⊑ 3` (and every other
non-marker subsumption). -/
example : EntailsSub (top := 5) (bottom := 6) T₀ 2 3 ↔
    EntailsSub (top := 5) (bottom := 6) (transEncode T₀ 0 2 3 4) 2 3 :=
  transEncode_entailsSub_iff (by simp [T₀]) (by simp [T₀])
    (by intro r s u h _; simp [T₀] at h; omega)
    (by intro t c' d' h; simp [T₀] at h; exact Or.inl h)
    (by decide) (by decide) (by decide) (by decide)
    (by
      intro cl hcl
      simp only [T₀, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl <;> simp [clauseConcepts])
    (by decide) (by decide)

/-- `prune_vacuous_entailsSub_iff`: role `9` is read (`∃9.2 ⊑ 3`) but never
produced, so it is vacuous. -/
example : Vacuous ([.nf4 9 2 3, .nf3 2 8 3] : Ontology Nat Nat) 9 := by
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl <;> simp [headRoles]

#print axioms derivable_closed_sound
#print axioms owl₀_isEL

end ContextCalculus.ELNonVacuity
