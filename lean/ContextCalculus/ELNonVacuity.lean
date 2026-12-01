import ContextCalculus.ELKMClausifyTotal
import ContextCalculus.ELRoleMarkers
import ContextCalculus.ELRoleAutomatonComplete
import ContextCalculus.ELFrontendPasses
import ContextCalculus.ELSparseHornNominal
import ContextCalculus.ELSparseHornUnion
import ContextCalculus.ELSparseHornABox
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

/-- `sparseHornABox_consistent`, `sparseHornABox_exact`: the reader answers
on `sh₀` with the assertion `i : 1`, whose closure is `{1}`; with the C5
input (`i : 0`, `i : 1`, `0 ⊓ 1 ⊑ 2`, `2 ⊓ 0 ⊑ ⊥`, inconsistent) it declines,
because the closure now contains `2`. -/
example : (ELSparseHorn.sparseHornABox sh₀ ⟨[(9, 1)], []⟩).isSome = true := by decide

def shC5 : ELSparseHorn.SH where
  V := [0, 1, 2]
  E := []
  ex := []
  horn := [([0, 1], some 2), ([2, 0], none)]
  exr := []
  mixed := []
  trans := []

example : ELSparseHorn.WF shC5 ∧
    (ELSparseHorn.sparseHornABox shC5 ⟨[(9, 0), (9, 1)], []⟩).isNone = true ∧
    (ELSparseHorn.sparseHorn shC5).isSome = true := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by decide, by decide⟩ <;> simp [ELSparseHorn.InV, shC5]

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


/-! ## Role automata (`ELRoleAutomaton`) -/

section Automaton

open ContextCalculus.ELRoleAutomaton ContextCalculus.ELRoleMarkers

/-- Transitive role `0` with consumer `∃0.(0,2) ⊑ (0,3)`; ordinary concepts
are `(0, n)`, the markers of gadget `i` are `(i + 1, q)`. -/
def A₀ : Ontology (Nat × Nat) Nat := [.nf7 0 0 0, .nf4 0 (0, 2) (0, 3)]

/-- The automaton `0 -0-> 1`, `1 →ε 0` for `0⁺` (Rust's unfolding of a
transitive role: one letter and the ε-move back to the entry). -/
def nfa₀ : NFA Nat := ⟨[(0, 0, 1)], [(1, 0)], 0, 1⟩

def gad₀ : Gadget (Nat × Nat) Nat := ⟨nfa₀, 0, (0, 2), [(0, 3)]⟩

def unmark₀ (k : Nat × Nat) : Option (Nat × Nat) := if k.1 = 0 then none else some (k.1 - 1, k.2)

theorem nfa₀_sound : ∀ q w q', Acc nfa₀ q w q' → q' = 1 →
    (q = 0 → Below A₀ w 0) ∧ (q = 1 → w = [] ∨ Below A₀ w 0) := by
  intro q w q' h
  induction h with
  | nil q => intro hq; subst hq; exact ⟨by omega, fun _ => Or.inl rfl⟩
  | eps he _ ih =>
      intro hq
      simp only [nfa₀, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨by omega, fun _ => Or.inr ((ih hq).1 rfl)⟩
  | @move q q2 q' r w hm _ ih =>
      intro hq
      simp only [nfa₀, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      refine ⟨fun _ => ?_, by omega⟩
      rcases (ih hq).2 rfl with rfl | hb
      · exact Below.base 0
      · exact Below.chain (w1 := [0]) (by simp [A₀]) (Below.base 0) hb

theorem nfa₀_cover : ∀ w t, Below A₀ w t → t = 0 → AccO A₀ nfa₀ 0 w 1 := by
  intro w t h
  induction h with
  | base r => intro hr; subst hr; exact AccO.move (by simp [nfa₀]) (SubStar.refl 0) (AccO.nil 1)
  | sub h6 _ _ => simp [A₀] at h6
  | chain h7 _ _ ih1 ih2 =>
      intro ht
      simp only [A₀, List.mem_cons, Clause.nf7.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at h7
      obtain ⟨rfl, rfl, rfl⟩ := h7
      exact accO_append (ih1 rfl) (AccO.eps (by simp [nfa₀]) (ih2 rfl))
  | refl hr => simp [A₀] at hr

/-- All hypotheses of `automatonEncode_entailsSub_iff` hold for `A₀`: the
rewritten ontology (composition dropped, five marker clauses added) has the
same subsumptions between ordinary concepts. -/
example : EntailsSub (top := (0, 5)) (bottom := (0, 6)) A₀ (0, 2) (0, 3) ↔
    EntailsSub (top := (0, 5)) (bottom := (0, 6))
      ([.nf4 0 (0, 2) (0, 3)] ++ familyClauses (fun i q => (i + 1, q)) (fun _ => gad₀) [0])
      (0, 2) (0, 3) :=
  automatonEncode_entailsSub_iff (unmark := unmark₀) (by intro i q; simp [unmark₀])
    (by decide) (by decide)
    (by intro cl h; simp [A₀] at h ⊢; exact Or.inr h)
    (by intro cl h hk; simp only [A₀, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simp [Kept] at hk
        · simp)
    (by intro r s h; simp [A₀] at h)
    (by intro r h; simp [A₀] at h)
    (by intro cl h k hk; simp only [A₀, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp only [clauseConcepts, List.mem_cons, List.not_mem_nil,
          or_false] at hk <;> rcases hk with rfl | rfl <;> rfl)
    (by intro i _; simp [gad₀, unmark₀])
    (by intro i _; exact runSound_of_words fun w hw => (nfa₀_sound _ _ _ hw rfl).1 rfl)
    (by intro i _ d hd; simp [gad₀] at hd; subst hd; simp [A₀, gad₀])
    (by
      intro t c d h
      simp only [A₀, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Clause.nf4.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨0, by simp, rfl, rfl, by simp [gad₀],
        fun w hw => nfa₀_cover w 0 hw rfl⟩)
    (by decide) (by decide)

/-- `unfold_runSound`: tables read off an ontology with a sub-role `1 ⊑ 0`, a
chain `2 ∘ 3 ⊑ 0` and transitivity of `0` (`TablesOf` holds), and Rust's
unfolding then yields a non-empty automaton. -/
def RB₀ : Ontology (Nat × Nat) Nat := [.nf6 1 0, .nf7 2 3 0, .nf7 0 0 0]

def tab₀ : RoleTables Nat :=
  ⟨fun u => if u = 0 then [1] else [], fun u => if u = 0 then [(2, 3)] else [],
    fun u => u = 0 || u = 1, fun u => u = 0⟩

theorem tab₀_ok : TablesOf tab₀ RB₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h; by_cases hu : u = 0 <;> simp_all [tab₀, RB₀]
  · intro u r s h; by_cases hu : u = 0 <;> simp_all [tab₀, RB₀]
  · intro u h; simp_all [tab₀, RB₀]

example : (roleNFA tab₀ 3 0).moves.length = 4 := by decide

example (c : Nat × Nat) : RunSound RB₀ ⟨roleNFA tab₀ 3 0, 0, c, []⟩ :=
  unfold_runSound tab₀_ok 3 0 c []

/-- `unfold_complete` and `unfold_runSound'` on the C10 input: `u ≡ v`
(roles `0`, `1`, two inclusions), `u ∘ p ⊑ u`, `v ∘ q ⊑ v` (`p = 2`,
`q = 3`). Over the representative `0` of `{0, 1}` the tables are complete
and sound, the unfolding is not cut off, and the word `u p q` is accepted. -/
def RC : Ontology (Nat × Nat) Nat := [.nf6 0 1, .nf6 1 0, .nf7 0 2 0, .nf7 1 3 1]

def ρC (r : Nat) : Nat := if r = 1 then 0 else r

def tabC : RoleTables Nat :=
  ⟨fun _ => [], fun u => if u = 0 then [(0, 2), (0, 3)] else [], fun u => u = 0 || u = 1,
    fun _ => false⟩

theorem rc_subStar {x y : Nat} (h : SubStar RC x y) : x = 0 ∨ x = 1 → y = 0 ∨ y = 1 := by
  induction h with
  | refl => exact id
  | step h6 _ ih =>
      intro _
      apply ih
      simp only [RC, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Clause.nf6.injEq] at h6
      omega

theorem tabC_complete : TablesComplete tabC RC ρC where
  rep t := by
    by_cases h : t = 1
    · subst h; exact SubStar.step (t := 0) (by simp [RC]) (SubStar.refl _)
    · simp only [ρC, h, if_false]; exact SubStar.refl _
  simple r h := by
    intro r' s u h7 hs
    have hr : ¬ (r = 0 ∨ r = 1) := by
      intro hr; rcases hr with rfl | rfl <;> simp [ρC, tabC] at h
    simp only [RC, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Clause.nf7.injEq] at h7
    exact hr (rc_subStar hs (by rcases h7 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp))
  sub r s h6 hne _ := by
    simp only [RC, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      Clause.nf6.injEq] at h6
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ρC] at hne
  chain r s t h7 _ := by
    simp only [RC, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Clause.nf7.injEq] at h7
    rcases h7 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [ρC, tabC]
  trans r s t h7 h1 h2 := by
    simp only [RC, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Clause.nf7.injEq] at h7
    rcases h7 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [ρC] at h1 h2

theorem tabC_sound : TablesSound tabC RC := by
  intro D top bot I hI
  have h01 := hI _ (show Clause.nf6 0 1 ∈ RC by simp [RC])
  have h10 := hI _ (show Clause.nf6 1 0 ∈ RC by simp [RC])
  have h020 := hI _ (show Clause.nf7 0 2 0 ∈ RC by simp [RC])
  have h131 := hI _ (show Clause.nf7 1 3 1 ∈ RC by simp [RC])
  simp only [satClause] at h01 h10 h020 h131
  refine ⟨fun u v hv => by simp [tabC] at hv, fun u r s hrs => ?_, fun u hu => by simp [tabC] at hu⟩
  by_cases hu : u = 0
  · subst hu
    simp only [tabC, if_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrs
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h020
    · exact fun x z y h1 h2 => h10 x y (h131 x z y (h01 x z h1) h2)
  · simp [tabC, hu] at hrs

theorem tabC_noCut : NoCut tabC 3 [] (ρC 0) := by
  simp [NoCut, tabC, ρC]

example : Below RC [0, 2, 3] 0 ∧ AccO RC (roleNFA tabC 3 (ρC 0)) 0 [0, 2, 3] 1 := by
  have hb : Below RC [0, 2, 3] 0 :=
    Below.sub (show Clause.nf6 1 0 ∈ RC by simp [RC])
      (Below.chain (w1 := [0, 2]) (w2 := [3]) (show Clause.nf7 1 3 1 ∈ RC by simp [RC])
        (Below.sub (show Clause.nf6 0 1 ∈ RC by simp [RC])
          (Below.chain (w1 := [0]) (w2 := [2]) (show Clause.nf7 0 2 0 ∈ RC by simp [RC])
            (Below.base 0) (Below.base 2)))
        (Below.base 3))
  exact ⟨hb, unfold_complete tabC_complete tabC_noCut hb⟩

example (c : Nat × Nat) : RunSound RC ⟨roleNFA tabC 3 (ρC 0), ρC 0, c, []⟩ :=
  unfold_runSound' tabC_sound 3 (ρC 0) c []

/-- `elideWriteOnly_entailsSub_iff`: role `9` (the top role) occurs only as the
super-role of `1 ⊑ 9`. -/
example : ELFrontendPasses.WriteOnly ([.nf6 1 9, .nf4 1 2 3, .nf3 2 1 3] : Ontology Nat Nat) 9 := by
  intro cl hcl hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl <;> simp_all [ELFrontendPasses.rolesOf, ELFrontendPasses.intoRole]

/-- `nominal_inert`: an existential-free rule set `0 ⊑ 1`, `0 ⊓ 1 ⊑ 2` with
the nominal class `0`, whose closure fires no headless rule. -/
example : ELSparseHorn.NoEx ⟨[0, 1, 2], [(0, 1)], [], [([0, 1], some 2)], [], [], []⟩ ∧
    ¬ ELSparseHorn.Clash ⟨[0, 1, 2], [(0, 1)], [], [([0, 1], some 2)], [], [], []⟩
      (ELSparseHorn.cl ⟨[0, 1, 2], [(0, 1)], [], [([0, 1], some 2)], [], [], []⟩ (· = 0)) :=
  ⟨⟨rfl, rfl, by simp⟩, by simp [ELSparseHorn.Clash]⟩

end Automaton

#print axioms derivable_closed_sound
#print axioms owl₀_isEL

end ContextCalculus.ELNonVacuity
