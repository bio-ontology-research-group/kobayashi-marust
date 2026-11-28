import ContextCalculus.ELWorklist
import ContextCalculus.OWLFrontend.ELTranslateCorrect
import ContextCalculus.ELCommonSourceRecognizer

/-!
# End-to-end exactness of the ELC algorithm

Two source languages feed the worklist of `ELWorklist`:

1. **OWL EL** (`OWL.Ontology.isEL`): `translateEL` normalizes the OWL source
   into NF1–NF7 (structural transformation with fresh definers, n-ary
   intersections through binary chains, role chains split through fresh
   roles); `translateEL_correct` proves named subsumption preserved and
   reflected under the OWL 2 direct semantics.
2. **Frontend clauses** (`List FCL`, the common routing source, which carries
   the Rust frontend's JSON clauses): `recognizeEL` reads the clause shapes
   that Rust `to_nf` accepts back into NF1–NF7, pairing the two Skolem halves
   of an existential and expanding n-ary conjunctions through fresh
   auxiliaries; `recognizeEL_entails_iff` and `recognizeEL_unsat_iff` prove the
   reading exact.

Composed with the worklist (`ELWorklist.classify`, proved terminating and
exact with no runtime check), the published rows equal the semantic
classification of the source.
-/

namespace ContextCalculus.ELAlgorithm

open ContextCalculus
open ContextCalculus.OWLFrontend
open ContextCalculus.ELWorklist

/-! ## OWL EL source -/

/-- Index facts of the OWL EL translation: `top ≠ bottom`, and no requested
name is translated to `bottom`. -/
theorem translateEL_indices {O : OWL.Ontology} {requested : List OWL.IRI} {T : ELTranslation}
    (h : translateEL O requested = some T) :
    T.top ≠ T.bottom ∧ ∀ i, i < T.named.length → i ≠ T.bottom := by
  unfold translateEL at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨_, hSwf, _, hStop, hSbot, hSidx⟩ := EL.start_spec O requested
    have hLe := EL.foldl_trans_le O.axioms
      (EL.setTopBottom (O.axioms.foldl EL.scanAxiom (EL.internRequested requested {} []).1))
    refine ⟨?_, ?_⟩
    · simp only [EL.run]
      rw [hLe.top, hLe.bottom]
      intro heq
      rw [heq, hSbot] at hStop
      cases hStop
    · intro i hi heq
      simp only [EL.run] at hi heq
      rw [hLe.bottom] at heq
      subst heq
      have hc := hSwf.cmap _ _ (hSidx _ hi)
      rw [hSbot] at hc
      cases hc
  · cases h

/-- The OWL EL classification procedure: translate, saturate with the
worklist over the requested names, publish one row per requested index. -/
def owlELClassify (O : OWL.Ontology) (requested : List OWL.IRI) :
    Option (ELTranslation × WS) :=
  (translateEL O requested).map fun T =>
    (T, classify T.top T.bottom (List.range T.named.length) T.ontology)

/-- The published bit `named[i] ⊑ named[j]`. -/
def owlELBit (T : ELTranslation) (i j : Nat) : Bool :=
  readSub (inconsistent T.top T.bottom (List.range T.named.length) T.ontology) T.top T.bottom
    (row T.top (classify T.top T.bottom (List.range T.named.length) T.ontology).facts i) i j

/-- **End-to-end exactness on OWL EL.** For every OWL EL ontology the
procedure publishes, and every published bit between requested classes is
OWL 2 direct-semantics subsumption. -/
theorem owlELClassify_exact {O : OWL.Ontology} {requested : List OWL.IRI}
    {T : ELTranslation} {ws : WS} (h : owlELClassify O requested = some (T, ws)) :
    T.named = requested.eraseDups ∧
      ws = classify T.top T.bottom (List.range T.named.length) T.ontology ∧
      ∀ i j (hi : i < T.named.length) (hj : j < T.named.length),
        (owlELBit T i j = true ↔ OWL.EntailsSub O T.named[i] T.named[j]) := by
  unfold owlELClassify at h
  rcases hT : translateEL O requested with _ | T'
  · simp [hT] at h
  · simp only [hT, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨translateEL_named hT, rfl, ?_⟩
    intro i j hi hj
    rw [translateEL_correct hT i j hi hj]
    exact readSub_iff (ELReference.mem_universe_of_named (List.mem_range.mpr hi)) j

theorem owlELClassify_isSome {O : OWL.Ontology} (requested : List OWL.IRI)
    (hEL : O.isEL = true) : (owlELClassify O requested).isSome = true := by
  simp [owlELClassify, translateEL_isSome hEL]

/-- **Unsatisfiable classes** (probe reading): if a requested IRI `Q` is not
mentioned by the ontology, the bit `named[i] ⊑ Q` is OWL unsatisfiability of
`named[i]`. -/
theorem owlELClassify_unsat {O : OWL.Ontology} {requested : List OWL.IRI}
    {T : ELTranslation} {ws : WS} (h : owlELClassify O requested = some (T, ws))
    {i q : Nat} (hi : i < T.named.length) (hq : q < T.named.length)
    (hfresh : ¬ O.mentionsClass T.named[q]) (hne : T.named[i] ≠ T.named[q]) :
    owlELBit T i q = true ↔ OWL.Unsatisfiable O T.named[i] := by
  rw [((owlELClassify_exact h).2.2 i q hi hq), OWL.unsatisfiable_iff_entailsSub_fresh hfresh hne]

/-- **Inconsistency** (probe reading): with two distinct requested IRIs the
ontology does not mention, their bit is OWL inconsistency. -/
theorem owlELClassify_inconsistent {O : OWL.Ontology} {requested : List OWL.IRI}
    {T : ELTranslation} {ws : WS} (h : owlELClassify O requested = some (T, ws))
    {p q : Nat} (hp : p < T.named.length) (hq : q < T.named.length)
    (hpf : ¬ O.mentionsClass T.named[p]) (hqf : ¬ O.mentionsClass T.named[q])
    (hne : T.named[p] ≠ T.named[q]) :
    owlELBit T p q = true ↔ OWL.Inconsistent O := by
  rw [((owlELClassify_exact h).2.2 p q hp hq), OWL.inconsistent_iff_entailsSub_fresh hpf hqf hne]

/-! ## Frontend clause source -/

open ContextCalculus.CheckerTerm
open ContextCalculus.KMCommonRoutingSource
open ContextCalculus.ELCommonSourceRecognizer

/-- The clause-level procedure: recognize the EL clause shapes (Rust
`to_nf`), saturate with the worklist, publish rows and the flag. -/
def clauseELClassify (named : List Nat) (source : List CheckerTerm.FCL) :
    Option (RecognizedEL × WS) :=
  (recognizeEL named source).map fun R => (R, classify R.top R.bottom named R.ontology)

/-- The published bit `sub ⊑ sup` of the clause-level procedure. -/
def clauseELBit (named : List Nat) (R : RecognizedEL) (sub sup : Nat) : Bool :=
  readSub (inconsistent R.top R.bottom named R.ontology) R.top R.bottom
    (row R.top (classify R.top R.bottom named R.ontology).facts sub) sub sup

/-- **End-to-end exactness on frontend clauses.** Whenever the recognizer
accepts the clause source, every published bit between requested names is
entailment by the source clauses, and the flag is source inconsistency. -/
theorem clauseELClassify_exact {named : List Nat} {source : List CheckerTerm.FCL}
    {R : RecognizedEL} {ws : WS} (h : clauseELClassify named source = some (R, ws)) :
    ws = classify R.top R.bottom named R.ontology ∧
      (∀ {sub sup}, sub ∈ named → sup ∈ named →
        (clauseELBit named R sub sup = true ↔ Entails source sub sup)) ∧
      (inconsistent R.top R.bottom named R.ontology = true ↔
        ∀ (Domain : Type) [Nonempty Domain] (model : TModel Domain),
          (∀ clause ∈ source, valid model clause) → False) := by
  unfold clauseELClassify at h
  rcases hR : recognizeEL named source with _ | R'
  · simp [hR] at h
  · simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, ?_⟩
    · intro sub sup hsub hsup
      rw [recognizeEL_entails_iff named source _ hR hsub hsup]
      exact readSub_iff (ELReference.mem_universe_of_named hsub) sup
    · rw [recognizeEL_unsat_iff named source _ hR]
      exact inconsistent_iff

#print axioms translateEL_indices
#print axioms owlELClassify_exact
#print axioms owlELClassify_isSome
#print axioms owlELClassify_unsat
#print axioms owlELClassify_inconsistent
#print axioms clauseELClassify_exact

end ContextCalculus.ELAlgorithm
