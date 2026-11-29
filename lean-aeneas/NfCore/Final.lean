import NfCore.Exact

/-!
# Exactness of the normal forms for a source the recogniser classifies

`items_exact`: if every source clause has a recogniser item among `ps`
(`classifyClause`) and every item comes from a source clause, the items emit
`Emit` lists, the pairing satisfies `PairOK`, and the item concepts are
`Named`, then the EL ontology `ont` has exactly the source's entailments
between named concepts (`Source.Entails` of the recogniser copy, which is
`KMCommonRoutingSource.Entails`, `ELCommonSourceRecognizerCopyLink`) and is
inconsistent exactly when the source is.
-/

namespace NfCore

open ContextCalculus ContextCalculus.CheckerTerm
open ContextCalculus.ELCommonSourceRecognizerCopy
open ContextCalculus.ELCommonSourceRecognizerCopy.Source

theorem src_valid_iff {src : List FCL} {items : List ParsedItem}
    (hsrc : ∀ c ∈ src, ∃ it ∈ items, classifyClause c = some it)
    (hits : ∀ it ∈ items, ∃ c ∈ src, classifyClause c = some it)
    {D : Type} (M : TModel D) :
    (∀ c ∈ src, valid M c) ↔ ∀ it ∈ items, satParsedItem M it := by
  constructor
  · intro h it hit
    obtain ⟨c, hc, hcl⟩ := hits it hit
    exact ((classifyClause_evidence hcl).valid_iff M).mp (h c hc)
  · intro h c hc
    obtain ⟨it, hit, hcl⟩ := hsrc c hc
    exact ((classifyClause_evidence hcl).valid_iff M).mpr (h it hit)

theorem items_exact {A : List Nat → Nat} (hA : Function.Injective A) (hA2 : ∀ p, 2 ≤ A p)
    {ps : List (ParsedItem × Ab)} {nf3 : List T3} {nf5p : List Nat} {src : List FCL}
    (hE : ∀ q ∈ ps, Emit A q.1 q.2)
    (hP : PairOK (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills nf3 nf5p)
    (hN : ∀ it ∈ ps.map Prod.fst, ∀ c ∈ itemConcepts it, Named A c)
    (hsrc : ∀ c ∈ src, ∃ it ∈ ps.map Prod.fst, classifyClause c = some it)
    (hits : ∀ it ∈ ps.map Prod.fst, ∃ c ∈ src, classifyClause c = some it) :
    (∀ a b, Named A a → Named A b →
      (Entails src a b ↔ ELCompletion.EntailsSub (top := 0) (bottom := 1)
        (ont (Ab.sum (ps.map Prod.snd)) nf3 nf5p) a b)) ∧
    ((∀ (D : Type) [Nonempty D] (M : TModel D), (∀ c ∈ src, valid M c) → False) ↔
      ELCompletion.Unsatisfiable (top := 0) (bottom := 1) (ont (Ab.sum (ps.map Prod.snd)) nf3 nf5p)) := by
  refine ⟨fun a b ha hb => ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro D I hI x hx
    let M := modelOf I (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills x
    have hv := (src_valid_iff hsrc hits M).mpr (sem_models hE hP I hI x)
    exact h D M hv x hx
  · intro D M hM x hx
    have hI := sem_interp hA hA2 hE hP hN M ((src_valid_iff hsrc hits M).mp hM)
    exact (interp_named hb x).mp (h (interpOf A M) hI x ((interp_named ha x).mpr hx))
  · intro D inst I hI
    obtain ⟨x⟩ := inst
    let M := modelOf I (Ab.sum (ps.map Prod.snd)).roles (Ab.sum (ps.map Prod.snd)).fills x
    exact @h D ⟨x⟩ M ((src_valid_iff hsrc hits M).mpr (sem_models hE hP I hI x))
  · intro D inst M hM
    exact @h D inst (interpOf A M) (sem_interp hA hA2 hE hP hN M ((src_valid_iff hsrc hits M).mp hM))

end NfCore
