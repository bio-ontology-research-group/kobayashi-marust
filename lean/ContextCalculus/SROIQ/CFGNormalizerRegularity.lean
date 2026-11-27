import ContextCalculus.SROIQ.CFGNormalizerTranslation
import ContextCalculus.SROIQ.CFGNormalizerCoverage

/-! Universal structural admission through the actual production source
normalizer. This is deliberately not a theorem of StrongGeneral.Admitted or
of terminating complete reasoning over the admitted grammar languages. -/
namespace ContextCalculus.SROIQ.CFG.Normalizer
open ContextCalculus.OWL ContextCalculus.OWLFrontend

/-- The existing source-normalization sequence and its actual regularity check,
stopping before any role-language automaton or consistency search. -/
def normalizedRegular (O : OWL.Ontology) : Bool :=
  match translateSHOIQD (roleOff O) [] with
  | none => false
  | some T => match roleCls T O with
    | none => false
    | some E => Proc.regularB (SRIQD.objPart (SRIQN.dbase
        (dosnC T (SHOIQ.nomNames (roleOff O) []) E)))

theorem source_normalized_regular {t k : Nat}
    (O : SRIQ.Ontology (Fin 4) (Fin (roleCount t k))) (hO : Shaped O) :
    normalizedRegular (Source.declaredOntology O) = true := by
  letI : NeZero (roleCount t k) := ⟨by unfold roleCount; omega⟩
  have hs := roleOff_isSHOIQDKB (Source.declared_allowed O)
  obtain ⟨T,hT⟩ := Option.isSome_iff_exists.1 (translateSHOIQD_isSome hs [])
  obtain ⟨b,hb,hr,_,hd⟩ := nominal_decode O hT
  obtain ⟨E,hE⟩ := roleCls_exists hT hr
  have he := extracted_roles_decode hb hr O hE
  have hdecode : ChainDecode O (SRIQD.objPart (SRIQN.dbase
      (dosnC T (SHOIQ.nomNames (roleOff (Source.declaredOntology O)) []) E))) (decodeFin b) := by
    rw [dbase_dosnC]
    simp only [SRIQD.objPart,List.filterMap_append,List.filterMap_map,Function.comp_def,SRIQD.toObj,List.filterMap_some]
    intro body S hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hd body S hc
    · exact he body S hc
  have hok := regularB_decode (decodeFin_flip b) hdecode hO
  simpa only [normalizedRegular,hT,hE] using hok

theorem reduction_shaped {t k : Nat} (rs : List (Rule t k)) (a b : Fin k) :
    Shaped (reduction rs a b) := by
  intro body R hc
  rcases List.mem_append.1 hc with hc | hc
  · exact roleOntology_shaped rs body R hc
  · simp only [constraints,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at hc
    rcases hc with hc | ⟨x,_,hx⟩
    · rcases hc with h | h | h | h | h <;> cases h
    · cases hx

/-- Every finite grammar pair passes the actual source normalizer and its exact
current regularity check, without a fuel, size, grammar-shape or lookup premise. -/
theorem grammar_pair_normalized_regular {t k l : Nat}
    (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    normalizedRegular (Source.declaredOntology
      (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b))) = true :=
  source_normalized_regular _ (reduction_shaped _ _ _)

/-- Structural admission and the original source semantics of the reduction,
combined without any assumption that the later consistency procedure answers. -/
theorem grammar_pair_source_boundary (DM : OWL.DatatypeMap) {t k l : Nat}
    (rs : List (Rule t k)) (ss : List (Rule t l)) (a : Fin k) (b : Fin l) :
    let O := Source.declaredOntology
      (reduction (pairRules rs ss) (Fin.castAdd l a) (Fin.natAdd k b))
    O.isSROIQDKB = true ∧ normalizedRegular O = true ∧
    ((∃ (D : Type), Nonempty D ∧ ∃ I : OWL.Interp DM D, OWL.Model O I) ↔
      ∀ w, ¬ (w ∈ (grammar rs a).language ∧ w ∈ (grammar ss b).language)) :=
  ⟨Source.declared_allowed _,grammar_pair_normalized_regular rs ss a b,
    Source.pair_declared_source_iff DM rs ss a b⟩

end ContextCalculus.SROIQ.CFG.Normalizer
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.source_normalized_regular
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.grammar_pair_normalized_regular
#print axioms ContextCalculus.SROIQ.CFG.Normalizer.grammar_pair_source_boundary
