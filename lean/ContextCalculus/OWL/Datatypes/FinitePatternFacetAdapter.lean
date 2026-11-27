import ContextCalculus.OWL.Datatypes.FinitePatternReading
import ContextCalculus.OWL.Datatypes.FinitePatternMembershipCells

/-! Bind signed, parsed source requirements and actual map facets to the
independent supported grammar reading, for every unsupported-source fallback. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading
open CellCompiler

theorem parseRequirements_admitted {sources : List (String × Bool)} {rs : Requirements}
    (h : parseRequirements sources = some rs) :
    ∀ p ∈ sources, admitted p.1 = true := by
  induction sources generalizing rs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨source,positive⟩
    cases hp : parse source with
    | none => simp [parseRequirements,hp] at h
    | some e =>
      cases hr : parseRequirements rest with
      | none => simp [parseRequirements,hp,hr] at h
      | some tail =>
        intro p hm
        rcases List.mem_cons.1 hm with rfl | hm
        · simp [admitted,hp]
        · exact ih (rs := tail) hr p hm

theorem parseRequirements_meaning (fallback : String → String → Prop)
    {sources : List (String × Bool)} {rs : Requirements}
    (h : parseRequirements sources = some rs) (s : String) :
    (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ↔
      (∀ p ∈ sources, reading fallback p.1 s ↔ p.2 = true) := by
  induction sources generalizing rs with
  | nil => simp only [parseRequirements,Option.some.injEq] at h; subst rs; simp
  | cons p rest ih =>
    rcases p with ⟨source,positive⟩
    cases hp : parse source with
    | none => simp [parseRequirements,hp] at h
    | some e =>
      cases hr : parseRequirements rest with
      | none => simp [parseRequirements,hp,hr] at h
      | some tail =>
        simp [parseRequirements,hp,hr] at h
        subst rs
        simp only [List.forall_mem_cons]
        rw [ih hr,reading_of_parse fallback hp]
        have he : s ∈ stringLanguage e.branches ↔ e.denote s.toList := e.branches_correct s.toList
        exact and_congr (iff_congr he Iff.rfl) Iff.rfl

theorem rejected_requirement {sources : List (String × Bool)}
    (h : ∃ p ∈ sources, parse p.1 = none) : parseRequirements sources = none := by
  cases hp : parseRequirements sources with
  | none => rfl
  | some rs =>
    obtain ⟨p,hm,hn⟩ := h
    have ha := parseRequirements_admitted hp p hm
    simp [admitted,hn] at ha

theorem facetSem_pattern (fallback : String → String → Prop) (k : Kind)
    (hk : stringish k = true) (source : String) :
    facetSem (reading fallback) k (Parse.xsdNs ++ "pattern") (some (.str source none)) =
      some (fun v => ∃ s, strPart v = some s ∧ reading fallback source s) := by
  simp [facetSem,boundFacet,lengthFacet,hk]

theorem map_pattern_of_parse (fallback : String → String → Prop) {t : IRI} {k : Kind}
    (hk : kindOf t = some k) (hs : stringish k = true) {literal : Literal} {source : String}
    (hl : litVal literal = some (.str source none)) {e : Expr} (hp : parse source = some e) :
    (datatypeMap fallback).facet t (Parse.xsdNs ++ "pattern") literal =
      some (fun v => ∃ s, strPart v = some s ∧ e.denote s.toList) := by
  simp only [datatypeMap,owl2MapP,hk,hl]
  rw [facetSem_pattern fallback k hs source]
  congr 1
  funext v
  apply propext
  exact exists_congr fun s => and_congr_right fun _ => reading_of_parse fallback hp s

end ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.parseRequirements_admitted
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.parseRequirements_meaning
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.rejected_requirement
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.map_pattern_of_parse
