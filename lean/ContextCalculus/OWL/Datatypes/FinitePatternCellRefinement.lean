import ContextCalculus.OWL.Datatypes.FinitePatternFacetAdapter
import ContextCalculus.OWL.Datatypes.StringProfilePatternCells
import ContextCalculus.OWL.Datatypes.CellsSpec

/-! Refine actual production cell fibers by source-pattern truth bits. Coverage
and disjointness hold on every old fiber; exact executable cardinality is proved
here for existing strR cells, with their exact-length or unbounded-tail index.
No production BAtom/Cell ABI, checker or forall-pat OracleSpec is changed. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading
open StringRefinement
open StringRefinement.CharacterPartition (parsedProfileSize profileSize)
open CellCompiler

variable {n : Nat}

def valueMatches (fallback : String → String → Prop) (source : String) (v : Val) : Prop :=
  ∃ s, strPart v = some s ∧ reading fallback source s

def fiber (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) (c : Cell) (bits : Fin n → Bool) : Set Val :=
  {v | cellOf as v = c ∧ ∀ i, valueMatches fallback (sources i) v ↔ bits i = true}

theorem fiber_cover (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) (c : Cell) (v : Val) :
    cellOf as v = c ↔ ∃ bits, v ∈ fiber fallback as sources c bits := by
  classical
  constructor
  · intro hc
    exact ⟨fun i => decide (valueMatches fallback (sources i) v),hc,fun _ => by simp⟩
  · rintro ⟨_,h⟩; exact h.1

theorem fiber_disjoint (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) {c d : Cell} {bits other : Fin n → Bool}
    (hne : c ≠ d ∨ bits ≠ other) :
    Disjoint (fiber fallback as sources c bits) (fiber fallback as sources d other) := by
  apply Set.disjoint_left.2
  intro v hv hw
  have hc : c = d := hv.1.symm.trans hw.1
  have hb : bits = other := by
    funext i
    apply Bool.eq_iff_iff.2
    exact (hv.2 i).symm.trans (hw.2 i)
  rcases hne with h | h
  · exact h hc
  · exact h hb

def sourceRow (sources : Fin n → String) (bits : Fin n → Bool) : List (String × Bool) :=
  (List.finRange n).map fun i => (sources i,bits i)

theorem sourceRow_meaning (fallback : String → String → Prop) (sources : Fin n → String)
    (bits : Fin n → Bool) (s : String) :
    (∀ p ∈ sourceRow sources bits, reading fallback p.1 s ↔ p.2 = true) ↔
      ∀ i, reading fallback (sources i) s ↔ bits i = true := by
  simp [sourceRow]

def cellBounds (as : List BAtom) : Option Nat → List (Fin 3 × Nat)
  | some m => [(0,m)]
  | none => [(1,lengthLimit as)]

theorem cellBounds_correct (as : List BAtom) (len : Option Nat) (h : len ∈ lengthCells as) (m : Nat) :
    lengthCell as m = len ↔ ∀ b ∈ cellBounds as len, lengthRel b.1 m b.2 := by
  cases len with
  | none => simp [cellBounds,lengthCell_none,lengthRel]
  | some k =>
    have hk : k < lengthLimit as := by simpa [lengthCells] using h
    simp [cellBounds,lengthCell_some,hk,lengthRel]

theorem strR_fiber (as : List BAtom) (level : Fin 7) (len : Option Nat)
    (h : len ∈ lengthCells as) :
    {v | cellOf as v = .strR level len} =
      {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
        profile s.toList = level ∧ lengthCell as s.length = len ∧
        ¬ ∃ w ∈ otherPts as, toVal w = v} := by
  have hc : Cell.strR level len ∈ restCells as := (strR_mem_restCells as level len).2 h
  ext v
  rw [Set.mem_setOf_eq,cellOf_eq_rest_iff hc]
  simp only [restCell_strR_iff,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp,⟨s,rfl,hx,hprofile,hl⟩,_⟩
    exact ⟨s,rfl,hx,hprofile,hl,by simpa only [string_allPts_iff] using hp⟩
  · rintro ⟨s,rfl,hx,hprofile,hl,hp⟩
    exact ⟨by simpa only [string_allPts_iff] using hp,
      ⟨s,rfl,hx,hprofile,hl⟩,(by intro x h; cases h),rfl⟩

def strRSize (as : List BAtom) (sources : Fin n → String) (bits : Fin n → Bool)
    (level : Fin 7) (len : Option Nat) : Option (Option Nat) :=
  if len ∈ lengthCells as then
    parsedProfileSize (sourceRow sources bits) level (cellBounds as len) (otherPts as)
  else none

theorem strRSize_correct (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) (bits : Fin n → Bool) (level : Fin 7) (len : Option Nat)
    (hlen : len ∈ lengthCells as) {rs : Requirements}
    (hparse : parseRequirements (sourceRow sources bits) = some rs) :
    strRSize as sources bits level len = some (profileSize rs level (cellBounds as len) (otherPts as)) ∧
      (fiber fallback as sources (.strR level len) bits).encard =
        (profileSize rs level (cellBounds as len) (otherPts as)).elim ⊤ (fun k => (k : ENat)) := by
  refine ⟨by simp [strRSize,hlen,StringRefinement.CharacterPartition.parsedProfileSize,hparse],?_⟩
  have he : fiber fallback as sources (.strR level len) bits =
      {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧ profile s.toList = level ∧
        (∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) ∧
        (∀ b ∈ cellBounds as len, lengthRel b.1 s.length b.2) ∧
        ¬ ∃ point ∈ otherPts as, toVal point = v} := by
    ext v
    change (v ∈ {v | cellOf as v = .strR level len} ∧ _) ↔ _
    rw [strR_fiber as level len hlen]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨s,rfl,hx,hprofile,hl,hp⟩,hs⟩
      refine ⟨s,rfl,hx,hprofile,?_,(cellBounds_correct as len hlen _).1 hl,hp⟩
      apply (parseRequirements_meaning fallback hparse s).2
      apply (sourceRow_meaning fallback sources bits s).2
      simpa [valueMatches,strPart] using hs
    · rintro ⟨s,rfl,hx,hprofile,hr,hl,hp⟩
      refine ⟨⟨s,rfl,hx,hprofile,(cellBounds_correct as len hlen _).2 hl,hp⟩,?_⟩
      have hs := (sourceRow_meaning fallback sources bits s).1
        ((parseRequirements_meaning fallback hparse s).1 hr)
      simpa [valueMatches,strPart] using hs
  rw [he]
  exact StringRefinement.CharacterPartition.profileSize_correct rs (parseRequirements_supported hparse)
    level (cellBounds as len) (otherPts as)

theorem strRSize_rejected (as : List BAtom) (sources : Fin n → String) (bits : Fin n → Bool)
    (level : Fin 7) (len : Option Nat) (h : ∃ i, parse (sources i) = none) :
    strRSize as sources bits level len = none := by
  have hr : parseRequirements (sourceRow sources bits) = none := by
    apply rejected_requirement
    obtain ⟨i,hi⟩ := h
    exact ⟨(sources i,bits i),List.mem_map.2 ⟨i,List.mem_finRange i,rfl⟩,hi⟩
  simp [strRSize,StringRefinement.CharacterPartition.parsedProfileSize,hr]

theorem strRSize_result (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) (bits : Fin n → Bool) (level : Fin 7) (len : Option Nat)
    {answer : Option Nat} (h : strRSize as sources bits level len = some answer) :
    (∀ i, admitted (sources i) = true) ∧
      (fiber fallback as sources (.strR level len) bits).encard = answer.elim ⊤ (fun k => (k : ENat)) := by
  unfold strRSize at h
  split_ifs at h with hlen
  · cases hp : parseRequirements (sourceRow sources bits) with
    | none => simp [StringRefinement.CharacterPartition.parsedProfileSize,hp] at h
    | some rs =>
      simp only [StringRefinement.CharacterPartition.parsedProfileSize,hp,Option.map_some,Option.some.injEq] at h
      subst answer
      refine ⟨?_,(strRSize_correct fallback as sources bits level len hlen hp).2⟩
      intro i
      exact parseRequirements_admitted hp (sources i,bits i)
        (List.mem_map.2 ⟨i,List.mem_finRange i,rfl⟩)

theorem facet_on_fiber (fallback : String → String → Prop) (as : List BAtom)
    (sources : Fin n → String) (c : Cell) (bits : Fin n → Bool) {v : Val}
    (hv : v ∈ fiber fallback as sources c bits) (i : Fin n) {t : IRI} {k : Kind}
    (hk : kindOf t = some k) (hs : stringish k = true) {literal : Literal}
    (hl : litVal literal = some (.str (sources i) none)) :
    ∃ predicate, (datatypeMap fallback).facet t (Parse.xsdNs ++ "pattern") literal = some predicate ∧
      (predicate v ↔ bits i = true) := by
  refine ⟨valueMatches fallback (sources i),?_,hv.2 i⟩
  simp only [datatypeMap,owl2MapP,hk,hl]
  exact facetSem_pattern fallback k hs (sources i)

end ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.fiber_cover
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.fiber_disjoint
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.strRSize_correct
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.facet_on_fiber

#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.strRSize_rejected
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.SourceReading.strRSize_result
