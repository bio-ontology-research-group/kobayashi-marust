import ContextCalculus.OWL.Datatypes.StringFacetCells

/-! URI/binary cell shapes and exact exclusion transport for the production
length partition. The semantic map and literal interpretation are unchanged. -/
namespace ContextCalculus.OWL.Datatypes

@[simp] theorem uriR_mem_restCells (as : List BAtom) (len : Option Nat) :
    Cell.uriR len ∈ restCells as ↔ len ∈ lengthCells as := by simp [restCells]
@[simp] theorem hexR_mem_restCells (as : List BAtom) (len : Option Nat) :
    Cell.hexR len ∈ restCells as ↔ len ∈ lengthCells as := by simp [restCells]
@[simp] theorem b64R_mem_restCells (as : List BAtom) (len : Option Nat) :
    Cell.b64R len ∈ restCells as ↔ len ∈ lengthCells as := by simp [restCells]

theorem lengthCell_band (as : List BAtom) (n : Nat) (len : Option Nat) :
    lengthCell as n = len ↔ ValueLength.Band (lengthLimit as) len n := by
  cases len <;> simp [ValueLength.Band]

theorem restCell_uriR_iff (as : List BAtom) (v : Val) (len : Option Nat) :
    restCell as v = .uriR len ↔ ∃ s, v = .uri s ∧ xmlString s = true ∧
      lengthCell as s.length = len := by
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp only [restCell] <;> (try split_ifs) <;> simp_all

def binaryRestCell (hex : Bool) (len : Option Nat) : Cell :=
  if hex then .hexR len else .b64R len

@[simp] theorem binaryRestCell_mem (as : List BAtom) (hex : Bool) (len : Option Nat) :
    binaryRestCell hex len ∈ restCells as ↔ len ∈ lengthCells as := by
  cases hex <;> simp [binaryRestCell]

theorem restCell_binary_iff (as : List BAtom) (v : Val) (hex : Bool) (len : Option Nat) :
    restCell as v = binaryRestCell hex len ↔ ∃ bs, v = ValueLength.binaryVal hex bs ∧
      lengthCell as bs.length = len := by
  cases hex <;>
    rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp only [binaryRestCell,ValueLength.binaryVal,restCell] <;> (try split_ifs) <;> simp_all

theorem uri_allPts_iff (as : List BAtom) (s : String) :
    (∃ w ∈ allPts as, toVal w = .uri s) ↔
      ∃ w ∈ otherPts as, toVal w = .uri s := by
  simp [allPts,List.mem_append,List.mem_map,toVal,ValOf.map,or_and_right,exists_or,exists_and_left]

theorem binary_allPts_iff (as : List BAtom) (hex : Bool) (bs : List UInt8) :
    (∃ w ∈ allPts as, toVal w = ValueLength.binaryVal hex bs) ↔
      ∃ w ∈ otherPts as, toVal w = ValueLength.binaryVal hex bs := by
  cases hex <;>
    simp [ValueLength.binaryVal,allPts,List.mem_append,List.mem_map,toVal,ValOf.map,
      or_and_right,exists_or,exists_and_left]

end ContextCalculus.OWL.Datatypes
#print axioms ContextCalculus.OWL.Datatypes.restCell_uriR_iff
#print axioms ContextCalculus.OWL.Datatypes.restCell_binary_iff
#print axioms ContextCalculus.OWL.Datatypes.binary_allPts_iff
