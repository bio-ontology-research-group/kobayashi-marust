import ContextCalculus.OWL.Datatypes.ValueLengthCells

/-! Exact URI/binary cells at each mentioned length and an infinite final tail.
The finite index condition comes from the syntax-derived cell list. -/
namespace ContextCalculus.OWL.Datatypes.ValueLength

def Band (limit : Nat) : Option Nat → Nat → Prop
  | some n, m => m = n ∧ n < limit
  | none, m => limit ≤ m

def binaryBandSize (hex : Bool) (points : List (ValOf ℚ)) : Option Nat → Option Nat
  | some n => some (binaryFixedSize hex points n)
  | none => none

def uriBandSize (points : List (ValOf ℚ)) : Option Nat → Option Nat
  | some n => some (uriFixedSize points n)
  | none => none

theorem binary_band_encard (hex : Bool) (points : List (ValOf ℚ)) (limit : Nat)
    (len : Option Nat) (hlen : ∀ n ∈ len, n < limit) :
    {v : Val | ∃ bs, v = binaryVal hex bs ∧ Band limit len bs.length ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (binaryBandSize hex points len).elim ⊤ (fun n => (n : ENat)) := by
  cases len with
  | some n =>
    simpa only [Band,hlen n rfl,and_true,binaryBandSize,Option.elim_some] using
      binary_fixed_encard hex points n
  | none =>
    simpa only [Band,binaryBandSize,Option.elim_none,Set.mem_image,Set.mem_setOf_eq] using
      binary_tail_encard hex limit (toVal '' {p | p ∈ points}) ((List.finite_toSet _).image _)

theorem uri_band_encard (points : List (ValOf ℚ)) (limit : Nat)
    (len : Option Nat) (hlen : ∀ n ∈ len, n < limit) :
    {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧ Band limit len s.length ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard =
      (uriBandSize points len).elim ⊤ (fun n => (n : ENat)) := by
  cases len with
  | some n =>
    simpa only [Band,hlen n rfl,and_true,uriBandSize,Option.elim_some] using
      uri_fixed_encard points n
  | none =>
    simpa only [Band,uriBandSize,Option.elim_none,Set.mem_image,Set.mem_setOf_eq] using
      uri_tail_encard limit (toVal '' {p | p ∈ points}) ((List.finite_toSet _).image _)

end ContextCalculus.OWL.Datatypes.ValueLength
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.binary_band_encard
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.uri_band_encard
