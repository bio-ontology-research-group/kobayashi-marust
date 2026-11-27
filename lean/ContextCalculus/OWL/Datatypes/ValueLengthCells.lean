import ContextCalculus.OWL.Datatypes.StringLengthCells

/-! Exact URI and binary length cells of the current value map. Binary kinds
remain disjoint; lengths count decoded octets, never lexical characters. -/

namespace ContextCalculus.OWL.Datatypes.ValueLength

open StringRefinement.Length

def encodeBytes {n : Nat} (word : Fin n → Fin 256) : List UInt8 :=
  List.ofFn fun i => UInt8.ofFin (word i)

theorem encodeBytes_injective (n : Nat) : Function.Injective (encodeBytes (n := n)) := by
  intro a b h
  have hf := List.ofFn_injective h
  funext i
  exact congrArg UInt8.toFin (congrFun hf i)

/-- Reference enumeration only; production counts use the power formula. -/
def bytesOfLength (n : Nat) : Finset (List UInt8) :=
  Finset.univ.map ⟨encodeBytes, encodeBytes_injective n⟩

theorem mem_bytesOfLength {bs : List UInt8} {n : Nat} :
    bs ∈ bytesOfLength n ↔ bs.length = n := by
  constructor
  · intro h
    obtain ⟨word, -, rfl⟩ := Finset.mem_map.1 h
    simp [encodeBytes]
  · rintro rfl
    refine Finset.mem_map.2 ⟨fun i : Fin bs.length => bs[i].toFin, Finset.mem_univ _, ?_⟩
    simp [encodeBytes]

theorem bytesOfLength_card (n : Nat) : (bytesOfLength n).card = 256 ^ n := by
  simp [bytesOfLength, Fintype.card_fun]

def binaryVal (hex : Bool) (bs : List UInt8) : Val := if hex then .hex bs else .b64 bs

theorem binaryVal_injective (hex : Bool) : Function.Injective (binaryVal hex) := by
  cases hex <;> intro a b h <;> simpa [binaryVal] using h

def binaryPoint (hex : Bool) : ValOf ℚ → Option (List UInt8)
  | .hex bs => if hex then some bs else none
  | .b64 bs => if hex then none else some bs
  | _ => none

def binaryPoints (hex : Bool) (points : List (ValOf ℚ)) : List (List UInt8) :=
  (points.filterMap (binaryPoint hex)).dedup

theorem binaryPoint_eq (hex : Bool) (point : ValOf ℚ) (bs : List UInt8) :
    binaryPoint hex point = some bs ↔ toVal point = binaryVal hex bs := by
  cases hex <;> cases point <;> simp [binaryPoint, binaryVal, toVal, ValOf.map]

theorem mem_binaryPoints (hex : Bool) (points : List (ValOf ℚ)) (bs : List UInt8) :
    bs ∈ binaryPoints hex points ↔ ∃ point ∈ points, toVal point = binaryVal hex bs := by
  simp [binaryPoints, List.mem_filterMap, binaryPoint_eq]

def binaryFixedSize (hex : Bool) (points : List (ValOf ℚ)) (n : Nat) : Nat :=
  256 ^ n - ((binaryPoints hex points).toFinset.filter fun bs => bs.length == n).card

theorem binaryLists_encard (hex : Bool) (points : List (ValOf ℚ)) (n : Nat) :
    {bs : List UInt8 | bs.length = n ∧ bs ∉ binaryPoints hex points}.encard =
      (binaryFixedSize hex points n : ENat) := by
  have he : {bs : List UInt8 | bs.length = n ∧ bs ∉ binaryPoints hex points} =
      ↑(bytesOfLength n \ (binaryPoints hex points).toFinset) := by
    ext bs
    simp [mem_bytesOfLength]
  rw [he, Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff, bytesOfLength_card]
  unfold binaryFixedSize
  congr 3
  ext bs
  simp [mem_bytesOfLength, and_comm]

/-- Exact decoded-octet cardinality after distinct interpreted literal removal. -/
theorem binary_fixed_encard (hex : Bool) (points : List (ValOf ℚ)) (n : Nat) :
    {v : Val | ∃ bs, v = binaryVal hex bs ∧ bs.length = n ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard = (binaryFixedSize hex points n : ENat) := by
  have he : {v : Val | ∃ bs, v = binaryVal hex bs ∧ bs.length = n ∧
      ¬ ∃ point ∈ points, toVal point = v} =
      binaryVal hex '' {bs | bs.length = n ∧ bs ∉ binaryPoints hex points} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_image, mem_binaryPoints]
    constructor
    · rintro ⟨bs, rfl, hn, hp⟩; exact ⟨bs, ⟨hn, hp⟩, rfl⟩
    · rintro ⟨bs, ⟨hn, hp⟩, rfl⟩; exact ⟨bs, rfl, hn, hp⟩
  rw [he, (binaryVal_injective hex).encard_image, binaryLists_encard]

theorem binary_tail_encard (hex : Bool) (bound : Nat) (excluded : Set Val)
    (hfinite : excluded.Finite) :
    {v : Val | ∃ bs, v = binaryVal hex bs ∧ bound ≤ bs.length ∧ v ∉ excluded}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  let f := fun n => binaryVal hex (List.replicate (bound + n) 0)
  have hf : Function.Injective f := by
    intro n m h
    have hl := congrArg List.length (binaryVal_injective hex h)
    simp only [List.length_replicate] at hl
    omega
  refine ((Set.infinite_range_of_injective hf).diff hfinite).mono ?_
  rintro v ⟨⟨n, rfl⟩, hn⟩
  exact ⟨_, rfl, by simp, hn⟩

def uriPoint : ValOf ℚ → Option String
  | .uri s => some s
  | _ => none

def uriPoints (points : List (ValOf ℚ)) : List String := (points.filterMap uriPoint).dedup

theorem uriPoint_eq (point : ValOf ℚ) (s : String) :
    uriPoint point = some s ↔ toVal point = .uri s := by
  cases point <;> simp [uriPoint, toVal, ValOf.map]

theorem mem_uriPoints (points : List (ValOf ℚ)) (s : String) :
    s ∈ uriPoints points ↔ ∃ point ∈ points, toVal point = .uri s := by
  simp [uriPoints, List.mem_filterMap, uriPoint_eq]

def uriFixedSize (points : List (ValOf ℚ)) (n : Nat) : Nat :=
  1112033 ^ n - ((uriPoints points).toFinset.filter fun s => s.length == n && xmlString s).card

theorem uriStrings_encard (points : List (ValOf ℚ)) (n : Nat) :
    {s : String | s.length = n ∧ xmlString s = true ∧ s ∉ uriPoints points}.encard =
      (uriFixedSize points n : ENat) := by
  have he := fixedCell_remove_encard n (fun _ => true) (uriPoints points)
  rw [fixedCell_remove_card] at he
  have hc : (fixedCell n (fun _ => true)).card = 1112033 ^ n := by
    simpa [fixedCell] using xml_length_count n
  simpa [hc, uriFixedSize] using he

/-- URI identity follows the existing XML-character string representation. -/
theorem uri_fixed_encard (points : List (ValOf ℚ)) (n : Nat) :
    {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧ s.length = n ∧
      ¬ ∃ point ∈ points, toVal point = v}.encard = (uriFixedSize points n : ENat) := by
  have he : {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧ s.length = n ∧
      ¬ ∃ point ∈ points, toVal point = v} =
      (ValOf.uri : String → Val) '' {s | s.length = n ∧ xmlString s = true ∧ s ∉ uriPoints points} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_image, mem_uriPoints]
    constructor
    · rintro ⟨s, rfl, hx, hn, hp⟩; exact ⟨s, ⟨hn, hx, hp⟩, rfl⟩
    · rintro ⟨s, ⟨hn, hx, hp⟩, rfl⟩; exact ⟨s, rfl, hx, hn, hp⟩
  rw [he, Function.Injective.encard_image (fun _ _ h => by simpa using h), uriStrings_encard]

theorem uri_tail_encard (bound : Nat) (excluded : Set Val) (hfinite : excluded.Finite) :
    {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧ bound ≤ s.length ∧ v ∉ excluded}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  let f : Nat → Val := fun n => ValOf.uri (String.ofList (List.replicate (bound + n) 'a'))
  have hf : Function.Injective f := by
    intro n m h
    have hl := congrArg (fun v : Val => match v with | .uri s => s.length | _ => 0) h
    simp only [f, String.length_ofList, List.length_replicate] at hl
    omega
  refine ((Set.infinite_range_of_injective hf).diff hfinite).mono ?_
  rintro v ⟨⟨n, rfl⟩, hn⟩
  exact ⟨_, rfl, xmlString_rep _, by simp, hn⟩

end ContextCalculus.OWL.Datatypes.ValueLength

#print axioms ContextCalculus.OWL.Datatypes.ValueLength.bytesOfLength_card
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.binary_fixed_encard
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.binary_tail_encard
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.uri_fixed_encard
#print axioms ContextCalculus.OWL.Datatypes.ValueLength.uri_tail_encard
