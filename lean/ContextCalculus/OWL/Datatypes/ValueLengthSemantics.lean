import ContextCalculus.OWL.Datatypes.Map

/-! The exact value-space meaning of URI/binary length facets. No lexical
characters are counted for binary data, and no constructors are identified. -/
namespace ContextCalculus.OWL.Datatypes

/-- Character lengths for strings/URIs and decoded octet lengths for binary values. -/
def valueLength {α : Type} : ValOf α → Option Nat
  | .str s _ => some s.length
  | .uri s => some s.length
  | .hex bs | .b64 bs => some bs.length
  | _ => none

/-- The previously supported untagged string kinds plus URI and both binaries. -/
def valueLengthKind : Kind → Bool
  | .string | .normalizedString | .token | .language | .name | .ncName | .nmToken
  | .anyURI | .hexBinary | .base64Binary => true
  | _ => false

@[simp] theorem valueLength_toVal (v : ValOf ℚ) : valueLength (toVal v) = valueLength v := by
  cases v <;> rfl

/-- A supported datatype member always has a length, including an empty value. -/
theorem valueLength_exists {k : Kind} (hk : valueLengthKind k = true)
    {v : Val} (hv : kindSem k v) : ∃ n, valueLength v = some n := by
  cases k <;> simp [valueLengthKind] at hk <;>
    rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp_all [kindSem,strSem,valueLength]

/-- The map selects string characters or binary octets according to the kind. -/
def lengthValueSem (k : Kind) (b : Fin 3 × Nat) (v : Val) : Prop :=
  if stringish k then ∃ s, strPart v = some s ∧ lengthRel b.1 s.length b.2
  else ∃ bs, octets v = some bs ∧ lengthRel b.1 bs.length b.2

theorem lengthValueSem_iff {k : Kind} (hk : valueLengthKind k = true)
    {v : Val} (hv : kindSem k v) (b : Fin 3 × Nat) :
    lengthValueSem k b v ↔ ∃ n, valueLength v = some n ∧ lengthRel b.1 n b.2 := by
  cases k <;> simp [valueLengthKind] at hk <;>
    rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp_all [kindSem,strSem,valueLength,lengthValueSem,stringish,strPart,octets]

theorem lengthValueSem_all_iff {k : Kind} (hk : valueLengthKind k = true)
    {v : Val} (hv : kindSem k v) (bs : List (Fin 3 × Nat)) :
    (∀ b ∈ bs, lengthValueSem k b v) ↔
      ∃ n, valueLength v = some n ∧ ∀ b ∈ bs, lengthRel b.1 n b.2 := by
  obtain ⟨n,hn⟩ := valueLength_exists hk hv
  constructor
  · intro h
    refine ⟨n,hn,?_⟩
    intro b hb
    obtain ⟨m,hm,hr⟩ := (lengthValueSem_iff hk hv b).1 (h b hb)
    have he : m = n := Option.some.inj (hm.symm.trans hn)
    exact he ▸ hr
  · rintro ⟨n,hn,h⟩ b hb
    exact (lengthValueSem_iff hk hv b).2 ⟨n,hn,h b hb⟩

/-- At an admitted kind, the map's raw facet branch is exactly the length predicate.
The caller still checks the nonnegative integral bound and correct facet IRI. -/
theorem facetSem_length_value (pat : String → String → Prop) {k : Kind}
    (hk : valueLengthKind k = true) {f : IRI} (hb : boundFacet f = none)
    {L : Fin 3} (hl : lengthFacet f = some L) (q : ℚ)
    (hq : q.den = 1 ∧ 0 ≤ q.num) :
    facetSem pat k f (some (.num q)) = some (lengthValueSem k (L,q.num.toNat)) := by
  simp only [facetSem,hb,hl,if_pos hq,lengthValueSem]
  cases k <;> simp_all [valueLengthKind,stringish] <;> rfl

end ContextCalculus.OWL.Datatypes
#print axioms ContextCalculus.OWL.Datatypes.valueLength_exists
#print axioms ContextCalculus.OWL.Datatypes.lengthValueSem_all_iff
#print axioms ContextCalculus.OWL.Datatypes.facetSem_length_value
