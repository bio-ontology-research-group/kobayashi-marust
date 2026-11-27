import ContextCalculus.SROIQ.AutomatonRankCheck
import ContextCalculus.SROIQ.ChainEncodingWithListing

/-! # Total chain encoding on the explicitly ranked domain

The supplied natural-number ranks are checked against every transition.
The finite listing has neither a round limit nor a state cap. Its exhaustive
tree enumeration can be large; this module establishes totality and semantics,
not a practical allocation bound or coverage of every `Regular` ontology.
-/

namespace ContextCalculus.SROIQ.Ranked

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology Clause)

variable {n m : Nat}

def listing (ranking : RoleT (Fin m) → Nat) (width : Nat)
    (S : RoleT (Fin m)) : List (Stack (Fin m)) :=
  states ranking width (ranking S + 1)

/-- Total, uncapped encoding. Semantic preservation requires the checked rank
and the usual simplicity condition on counting roles. -/
def encode (O : Ontology (Fin n) (Fin m)) (ranking : RoleT (Fin m) → Nat) (width : Nat) :=
  Proc.WithListing.encChain (listing := listing ranking width) O

theorem encode_isALCHIQ (O : Ontology (Fin n) (Fin m))
    (ranking : RoleT (Fin m) → Nat) (width : Nat) :
    SRIQ.IsALCHIQ (encode O ranking width) :=
  Proc.WithListing.encChain_isALCHIQ O

theorem encode_correct {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat}
    (hRank : rankCheck O ranking width = true)
    (hSimple : ∀ a k R b,
      (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R)
    (a b : Fin n) :
    SRIQ.EntailsSub O a b ↔ SRIQ.EntailsSub (encode O ranking width)
      (Fin.castAdd _ a) (Fin.castAdd _ b) := by
  apply Proc.WithListing.encChain_correct (fun S => init_total ranking width S)
  exact ⟨fun q _ => closed_total (rankCheck_iff.1 hRank) (ranking q.2.1 + 1), hSimple⟩

end ContextCalculus.SROIQ.Ranked

#print axioms ContextCalculus.SROIQ.Ranked.encode_isALCHIQ
#print axioms ContextCalculus.SROIQ.Ranked.encode_correct
