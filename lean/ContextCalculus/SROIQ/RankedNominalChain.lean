import ContextCalculus.SROIQ.AutomatonRankSynthesis
import ContextCalculus.SROIQ.ChainSelfWithListing

/-!
# Automatically ranked chain elimination for nominals, data, and Self

The admitted domain is exactly existence of a valid stack ranking together
with simple counting roles. Synthesized state listings have no round or
state cutoff. This does not assert that every regular hierarchy is ranked,
nor does it change legacy admission or its encoding.
-/
namespace ContextCalculus.SROIQ.Ranked
open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Clause Ontology)
open ContextCalculus.SRIQN (DOntology dbase basePart)

variable {n m p q : Nat}

def countingSimpleB (O : Ontology (Fin n) (Fin m)) : Bool :=
  O.all fun
    | .atLeast _ _ R _ | .atMost _ _ R _ => (rules O).all fun p => !Proc.leB O p.1 R
    | _ => true

theorem countingSimpleB_iff (O : Ontology (Fin n) (Fin m)) :
    countingSimpleB O = true ↔ ∀ a k R b,
      (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R := by
  simp only [countingSimpleB, List.all_eq_true]
  constructor
  · intro h a k R b hc T body hr hle
    rcases hc with hc | hc
    all_goals
      have hh := h _ hc
      simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hh
      have hfalse := hh (T, body) hr
      rw [Proc.leB_iff.2 hle] at hfalse
      cases hfalse
  · intro h cl hc
    cases cl with
    | atLeast a k R b =>
        rw [List.all_eq_true]
        rintro ⟨T, body⟩ hr
        cases hb : Proc.leB O T R with
        | false => rfl
        | true => exact (h a k R b (Or.inl hc) T body hr (Proc.leB_iff.1 hb)).elim
    | atMost a k R b =>
        rw [List.all_eq_true]
        rintro ⟨T, body⟩ hr
        cases hb : Proc.leB O T R with
        | false => rfl
        | true => exact (h a k R b (Or.inr hc) T body hr (Proc.leB_iff.1 hb)).elim
    | gci | exRight | allRight | chain => rfl

def admittedB (O : Ontology (Fin n) (Fin m)) : Bool := synthesisCheck O && countingSimpleB O

theorem admittedB_iff (O : Ontology (Fin n) (Fin m)) :
    admittedB O = true ↔ (∃ ranking width, StackRank O ranking width) ∧
      ∀ a k R b, (Clause.atLeast a k R b ∈ O ∨ Clause.atMost a k R b ∈ O) → SimpleC O R := by
  simp only [admittedB, Bool.and_eq_true, synthesisCheck_iff, countingSimpleB_iff]

def automaticListing (O : Ontology (Fin n) (Fin m)) : RoleT (Fin m) → List (Stack (Fin m)) :=
  listing (synthesizedRank O) (sourceWidth O)

theorem automaticListing_initial (O : Ontology (Fin n) (Fin m)) (S : RoleT (Fin m)) :
    [(S, false)] ∈ automaticListing O S := init_total _ _ _

theorem automaticListing_conditions {O : Ontology (Fin n) (Fin m)} (h : admittedB O = true) :
    Proc.WithListing.CondC (listing := automaticListing O) O := by
  simp only [admittedB, Bool.and_eq_true] at h
  obtain ⟨hr, hs⟩ := h
  exact ⟨fun q _ => (synthesized_listing hr q.2.1).2, (countingSimpleB_iff O).1 hs⟩

abbrev kN (O : SRIQN.Ontology (Fin n) (Fin m)) : Nat :=
  Proc.WithListing.kCN (listing := automaticListing (basePart O)) O

def encodeN (O : SRIQN.Ontology (Fin n) (Fin m)) : SRIQN.Ontology (Fin (n + kN O)) (Fin m) :=
  Proc.WithListing.encChainN (listing := automaticListing (basePart O)) O

theorem encodeN_consistent {O : SRIQN.Ontology (Fin n) (Fin m)}
    (h : admittedB (basePart O) = true) : SRIQN.ConsistentN O ↔ SRIQN.ConsistentN (encodeN O) :=
  Proc.WithListing.consistentN_encChainN (automaticListing_initial _) (automaticListing_conditions h)

theorem encodeN_shape (O : SRIQN.Ontology (Fin n) (Fin m)) : SRIQN.IsALCHOIQ (encodeN O) :=
  Proc.WithListing.isALCHOIQ_encChainN O

abbrev kD (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) : Nat :=
  Proc.WithListing.kCD (listing := automaticListing (SRIQD.objPart (dbase O))) O

def encodeDN (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    DOntology (Fin (n + kD O)) (Fin m) (Fin p) (Fin q) :=
  Proc.WithListing.encChainDN (listing := automaticListing (SRIQD.objPart (dbase O))) O

theorem encodeDN_consistent {Θ : SRIQD.DataTheory (Fin q)}
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)}
    (h : admittedB (SRIQD.objPart (dbase O)) = true) :
    SRIQN.ConsistentDN Θ O ↔ SRIQN.ConsistentDN Θ (encodeDN O) :=
  Proc.WithListing.consistentDN_encChainDN (automaticListing_initial _) (automaticListing_conditions h)

theorem encodeDN_shape (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)) :
    SRIQD.Proc.IsSHIQD (dbase (encodeDN O)) := Proc.WithListing.isSHIQD_encChainDN O

def liftSelf (O : DOntology (Fin n) (Fin m) (Fin p) (Fin q))
    (SC : List (SRIQN.SClause (Fin n) (Fin m))) : List (SRIQN.SClause (Fin (n + kD O)) (Fin m)) :=
  Proc.WithListing.liftSC (listing := automaticListing (SRIQD.objPart (dbase O))) O SC

theorem encodeDN_self_consistent {Θ : SRIQD.DataTheory (Fin q)}
    {O : DOntology (Fin n) (Fin m) (Fin p) (Fin q)} {SC : List (SRIQN.SClause (Fin n) (Fin m))}
    (h : admittedB (SRIQD.objPart (dbase O)) = true) (hs : Proc.SelfSimple O SC) :
    SRIQN.ConsistentDS Θ O SC ↔ SRIQN.ConsistentDS Θ (encodeDN O) (liftSelf O SC) :=
  Proc.WithListing.consistentDS_encChainDN (automaticListing_initial _) (automaticListing_conditions h) hs

end ContextCalculus.SROIQ.Ranked

#print axioms ContextCalculus.SROIQ.Ranked.admittedB_iff
#print axioms ContextCalculus.SROIQ.Ranked.encodeN_consistent
#print axioms ContextCalculus.SROIQ.Ranked.encodeDN_consistent
#print axioms ContextCalculus.SROIQ.Ranked.encodeDN_self_consistent
