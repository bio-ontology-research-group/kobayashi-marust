import ContextCalculus.SROIQ.AutomatonRanked

/-! # Executable checking of role-automaton ranks

Ranks are untrusted natural-number annotations. This finite checker verifies
every call and push obligation before the total continuation listing is used.
It does not use or change the weaker `regularB` predicate.
-/

namespace ContextCalculus.SROIQ.Ranked

open ContextCalculus.SRI (RoleT)
open ContextCalculus.SRIQ (Ontology RoleLe)

variable {n m : Nat}

def pushOK (ranking : RoleT (Fin m) → Nat) (width : Nat)
    (S : RoleT (Fin m)) (body : List (RoleT (Fin m))) : Prop :=
  body.length ≤ width ∧ ∀ R ∈ body, ranking R < ranking S

instance (ranking : RoleT (Fin m) → Nat) (width : Nat)
    (S : RoleT (Fin m)) (body : List (RoleT (Fin m))) :
    Decidable (pushOK ranking width S body) := inferInstanceAs (Decidable (_ ∧ _))

def rankEntry (O : Ontology (Fin n) (Fin m)) (ranking : RoleT (Fin m) → Nat) (width : Nat)
    (S T : RoleT (Fin m)) (body : List (RoleT (Fin m))) : Bool :=
  (if Proc.leB O T S && !Proc.leB O S T then decide (ranking T < ranking S) else true) &&
  (if Proc.eqvB O T S then
    match shapeOf T body with
    | .ord => decide (pushOK ranking width S body)
    | .right => decide (pushOK ranking width S body.dropLast)
    | .left => decide (pushOK ranking width S body.tail)
    | _ => true
   else true)

def rankCheck (O : Ontology (Fin n) (Fin m)) (ranking : RoleT (Fin m) → Nat) (width : Nat) : Bool :=
  decide (0 < width) && (Proc.allRT m).all fun S =>
    (rules O).all fun p => rankEntry O ranking width S p.1 p.2

theorem rankCheck_iff {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat} :
    rankCheck O ranking width = true ↔ StackRank O ranking width := by
  simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hpos, hentries⟩
    have he : ∀ S T body, (T, body) ∈ rules O →
        rankEntry O ranking width S T body = true :=
      fun S T body hbody => hentries S (Proc.mem_allRT S) (T, body) hbody
    refine ⟨hpos, ?_, ?_, ?_, ?_⟩
    · intro R S body hbody hle hn
      have h := he S R body hbody
      simp only [rankEntry, Bool.and_eq_true] at h
      obtain ⟨h, -⟩ := h
      have hr : Proc.leB O R S = true := Proc.leB_iff.2 hle
      have hs : Proc.leB O S R = false := by
        cases hb : Proc.leB O S R
        · rfl
        · exact (hn (Proc.leB_iff.1 hb)).elim
      simpa [hr, hs] using h
    all_goals
      intro T S body hbody hshape heq
      have h := he S T body hbody
      simp only [rankEntry, Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      have heqb : Proc.eqvB O T S = true := Proc.eqvB_iff.2 heq
      simpa [heqb, hshape, pushOK] using h
  · intro hrank
    refine ⟨hrank.positive, ?_⟩
    intro S _ p hp
    rcases p with ⟨T, body⟩
    unfold rankEntry
    rw [Bool.and_eq_true]
    constructor
    · split_ifs with hc
      · have hc' : Proc.leB O T S = true ∧ (!Proc.leB O S T) = true := by
          simpa only [Bool.and_eq_true] using hc
        have hle := Proc.leB_iff.1 hc'.1
        have hn : ¬ RoleLe O S T := by
          intro hrev
          have hrevb := Proc.leB_iff.2 hrev
          simp [hrevb] at hc
        exact decide_eq_true (hrank.call hp hle hn)
      · rfl
    · split_ifs with heq
      · have he := Proc.eqvB_iff.1 heq
        cases hshape : shapeOf T body with
        | refl => rfl
        | trans => rfl
        | ord => exact decide_eq_true (hrank.ordinary hp hshape he)
        | right => exact decide_eq_true (hrank.right hp hshape he)
        | left => exact decide_eq_true (hrank.left hp hshape he)
      · rfl

/-- A checked rank certificate yields a closed list with the initial state. -/
theorem checked_listing {O : Ontology (Fin n) (Fin m)}
    {ranking : RoleT (Fin m) → Nat} {width : Nat}
    (h : rankCheck O ranking width = true) (S : RoleT (Fin m)) :
    [(S, false)] ∈ states ranking width (ranking S + 1) ∧
      Proc.closedB O (states ranking width (ranking S + 1)) = true :=
  ⟨init_total _ _ _, closed_total (rankCheck_iff.1 h) _⟩

end ContextCalculus.SROIQ.Ranked

#print axioms ContextCalculus.SROIQ.Ranked.rankCheck_iff
#print axioms ContextCalculus.SROIQ.Ranked.checked_listing
