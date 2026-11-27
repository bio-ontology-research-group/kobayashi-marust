import ContextCalculus.OWL.Datatypes.FinitePatternMembershipCells

/-! Proved finite upper bounds extracted from positive finite patterns or actual
length/maxLength constraints. A missing bound leaves the full DFA procedure. -/
namespace ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler

def positiveBound : Requirements → Option Nat
  | [] => none
  | r :: rs => if r.2 then some (r.1.sup List.length) else positiveBound rs

theorem positiveBound_correct (rs : Requirements) {n : Nat} (h : positiveBound rs = some n)
    (s : String) (hs : ∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true) : s.length ≤ n := by
  induction rs with
  | nil => simp [positiveBound] at h
  | cons r rs ih =>
    simp only [positiveBound] at h
    split_ifs at h with hp
    · have hn := Option.some.inj h
      obtain ⟨p,hp',hw⟩ := (hs r (by simp)).2 hp
      have hl := branchMatches_length p s.toList hw
      rw [← hn,← String.length_toList,hl]
      exact Finset.le_sup hp'
    · exact ih h (fun r hr => hs r (by simp [hr]))

def upperBound : List (Fin 3 × Nat) → Option Nat
  | [] => none
  | b :: bs => if b.1 == 1 then upperBound bs else some b.2

theorem upperBound_correct (bs : List (Fin 3 × Nat)) {n : Nat} (h : upperBound bs = some n)
    (length : Nat) (hs : ∀ b ∈ bs, lengthRel b.1 length b.2) : length ≤ n := by
  induction bs with
  | nil => simp [upperBound] at h
  | cons b bs ih =>
    simp only [upperBound] at h
    split_ifs at h with hb
    · exact ih h (fun b hm => hs b (by simp [hm]))
    · have hn := Option.some.inj h
      have hl := hs b (by simp)
      rcases b with ⟨i,v⟩
      fin_cases i <;> simp_all [lengthRel]

def finiteBound (rs : Requirements) (bounds : List (Fin 3 × Nat)) : Option Nat :=
  (positiveBound rs).orElse (fun _ => upperBound bounds)

theorem finiteBound_correct (rs : Requirements) (bounds : List (Fin 3 × Nat)) {n : Nat}
    (h : finiteBound rs bounds = some n) (s : String)
    (hr : ∀ r ∈ rs, s ∈ stringLanguage r.1 ↔ r.2 = true)
    (hb : ∀ b ∈ bounds, lengthRel b.1 s.length b.2) : s.length ≤ n := by
  unfold finiteBound at h
  cases hp : positiveBound rs with
  | none => simp only [hp,Option.orElse_none] at h; exact upperBound_correct bounds h s.length hb
  | some m =>
    simp only [hp,Option.orElse_some,Option.some.injEq] at h
    subst n
    exact positiveBound_correct rs hp s hr

end ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler
#print axioms ContextCalculus.OWL.Datatypes.XSDPattern.CellCompiler.finiteBound_correct
