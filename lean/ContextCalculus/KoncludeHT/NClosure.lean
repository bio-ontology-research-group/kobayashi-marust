import ContextCalculus.KoncludeHT.NSOWL
import ContextCalculus.KoncludeHT.XClosure

/-!
# A closure for the SHOIQ + Self search

`nclOf cl R` extends a closure `cl` satisfying the SHIQ conditions
(`XClosed`, e.g. `xcl`) by the positive descriptors the SHOIQ rules can add
beyond it: `≤m R.C` for `1 ≤ m ≤ n` from every `≤n R.C` (NN rule) and
`∃R.Self`, `∃R⁻.Self` for every generating or `≤` role and every role in
`R` (merges into the parent).  It satisfies `NClosed` (`nclOf_closed`).
-/

namespace ContextCalculus.KoncludeHT

def selfPair (r : Role) : List XS := [⟨.self r, false⟩, ⟨.self r.inverse, false⟩]

def nextra (s : XS) : List XS :=
  (match s.atMostPart with
    | some (n, r, c) =>
        (List.range n).map (fun i => (⟨.atMost (i + 1) r c, false⟩ : XS)) ++ selfPair r
    | none => []) ++
  (match s.genPart with
    | some (_, r, _) => selfPair r
    | none => [])

def nclOf (cl : List XS) (R : List Role) : List XS :=
  cl ++ cl.flatMap nextra ++ R.flatMap selfPair

theorem mem_selfPair {r : Role} {t : XS} : t ∈ selfPair r →
    t = ⟨.self r, false⟩ ∨ t = ⟨.self r.inverse, false⟩ := by
  simp [selfPair]

theorem selfOK_of_pair {cl : List XS} {r : Role} (h : ∀ t ∈ selfPair r, t ∈ cl) : SelfOK cl r :=
  ⟨h _ (by simp [selfPair]), h _ (by simp [selfPair])⟩

/-- Every added descriptor is a positive `≤m R.C` below a `≤n R.C` of the
base closure, or a positive `Self`. -/
theorem extra_cases {cl : List XS} {R : List Role} {t : XS} (ht : t ∈ nclOf cl R) :
    t ∈ cl ∨ (∃ s ∈ cl, ∃ n r c m, s.atMostPart = some (n, r, c) ∧ 1 ≤ m ∧ m ≤ n ∧
      t = ⟨.atMost m r c, false⟩) ∨ ∃ r, t = ⟨.self r, false⟩ := by
  simp only [nclOf, List.mem_append, List.mem_flatMap] at ht
  rcases ht with (ht | ⟨s, hs, ht⟩) | ⟨r, _, ht⟩
  · exact Or.inl ht
  · simp only [nextra, List.mem_append] at ht
    rcases ht with ht | ht
    · split at ht
      · rename_i n r c hp
        simp only [List.mem_append, List.mem_map, List.mem_range] at ht
        rcases ht with ⟨i, hi, rfl⟩ | ht
        · exact Or.inr (Or.inl ⟨s, hs, n, r, c, i + 1, hp, by omega, by omega, rfl⟩)
        · rcases mem_selfPair ht with rfl | rfl
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · simp at ht
    · split at ht
      · rcases mem_selfPair ht with rfl | rfl
        · exact Or.inr (Or.inr ⟨_, rfl⟩)
        · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · simp at ht
  · rcases mem_selfPair ht with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem base_sub {cl : List XS} {R : List Role} {t : XS} (h : t ∈ cl) : t ∈ nclOf cl R := by
  simp [nclOf, h]

theorem extra_sub {cl : List XS} {R : List Role} {s t : XS} (hs : s ∈ cl) (h : t ∈ nextra s) :
    t ∈ nclOf cl R := by
  simp only [nclOf, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨s, hs, h⟩)

theorem nextra_atMost {s : XS} {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c))
    {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ n) : (⟨.atMost m r c, false⟩ : XS) ∈ nextra s := by
  simp only [nextra, hp, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨m - 1, by omega, by congr; omega⟩)

theorem nextra_selfAt {s : XS} {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c)) :
    ∀ t ∈ selfPair r, t ∈ nextra s := by
  intro t ht; simp only [nextra, hp, List.mem_append]; exact Or.inl (Or.inr ht)

theorem nextra_selfGen {s f : XS} {n : Nat} {r : Role} (hp : s.genPart = some (n, r, f)) :
    ∀ t ∈ selfPair r, t ∈ nextra s := by
  intro t ht; simp only [nextra, hp, List.mem_append]; exact Or.inr ht

theorem nclOf_closed {T : XTerm} {cl : List XS} (hcl : XClosed T cl) (R : List Role) :
    NClosed T (nclOf cl R) := by
  have hx : ∀ {t : XS}, t ∈ nclOf cl R → t ∉ cl → ∃ c, t = ⟨c, false⟩ ∧
      ((∃ m r d, c = .atMost m r d) ∨ ∃ r, c = .self r) := by
    intro t ht hn
    rcases extra_cases ht with h | ⟨_, _, _, r, d, m, _, _, _, rfl⟩ | ⟨r, rfl⟩
    · exact absurd h hn
    · exact ⟨_, rfl, Or.inl ⟨m, r, d, rfl⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨r, rfl⟩⟩
  refine
    { not := ?_, and := ?_, or := ?_, all := ?_, trans := ?_, rule := ?_, domain := ?_,
      choose := ?_, gen := ?_, nn := ?_, selfGen := ?_, selfAtMost := ?_ }
  · intro s hs p hp
    by_cases h : s ∈ cl
    · exact base_sub (hcl.not s h p hp)
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;> simp [XS.notPart] at hp
  · intro s hs p q hp
    by_cases h : s ∈ cl
    · exact ⟨base_sub (hcl.and s h p q hp).1, base_sub (hcl.and s h p q hp).2⟩
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;> simp [XS.andParts] at hp
  · intro s hs p q hp
    by_cases h : s ∈ cl
    · exact ⟨base_sub (hcl.or s h p q hp).1, base_sub (hcl.or s h p q hp).2⟩
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;> simp [XS.orParts] at hp
  · intro s hs r f hf
    by_cases h : s ∈ cl
    · exact base_sub (hcl.all s h r f hf)
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;> simp [XS.allFiller] at hf
  · intro s hs S f hf R' hR
    by_cases h : s ∈ cl
    · exact base_sub (hcl.trans s h S f hf R' hR)
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;> simp [XS.allFiller] at hf
  · exact fun ρ hρ => base_sub (hcl.rule ρ hρ)
  · exact fun δ hδ => base_sub (hcl.domain δ hδ)
  · intro s hs n r c hp
    by_cases h : s ∈ cl
    · exact ⟨base_sub (hcl.choose s h n r c hp).1, base_sub (hcl.choose s h n r c hp).2⟩
    · rcases extra_cases hs with h' | ⟨s0, hs0, n0, r0, c0, m, hp0, _, _, rfl⟩ | ⟨r', rfl⟩
      · exact absurd h' h
      · simp [XS.atMostPart] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact ⟨base_sub (hcl.choose s0 hs0 _ _ _ hp0).1, base_sub (hcl.choose s0 hs0 _ _ _ hp0).2⟩
      · simp [XS.atMostPart] at hp
  · intro s hs n r f hp
    by_cases h : s ∈ cl
    · exact base_sub (hcl.gen s h n r f hp)
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;>
        simp [XS.genPart, XS.exFiller, XS.atLeastPart] at hp
  · intro s hs n r c hp m h1 h2
    by_cases h : s ∈ cl
    · exact extra_sub h (nextra_atMost hp h1 h2)
    · rcases extra_cases hs with h' | ⟨s0, hs0, n0, r0, c0, m0, hp0, _, h0, rfl⟩ | ⟨r', rfl⟩
      · exact absurd h' h
      · simp [XS.atMostPart] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact extra_sub hs0 (nextra_atMost hp0 h1 (by omega))
      · simp [XS.atMostPart] at hp
  · intro s hs n r f hp
    by_cases h : s ∈ cl
    · exact selfOK_of_pair fun t ht => extra_sub h (nextra_selfGen hp t ht)
    · obtain ⟨c, rfl, ⟨m, r, d, rfl⟩ | ⟨r, rfl⟩⟩ := hx hs h <;>
        simp [XS.genPart, XS.exFiller, XS.atLeastPart] at hp
  · intro s hs n r c hp
    by_cases h : s ∈ cl
    · exact selfOK_of_pair fun t ht => extra_sub h (nextra_selfAt hp t ht)
    · rcases extra_cases hs with h' | ⟨s0, hs0, n0, r0, c0, m0, hp0, _, _, rfl⟩ | ⟨r', rfl⟩
      · exact absurd h' h
      · simp [XS.atMostPart] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact selfOK_of_pair fun t ht => extra_sub hs0 (nextra_selfAt hp0 t ht)
      · simp [XS.atMostPart] at hp

/-- The side conditions of the SHOIQ + Self completeness theorems hold for
`nclOf cl R` once they hold for the base closure `cl` and `R` lists the ABox
roles. -/
theorem nside_nclOf {T : XTerm} {cl : List XS} (hcl : XClosed T cl) {R : List Role}
    {inds : List Nat} {A : XABox}
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds)
    (hnomCl : ∀ i ∈ inds, (⟨.nom i, false⟩ : XS) ∈ cl)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds ∧ (⟨p.2, false⟩ : XS) ∈ cl)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds ∧ p.1 ∈ R)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    NSide T (nclOf cl R) inds A where
  closed := nclOf_closed hcl R
  noW := by
    intro s hs
    rcases extra_cases hs with h | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact hnoW s h
    · trivial
    · trivial
  selfS := by
    intro r hs
    rcases extra_cases hs with h | ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, h⟩
    · exact hselfS r h
    · simp at h
    · simp at h
  simple := by
    intro s hs n r c hp
    rcases extra_cases hs with h | ⟨s0, hs0, n0, r0, c0, m, hp0, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact hsimple s h n r c hp
    · simp [XS.atMostPart] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact hsimple s0 hs0 _ _ _ hp0
    · simp [XS.atMostPart] at hp
  nom := by
    intro i b hs
    rcases extra_cases hs with h | ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, h⟩
    · exact hnom i b h
    · simp at h
    · simp at h
  nomCl := fun i hi => base_sub (hnomCl i hi)
  types := fun p hp => ⟨(htypes p hp).1, base_sub (htypes p hp).2⟩
  roles := by
    intro p hp
    refine ⟨(hroles p hp).1, (hroles p hp).2.1, selfOK_of_pair fun t ht => ?_⟩
    simp only [nclOf, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨p.1, (hroles p hp).2.2, ht⟩
  diff := hdiff

end ContextCalculus.KoncludeHT
