import ContextCalculus.OWL.Datatypes.ValueFacetCells

/-!
# The cells of the OWL 2 value space are exact (v1.7.0 stage C4, part C)

`cellSpec`: for every list of base atoms, every value lies in a cell of
`cellsOf as`, and every cell has exactly `cellSize as c` values
(`SRIQD.CellSpec`).
-/

namespace ContextCalculus.OWL.Datatypes

open ContextCalculus.SRIQD (toE CellSpec)

/-- `x` lies strictly inside the gap `(lo, hi)`. -/
def InGap (lo hi : Option ℚ) (x : ℝ) : Prop :=
  (∀ a ∈ lo, (a : ℝ) < x) ∧ ∀ b ∈ hi, x < (b : ℝ)

section Gap

variable {P : List ℚ} {x : ℝ}

theorem maxBelow_none (h : maxBelow P x = none) : ∀ p ∈ P, ¬ (p : ℝ) < x := by
  classical
  intro p hp hpx
  unfold maxBelow at h
  rw [List.max?_eq_none_iff] at h
  have : p ∈ P.filter fun q : ℚ => decide ((q : ℝ) < x) := List.mem_filter.2 ⟨hp, by simpa using hpx⟩
  rw [h] at this
  simp at this

theorem maxBelow_some {a : ℚ} (h : maxBelow P x = some a) :
    a ∈ P ∧ (a : ℝ) < x ∧ ∀ p ∈ P, (p : ℝ) < x → p ≤ a := by
  classical
  unfold maxBelow at h
  rw [List.max?_eq_some_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ha, hax⟩ := List.mem_filter.1 h1
  refine ⟨ha, by simpa using hax, fun p hp hpx => h2 p (List.mem_filter.2 ⟨hp, by simpa using hpx⟩)⟩

theorem minAbove_none (h : minAbove P x = none) : ∀ p ∈ P, ¬ x < (p : ℝ) := by
  classical
  intro p hp hpx
  unfold minAbove at h
  rw [List.min?_eq_none_iff] at h
  have : p ∈ P.filter fun q : ℚ => decide (x < (q : ℝ)) := List.mem_filter.2 ⟨hp, by simpa using hpx⟩
  rw [h] at this
  simp at this

theorem minAbove_some {b : ℚ} (h : minAbove P x = some b) :
    b ∈ P ∧ x < (b : ℝ) ∧ ∀ p ∈ P, x < (p : ℝ) → b ≤ p := by
  classical
  unfold minAbove at h
  rw [List.min?_eq_some_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hb, hbx⟩ := List.mem_filter.1 h1
  refine ⟨hb, by simpa using hbx, fun p hp hpx => h2 p (List.mem_filter.2 ⟨hp, by simpa using hpx⟩)⟩

theorem maxBelow_eq_some {a : ℚ} (ha : a ∈ P) (hax : (a : ℝ) < x)
    (hmax : ∀ p ∈ P, (p : ℝ) < x → p ≤ a) : maxBelow P x = some a := by
  classical
  unfold maxBelow
  rw [List.max?_eq_some_iff]
  exact ⟨List.mem_filter.2 ⟨ha, by simpa using hax⟩, fun p hp => hmax p (List.mem_filter.1 hp).1
    (by simpa using (List.mem_filter.1 hp).2)⟩

theorem maxBelow_eq_none (h : ∀ p ∈ P, ¬ (p : ℝ) < x) : maxBelow P x = none := by
  classical
  unfold maxBelow
  rw [List.max?_eq_none_iff, List.filter_eq_nil_iff]
  intro p hp
  simpa using h p hp

theorem minAbove_eq_some {b : ℚ} (hb : b ∈ P) (hbx : x < (b : ℝ))
    (hmin : ∀ p ∈ P, x < (p : ℝ) → b ≤ p) : minAbove P x = some b := by
  classical
  unfold minAbove
  rw [List.min?_eq_some_iff]
  exact ⟨List.mem_filter.2 ⟨hb, by simpa using hbx⟩, fun p hp => hmin p (List.mem_filter.1 hp).1
    (by simpa using (List.mem_filter.1 hp).2)⟩

theorem minAbove_eq_none (h : ∀ p ∈ P, ¬ x < (p : ℝ)) : minAbove P x = none := by
  classical
  unfold minAbove
  rw [List.min?_eq_none_iff, List.filter_eq_nil_iff]
  intro p hp
  simpa using h p hp

/-- A real off the points lies in the gap of its neighbours, and that gap
is one of `gapPairs P`. -/
theorem gap_of_not_pt (hx : ∀ p ∈ P, (p : ℝ) ≠ x) :
    InGap (maxBelow P x) (minAbove P x) x ∧ (maxBelow P x, minAbove P x) ∈ gapPairs P := by
  have hin : InGap (maxBelow P x) (minAbove P x) x := by
    constructor
    · intro a ha
      exact (maxBelow_some ha).2.1
    · intro b hb
      exact (minAbove_some hb).2.1
  refine ⟨hin, ?_⟩
  unfold gapPairs
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨maxBelow P x, ?_, List.mem_map.2
    ⟨minAbove P x, ?_, rfl⟩⟩, ?_⟩
  · cases h : maxBelow P x with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, (maxBelow_some h).1, rfl⟩)
  · cases h : minAbove P x with
    | none => exact List.mem_append_right _ (List.mem_singleton_self _)
    | some b => exact List.mem_append_left _ (List.mem_map.2 ⟨b, (minAbove_some h).1, rfl⟩)
  · simp only [gapOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨?_, fun p hp => ?_⟩
    · cases h1 : maxBelow P x <;> cases h2 : minAbove P x <;> simp only [decide_eq_true_eq]
      rename_i a b
      have := (maxBelow_some h1).2.1
      have := (minAbove_some h2).2.1
      exact_mod_cast (show (a : ℝ) < b by linarith)
    · rcases lt_or_gt_of_ne (hx p hp) with hpx | hpx
      · -- `p` below `x`: at most the lower end
        cases h1 : maxBelow P x with
        | none => exact absurd hpx (maxBelow_none h1 p hp)
        | some a =>
          have := (maxBelow_some h1).2.2 p hp hpx
          simp [ltLo, not_lt.2 this]
      · cases h2 : minAbove P x with
        | none => exact absurd hpx (minAbove_none h2 p hp)
        | some b =>
          have := (minAbove_some h2).2.2 p hp hpx
          simp [ltHi, not_lt.2 this]

/-- A real inside a gap of `gapPairs P` is off the points and has that gap. -/
theorem of_mem_gapPairs {lo hi : Option ℚ} (hg : (lo, hi) ∈ gapPairs P) (hx : InGap lo hi x) :
    (∀ p ∈ P, (p : ℝ) ≠ x) ∧ maxBelow P x = lo ∧ minAbove P x = hi := by
  unfold gapPairs at hg
  obtain ⟨hmem, hok⟩ := List.mem_filter.1 hg
  obtain ⟨lo', hlo', hhi'⟩ := List.mem_flatMap.1 hmem
  obtain ⟨hi', hhi'', he⟩ := List.mem_map.1 hhi'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [gapOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨-, hnone⟩ := hok
  -- no point strictly inside
  have hout : ∀ p ∈ P, (p : ℝ) ≤ x → (∀ a ∈ lo', p ≤ a) ∧ (lo' = none → False) ∨ x ≤ p := by
    intro p hp hpx
    by_cases hxp : x ≤ p
    · exact Or.inr hxp
    · left
      have hpx' : (p : ℝ) < x := lt_of_not_ge hxp
      have hn := hnone p hp
      have hhi : ltHi p hi' = true := by
        cases hi' with
        | none => rfl
        | some b =>
          simp only [ltHi, decide_eq_true_eq]
          exact_mod_cast hpx'.trans (hx.2 b rfl)
      rw [hhi, Bool.and_true] at hn
      cases lo' with
      | none => simp [ltLo] at hn
      | some a =>
        simp only [ltLo, decide_eq_false_iff_not, not_lt] at hn
        exact ⟨fun a' ha' => by cases ha'; exact hn, by simp⟩
  have hout' : ∀ p ∈ P, x ≤ (p : ℝ) → (∀ b ∈ hi', b ≤ p) ∧ (hi' = none → False) ∨ (p : ℝ) ≤ x := by
    intro p hp hpx
    by_cases hxp : (p : ℝ) ≤ x
    · exact Or.inr hxp
    · left
      have hpx' : x < (p : ℝ) := lt_of_not_ge hxp
      have hn := hnone p hp
      have hlo : ltLo lo' p = true := by
        cases lo' with
        | none => rfl
        | some a =>
          simp only [ltLo, decide_eq_true_eq]
          exact_mod_cast (hx.1 a rfl).trans hpx'
      rw [hlo, Bool.true_and] at hn
      cases hi' with
      | none => simp [ltHi] at hn
      | some b =>
        simp only [ltHi, decide_eq_false_iff_not, not_lt] at hn
        exact ⟨fun b' hb' => by cases hb'; exact hn, by simp⟩
  have hnp : ∀ p ∈ P, (p : ℝ) ≠ x := by
    intro p hp hpx
    have hn := hnone p hp
    have h1 : ltLo lo' p = true := by
      cases lo' with
      | none => rfl
      | some a =>
        have := hx.1 a rfl
        rw [← hpx] at this
        simp only [ltLo, decide_eq_true_eq]
        exact_mod_cast this
    have h2 : ltHi p hi' = true := by
      cases hi' with
      | none => rfl
      | some b =>
        have := hx.2 b rfl
        rw [← hpx] at this
        simp only [ltHi, decide_eq_true_eq]
        exact_mod_cast this
    rw [h1, h2] at hn
    simp at hn
  refine ⟨hnp, ?_, ?_⟩
  · cases lo' with
    | none =>
      refine maxBelow_eq_none fun p hp hpx => ?_
      rcases hout p hp hpx.le with ⟨-, h2⟩ | h
      · exact h2 rfl
      · linarith
    | some a =>
      have haP : a ∈ P := by
        rcases List.mem_cons.1 hlo' with h | h
        · cases h
        · obtain ⟨a', ha', he⟩ := List.mem_map.1 h
          cases he
          exact ha'
      refine maxBelow_eq_some haP (hx.1 a rfl) fun p hp hpx => ?_
      rcases hout p hp hpx.le with ⟨h1, -⟩ | h
      · exact h1 a rfl
      · linarith
  · cases hi' with
    | none =>
      refine minAbove_eq_none fun p hp hpx => ?_
      rcases hout' p hp hpx.le with ⟨-, h2⟩ | h
      · exact h2 rfl
      · linarith
    | some b =>
      have hbP : b ∈ P := by
        rcases List.mem_append.1 hhi'' with h | h
        · obtain ⟨b', hb', he⟩ := List.mem_map.1 h
          cases he
          exact hb'
        · simp at h
      refine minAbove_eq_some hbP (hx.2 b rfl) fun p hp hpx => ?_
      rcases hout' p hp hpx.le with ⟨h1, -⟩ | h
      · exact h1 b rfl
      · linarith

end Gap

/-! ## Points and the cell of a value -/

/-! ## Float indices -/

section FloatIdx

theorem foldl_max_spec : ∀ (l : List Int) (a : Int),
    (l.foldl max a = a ∨ l.foldl max a ∈ l) ∧ a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec l (max a y)
    simp only [List.foldl_cons]
    refine ⟨?_, le_trans (le_max_left _ _) h2, ?_⟩
    · rcases h1 with h | h
      · rw [h]; rcases max_choice a y with h' | h' <;> rw [h'] <;> simp
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_trans (le_max_right _ _) h2
      · exact h3 x hx

theorem foldl_min_spec : ∀ (l : List Int) (a : Int),
    (l.foldl min a = a ∨ l.foldl min a ∈ l) ∧ l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x
  | [], a => by simp
  | y :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec l (min a y)
    simp only [List.foldl_cons]
    refine ⟨?_, le_trans h2 (min_le_left _ _), ?_⟩
    · rcases h1 with h | h
      · rw [h]; rcases min_choice a y with h' | h' <;> rw [h'] <;> simp
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_trans h2 (min_le_right _ _)
      · exact h3 x hx

variable {P : List Int} {N z : Int}

theorem fBelow_spec (hz : -N - 1 < z) :
    (fBelow P N z = -N - 1 ∨ fBelow P N z ∈ P) ∧ fBelow P N z < z ∧
      ∀ p ∈ P, p < z → p ≤ fBelow P N z := by
  obtain ⟨h1, -, h3⟩ := foldl_max_spec (P.filter (· < z)) (-N - 1)
  unfold fBelow
  refine ⟨?_, ?_, fun p hp hpz => h3 p (List.mem_filter.2 ⟨hp, by simpa using hpz⟩)⟩
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.1 h).1
  · rcases h1 with h | h
    · rw [h]; exact hz
    · simpa using (List.mem_filter.1 h).2

theorem fAbove_spec (hz : z < N + 1) :
    (fAbove P N z = N + 1 ∨ fAbove P N z ∈ P) ∧ z < fAbove P N z ∧
      ∀ p ∈ P, z < p → fAbove P N z ≤ p := by
  obtain ⟨h1, -, h3⟩ := foldl_min_spec (P.filter (z < ·)) (N + 1)
  unfold fAbove
  refine ⟨?_, ?_, fun p hp hpz => h3 p (List.mem_filter.2 ⟨hp, by simpa using hpz⟩)⟩
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.1 h).1
  · rcases h1 with h | h
    · rw [h]; exact hz
    · simpa using (List.mem_filter.1 h).2

theorem mem_fPairs {lo hi : Int} :
    (lo, hi) ∈ fPairs P N ↔ (lo = -N - 1 ∨ lo ∈ P) ∧ (hi ∈ P ∨ hi = N + 1) ∧ lo < hi ∧
      ∀ p ∈ P, ¬ (lo < p ∧ p < hi) := by
  simp only [fPairs, List.mem_filter, List.mem_flatMap, List.mem_cons, List.mem_map,
    List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq, fGapOK, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨lo', hlo, hi', hhi, rfl, rfl⟩, hlt, hp⟩
    refine ⟨hlo, hhi, hlt, fun p hpP ⟨h1, h2⟩ => ?_⟩
    rcases hp p hpP with h | h <;> exact h (by assumption)
  · rintro ⟨hlo, hhi, hlt, hp⟩
    refine ⟨⟨lo, hlo, hi, hhi, rfl, rfl⟩, hlt, fun p hpP => ?_⟩
    by_cases h1 : lo < p
    · exact Or.inr fun h2 => hp p hpP ⟨h1, h2⟩
    · exact Or.inl h1

/-- The interval of an index off `P` is a pair of `fPairs`. -/
theorem fPair_of (hP : ∀ p ∈ P, -N ≤ p ∧ p ≤ N) (hz1 : -N ≤ z) (hz2 : z ≤ N) (hzP : z ∉ P) :
    (fBelow P N z, fAbove P N z) ∈ fPairs P N := by
  obtain ⟨b1, b2, b3⟩ := fBelow_spec (P := P) (N := N) (z := z) (by omega)
  obtain ⟨a1, a2, a3⟩ := fAbove_spec (P := P) (N := N) (z := z) (by omega)
  refine mem_fPairs.2 ⟨b1, a1.symm, by omega, fun p hp ⟨h1, h2⟩ => ?_⟩
  rcases lt_trichotomy p z with h | h | h
  · have := b3 p hp h; omega
  · exact hzP (h ▸ hp)
  · have := a3 p hp h; omega

/-- The indices of an interval of `fPairs`. -/
theorem fPair_iff (hP : ∀ p ∈ P, -N ≤ p ∧ p ≤ N) {lo hi : Int} (hg : (lo, hi) ∈ fPairs P N)
    (hz1 : -N ≤ z) (hz2 : z ≤ N) :
    (z ∉ P ∧ fBelow P N z = lo ∧ fAbove P N z = hi) ↔ lo < z ∧ z < hi := by
  obtain ⟨hlo, hhi, hlt, hgap⟩ := mem_fPairs.1 hg
  obtain ⟨b1, b2, b3⟩ := fBelow_spec (P := P) (N := N) (z := z) (by omega)
  obtain ⟨a1, a2, a3⟩ := fAbove_spec (P := P) (N := N) (z := z) (by omega)
  constructor
  · rintro ⟨-, rfl, rfl⟩
    exact ⟨b2, a2⟩
  · rintro ⟨h1, h2⟩
    have hzP : z ∉ P := fun hz => hgap z hz ⟨h1, h2⟩
    refine ⟨hzP, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · rcases b1 with h | h
      · rw [h]; rcases hlo with h' | h'
        · omega
        · have := hP lo h'; omega
      · by_contra hc
        exact hgap _ h ⟨by omega, by omega⟩
    · rcases hlo with h | h
      · rw [h]; exact (foldl_max_spec _ _).2.1
      · exact b3 lo h h1
    · rcases hhi with h | h
      · exact a3 hi h h2
      · rw [h]; exact (foldl_min_spec _ _).2.1
    · rcases a1 with h | h
      · rw [h]; rcases hhi with h' | h'
        · have := hP hi h'; omega
        · omega
      · by_contra hc
        exact hgap _ h ⟨by omega, by omega⟩

end FloatIdx

section CellOf

variable {as : List BAtom}

theorem others_not_num {a : BAtom} {w : ValOf ℚ} (h : w ∈ a.others) (q : ℚ) : w ≠ .num q := by
  rcases a with k | ⟨k, bs⟩ | _ | w' | ⟨k, bs⟩ | ⟨k, bs⟩ | ⟨k, bs⟩
  all_goals simp only [BAtom.others, List.not_mem_nil] at h
  · cases w' <;> simp_all
  · rintro rfl
    simp [fpOrd] at h

theorem otherPts_not_num {w : ValOf ℚ} (h : w ∈ otherPts as) (q : ℚ) : w ≠ .num q := by
  unfold otherPts at h
  rcases List.mem_append.1 (List.mem_dedup.1 h) with h | h
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 h
    exact others_not_num ha q
  · simp at h
    rcases h with rfl | rfl <;> simp

theorem toVal_num (q : ℚ) : toVal (.num q) = .num (q : ℝ) := rfl

theorem toVal_eq_num {w : ValOf ℚ} {x : ℝ} : toVal w = .num x ↔ ∃ q : ℚ, w = .num q ∧ (q : ℝ) = x := by
  cases w <;> simp [toVal, ValOf.map]

/-- A real is a point iff it is a numeric point. -/
theorem num_pt_iff {x : ℝ} : (∃ w ∈ allPts as, toVal w = .num x) ↔ ∃ q ∈ numPts as, (q : ℝ) = x := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨q, rfl, hq⟩ := toVal_eq_num.1 he
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨q', hq', he'⟩ := List.mem_map.1 h
      cases he'
      exact ⟨q, hq', hq⟩
    · exact absurd rfl (otherPts_not_num h q)
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.num q, List.mem_append_left _ (List.mem_map_of_mem hq), rfl⟩

theorem restCell_ne_pt (v : Val) (w : ValOf ℚ) : restCell as v ≠ .pt w := by
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp only [restCell] <;> (try split_ifs) <;> simp

theorem restCell_ne_gap (v : Val) (lo hi : Option ℚ) (c : Fin 4) : restCell as v ≠ .gap lo hi c := by
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
    simp only [restCell] <;> (try split_ifs) <;> simp

theorem restCell_mem {v : Val} (hf : ∀ x, v ≠ .dbl x) (hg : ∀ x, v ≠ .flt x) :
    restCell as v ∈ restCells as := by
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n
  all_goals first
    | exact absurd rfl (hf _)
    | exact absurd rfl (hg _)
    | (simp only [restCell] <;> (try split_ifs) <;> simp [restCells])

theorem restCell_float_not_mem {v : Val} (h : restCell as v ∈ restCells as) :
    (∀ x, v ≠ .dbl x) ∧ ∀ x, v ≠ .flt x := by
  refine ⟨?_, ?_⟩ <;> rintro x rfl <;> simp [restCell, restCells] at h

theorem fCell_ne_pt (d : Bool) (as : List BAtom) (b : Bool) (z : Int) (w : ValOf ℚ) :
    fCell d as b z ≠ .pt w := by
  unfold fCell; split_ifs <;> simp

theorem fCell_ne_gap (d : Bool) (as : List BAtom) (b : Bool) (z : Int) (lo hi : Option ℚ) (c : Fin 4) :
    fCell d as b z ≠ .gap lo hi c := by
  unfold fCell; split_ifs <;> simp

theorem fCell_not_rest (d : Bool) (as : List BAtom) (b : Bool) (z : Int) :
    fCell d as b z ∉ restCells as := by
  unfold fCell; split_ifs <;> simp [restCells]

def isValidTime : Val → Bool
  | .time t z => decQ t && offOK z
  | _ => false

theorem tCell_ne_pt (as : List BAtom) (tz : Bool) (t : ℚ) (w : ValOf ℚ) :
    tCell as tz t ≠ .pt w := by
  classical
  unfold tCell; split_ifs <;> simp

theorem tCell_ne_gap (as : List BAtom) (tz : Bool) (t : ℚ) (lo hi : Option ℚ) (c : Fin 4) :
    tCell as tz t ≠ .gap lo hi c := by
  classical
  unfold tCell; split_ifs <;> simp

theorem tCell_not_rest (as : List BAtom) (tz : Bool) (t : ℚ) :
    tCell as tz t ∉ restCells as := by
  classical
  unfold tCell; split_ifs <;> simp [restCells]

theorem tCell_mem (tz : Bool) (t : ℚ) : tCell as tz t ∈ tCells tz as := by
  classical
  unfold tCell tCells
  split_ifs with ht
  · exact List.mem_append_left _ (List.mem_map_of_mem ht)
  · have hx : ∀ q ∈ timePts as, (q : ℝ) ≠ (t : ℝ) := fun q hq h => ht (by
      have : q = t := by exact_mod_cast h
      exact this ▸ hq)
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, (gap_of_not_pt hx).2, rfl⟩)

theorem cellOf_pt {w : ValOf ℚ} (hw : w ∈ allPts as) : cellOf as (toVal w) = .pt w := by
  classical
  have h : ∃ w' ∈ allPts as, toVal w' = toVal w := ⟨w, hw, rfl⟩
  unfold cellOf
  rw [dif_pos h]
  congr 1
  exact toVal_injective h.choose_spec.2

theorem cellOf_eq_pt_iff {v : Val} {w : ValOf ℚ} :
    cellOf as v = .pt w ↔ w ∈ allPts as ∧ toVal w = v := by
  classical
  constructor
  · intro hc
    unfold cellOf at hc
    split_ifs at hc with h
    · cases hc
      exact h.choose_spec
    · cases v with
      | num x => cases hc
      | dbl x => exact absurd hc (fCell_ne_pt _ _ _ _ _)
      | flt x => exact absurd hc (fCell_ne_pt _ _ _ _ _)
      | time t z =>
        dsimp only at hc
        split_ifs at hc
        exact absurd hc (tCell_ne_pt _ _ _ _)
      | _ => exact absurd hc (restCell_ne_pt _ _)
  · rintro ⟨hw, rfl⟩
    exact cellOf_pt hw

theorem cellOf_num_gap {x : ℝ} (hx : ∀ q ∈ numPts as, (q : ℝ) ≠ x) :
    cellOf as (.num x) = .gap (maxBelow (numPts as) x) (minAbove (numPts as) x) (numClass x) := by
  classical
  have h : ¬ ∃ w ∈ allPts as, toVal w = .num x := fun h => by
    obtain ⟨q, hq, he⟩ := num_pt_iff.1 h
    exact hx q hq he
  unfold cellOf
  rw [dif_neg h]

theorem cellOf_time {t : ℚ} {z : Option Int} (hv : ¬ ∃ w ∈ allPts as, toVal w = .time t z)
    (hok : (decQ t && offOK z) = true) :
    cellOf as (.time t z) = tCell as z.isSome t := by
  classical
  unfold cellOf
  rw [dif_neg hv]
  dsimp only
  rw [if_pos hok]

theorem cellOf_rest {v : Val} (hv : ¬ ∃ w ∈ allPts as, toVal w = v) (hn : ∀ x, v ≠ .num x)
    (hf : ∀ x, v ≠ .dbl x) (hg : ∀ x, v ≠ .flt x) (ht : isValidTime v = false) :
    cellOf as v = restCell as v := by
  classical
  unfold cellOf
  rw [dif_neg hv]
  cases v with
  | num x => exact absurd rfl (hn x)
  | dbl x => exact absurd rfl (hf x)
  | flt x => exact absurd rfl (hg x)
  | time t z =>
    simp only [isValidTime] at ht
    dsimp only
    rw [if_neg (by rw [ht]; decide)]
    rfl
  | _ => rfl

theorem cellOf_dbl {x : FloatV 11 52} (hv : ¬ ∃ w ∈ allPts as, toVal w = .dbl x) :
    cellOf as (.dbl x) = fCell true as (decide (x = .nan)) x.ord := by
  classical
  unfold cellOf
  rw [dif_neg hv]

theorem cellOf_flt {x : FloatV 8 23} (hv : ¬ ∃ w ∈ allPts as, toVal w = .flt x) :
    cellOf as (.flt x) = fCell false as (decide (x = .nan)) x.ord := by
  classical
  unfold cellOf
  rw [dif_neg hv]

/-- The index of a float value of type `d`. -/
def fIdx : Bool → Val → Option Int
  | true, .dbl x => if x = .nan then none else some x.ord
  | false, .flt x => if x = .nan then none else some x.ord
  | _, _ => none

theorem fpOrd_eq (d : Bool) (w : ValOf ℚ) : fpOrd d w = fIdx d (toVal w) := by
  cases d <;> cases w <;> rfl

theorem fIdx_mem {d : Bool} {v : Val} {z : Int} (h : fIdx d v = some z) :
    -fTop d ≤ z ∧ z ≤ fTop d := by
  cases d <;> cases v <;> simp only [fIdx, reduceCtorEq] at h
  all_goals
    split_ifs at h with hx
    cases h
    exact FloatV.ord_mem (by norm_num) hx

theorem fOrds_mem {d : Bool} {z : Int} (h : z ∈ fOrds d as) : -fTop d ≤ z ∧ z ≤ fTop d := by
  obtain ⟨w, -, hw⟩ := List.mem_filterMap.1 (List.mem_dedup.1 h)
  rw [fpOrd_eq] at hw
  exact fIdx_mem hw

theorem fIdx_pt {d : Bool} {w : ValOf ℚ} (hw : w ∈ allPts as) {z : Int}
    (h : fIdx d (toVal w) = some z) : z ∈ fOrds d as := by
  have hw' : w ∈ otherPts as := by
    rcases List.mem_append.1 hw with h' | h'
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h'
      cases d <;> simp [fIdx, toVal, ValOf.map] at h
    · exact h'
  exact List.mem_dedup.2 (List.mem_filterMap.2 ⟨w, hw', by rw [fpOrd_eq]; exact h⟩)

theorem fCell_mem (d : Bool) (b : Bool) {z : Int} (hz : -fTop d ≤ z ∧ z ≤ fTop d) :
    fCell d as b z ∈ fCells d as := by
  unfold fCell fCells
  split_ifs with h1 h2
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h2))
  · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨_, fPair_of
      (fun p hp => fOrds_mem hp) hz.1 hz.2 h2, rfl⟩))

/-- The values of the float cells, off the points. -/
theorem cellOf_eq_f_iff {v : Val} (hv : ¬ ∃ w ∈ allPts as, toVal w = v) (d : Bool) :
    (cellOf as v = .fN d ↔ v = toVal (nanOf d)) ∧
    (∀ p, cellOf as v = .fA d p ↔ fIdx d v = some p ∧ p ∈ fOrds d as) ∧
    (∀ lo hi, cellOf as v = .fI d lo hi ↔ ∃ z, fIdx d v = some z ∧ z ∉ fOrds d as ∧
      fBelow (fOrds d as) (fTop d) z = lo ∧ fAbove (fOrds d as) (fTop d) z = hi) := by
  classical
  unfold cellOf
  rw [dif_neg hv]
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n
  · cases d <;> simp [fIdx, nanOf, toVal, ValOf.map]
  · cases d <;> simp only [fCell, fIdx, nanOf, toVal, ValOf.map] <;> split_ifs <;> simp_all
  · cases d <;> simp only [fCell, fIdx, nanOf, toVal, ValOf.map] <;> split_ifs <;> simp_all
  all_goals cases d <;> simp only [restCell, fIdx, nanOf, toVal, ValOf.map, tCell] <;> (try split_ifs) <;>
    simp

/-- Every value lies in a cell of the list. -/
theorem cellOf_mem (v : Val) : cellOf as v ∈ cellsOf as := by
  classical
  unfold cellsOf
  rw [List.mem_dedup]
  by_cases hv : ∃ w ∈ allPts as, toVal w = v
  · obtain ⟨w, hw, rfl⟩ := hv
    rw [cellOf_pt hw]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hw))
  · cases v with
    | num x =>
      have hx : ∀ q ∈ numPts as, (q : ℝ) ≠ x := fun q hq he => hv (num_pt_iff.2 ⟨q, hq, he⟩)
      rw [cellOf_num_gap hx]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨_, (gap_of_not_pt hx).2, ?_⟩))
      simp only [List.mem_cons, List.mem_map, List.not_mem_nil]
      generalize numClass x = c
      fin_cases c <;> simp
    | dbl x =>
      rw [cellOf_dbl hv]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_))))
      by_cases hx : x = .nan
      · simp only [hx, decide_true, fCell, if_true, fCells]; exact List.mem_cons_self
      · exact fCell_mem true _ (fIdx_mem (v := .dbl x) (by simp [fIdx, hx]))
    | flt x =>
      rw [cellOf_flt hv]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))
      by_cases hx : x = .nan
      · simp only [hx, decide_true, fCell, if_true, fCells]; exact List.mem_cons_self
      · exact fCell_mem false _ (fIdx_mem (v := .flt x) (by simp [fIdx, hx]))
    | time t z =>
      by_cases hok : (decQ t && offOK z) = true
      · rw [cellOf_time hv hok]
        cases htz : z.isSome
        · exact List.mem_append_right _ (List.mem_append_right _ (htz ▸ tCell_mem z.isSome t))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
            (htz ▸ tCell_mem z.isSome t)))
      · have hht : isValidTime (.time t z) = false := Bool.eq_false_iff.2 hok
        rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) hht]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (restCell_mem (by intro x h; cases h) (by intro x h; cases h))))))
    | _ =>
      rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) rfl]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (restCell_mem (by intro x h; cases h) (by intro x h; cases h))))))

/-- The values of a gap cell. -/
theorem cellOf_eq_gap_iff {v : Val} {lo hi : Option ℚ} {c : Fin 4} (hg : (lo, hi) ∈ gapPairs (numPts as)) :
    cellOf as v = .gap lo hi c ↔ ∃ x, v = .num x ∧ InGap lo hi x ∧ numClass x = c := by
  classical
  constructor
  · intro hc
    by_cases hv : ∃ w ∈ allPts as, toVal w = v
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [cellOf_pt hw] at hc
      cases hc
    · cases v with
      | num x =>
        have hx : ∀ q ∈ numPts as, (q : ℝ) ≠ x := fun q hq he => hv (num_pt_iff.2 ⟨q, hq, he⟩)
        rw [cellOf_num_gap hx] at hc
        simp only [Cell.gap.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact ⟨x, rfl, (gap_of_not_pt hx).1, rfl⟩
      | dbl x =>
        rw [cellOf_dbl hv] at hc
        exact absurd hc (fCell_ne_gap _ _ _ _ _ _ _)
      | flt x =>
        rw [cellOf_flt hv] at hc
        exact absurd hc (fCell_ne_gap _ _ _ _ _ _ _)
      | time t z =>
        by_cases hok : (decQ t && offOK z) = true
        · rw [cellOf_time hv hok] at hc
          exact absurd hc (tCell_ne_gap _ _ _ _ _ _)
        · have hht : isValidTime (.time t z) = false := Bool.eq_false_iff.2 hok
          rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) hht] at hc
          exact absurd hc (restCell_ne_gap _ _ _ _)
      | _ =>
        rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) rfl] at hc
        exact absurd hc (restCell_ne_gap _ _ _ _)
  · rintro ⟨x, rfl, hx, rfl⟩
    obtain ⟨hnp, h1, h2⟩ := of_mem_gapPairs hg hx
    rw [cellOf_num_gap hnp, h1, h2]

end CellOf

/-! ## Classes of reals and witnesses -/

section Witness

theorem numClass_zero {x : ℝ} : numClass x = 0 ↔ ∃ z : ℤ, x = z := by
  classical
  unfold numClass
  split_ifs with h1 h2 <;> simp_all

theorem numClass_one {x : ℝ} : numClass x = 1 ↔ (¬ ∃ z : ℤ, x = z) ∧ IsDecimalR x := by
  classical
  unfold numClass
  split_ifs with h1 h2 <;> simp_all

theorem numClass_two {x : ℝ} :
    numClass x = 2 ↔ (¬ ∃ z : ℤ, x = z) ∧ ¬ IsDecimalR x ∧ ∃ q : ℚ, x = q := by
  classical
  unfold numClass
  split_ifs with h1 h2 h3 <;> simp_all

theorem numClass_three {x : ℝ} :
    numClass x = 3 ↔ (¬ ∃ z : ℤ, x = z) ∧ ¬ IsDecimalR x ∧ ¬ ∃ q : ℚ, x = q := by
  classical
  unfold numClass
  split_ifs with h1 h2 h3 <;> simp_all

theorem isDecimalR_cast (q : ℚ) : IsDecimalR (q : ℝ) ↔ IsDecimalQ q := by
  constructor
  · rintro ⟨z, k, h⟩
    refine ⟨z, k, ?_⟩
    exact_mod_cast h
  · rintro ⟨z, k, h⟩
    refine ⟨z, k, ?_⟩
    rw [h]
    push_cast
    rfl

theorem rat_of_isDecimalR {x : ℝ} (h : IsDecimalR x) : ∃ q : ℚ, x = q := by
  obtain ⟨z, k, rfl⟩ := h
  exact ⟨(z : ℚ) / 10 ^ k, by push_cast; rfl⟩

/-- Infinitely many decimals that are not integers between two rationals. -/
theorem dec_witness {c d : ℚ} (hcd : c < d) :
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ n, (c : ℝ) < f n ∧ f n < d ∧ numClass (f n) = 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (d - c)) (show (1 : ℚ) < 10 by norm_num)
  have hdc : 0 < d - c := sub_pos.2 hcd
  have hk' : 2 / (10 : ℚ) ^ k < d - c := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hdc] at hk
    linarith
  let z : ℤ := ⌊c * 10 ^ k⌋ + 1
  have hz1 : c < (z : ℚ) / 10 ^ k := by
    rw [lt_div_iff₀ (by positivity)]
    have := Int.lt_floor_add_one (c * 10 ^ k)
    push_cast [z]
    linarith
  have hz2 : (z : ℚ) / 10 ^ k ≤ c + 1 / 10 ^ k := by
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    have := Int.floor_le (c * 10 ^ k)
    push_cast [z]
    linarith
  let g : ℕ → ℚ := fun n => (z : ℚ) / 10 ^ k + 1 / 10 ^ (k + n + 1)
  refine ⟨fun n => ((g n : ℚ) : ℝ), ?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro n n' h
    simp only at h
    have h' : g n = g n' := by exact_mod_cast h
    simp only [g, add_right_inj, one_div, inv_inj] at h'
    have h'' : (10 : ℕ) ^ (k + n + 1) = 10 ^ (k + n' + 1) := by exact_mod_cast h'
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h''
    omega
  · have : c < g n := by
      have : (0 : ℚ) < 1 / 10 ^ (k + n + 1) := by positivity
      simp only [g]; linarith
    show (c : ℝ) < (g n : ℝ)
    exact_mod_cast this
  · have : g n < d := by
      have h1 : (1 : ℚ) / 10 ^ (k + n + 1) ≤ 1 / 10 ^ k := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (1 : ℚ) / 10 ^ k + 1 / 10 ^ k = 2 / 10 ^ k := by ring
      simp only [g]; linarith
    show (g n : ℝ) < d
    exact_mod_cast this
  · show numClass (g n : ℝ) = 1
    rw [numClass_one]
    have hg : g n = ((z * 10 ^ (n + 1) + 1 : ℤ) : ℚ) / 10 ^ (k + n + 1) := by
      simp only [g]
      push_cast
      field_simp
      ring
    refine ⟨?_, (isDecimalR_cast _).2 ⟨_, _, hg⟩⟩
    rintro ⟨w, hw⟩
    have hw' : g n = w := by exact_mod_cast hw
    rw [hg, div_eq_iff (by positivity)] at hw'
    have hint : (z * 10 ^ (n + 1) + 1 : ℤ) = w * 10 ^ (k + n + 1) := by exact_mod_cast hw'
    have e1 : (10 : ℤ) ^ (n + 1) = 10 * 10 ^ n := by ring
    have e2 : (10 : ℤ) ^ (k + n + 1) = 10 * 10 ^ (k + n) := by ring
    rw [e1, e2] at hint
    have : (10 : ℤ) * (z * 10 ^ n) + 1 = 10 * (w * 10 ^ (k + n)) := by linarith
    omega

/-- Infinitely many rationals that are not decimals between two rationals. -/
theorem rat_witness {c d : ℚ} (hcd : c < d) :
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ n, (c : ℝ) < f n ∧ f n < d ∧ numClass (f n) = 2 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (d - c)) (show (1 : ℚ) < 10 by norm_num)
  have hdc : 0 < d - c := sub_pos.2 hcd
  have hk' : 2 / (10 : ℚ) ^ k < d - c := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hdc] at hk
    linarith
  let z : ℤ := ⌊c * 10 ^ k⌋ + 1
  have hz1 : c < (z : ℚ) / 10 ^ k := by
    rw [lt_div_iff₀ (by positivity)]
    have := Int.lt_floor_add_one (c * 10 ^ k)
    push_cast [z]
    linarith
  have hz2 : (z : ℚ) / 10 ^ k ≤ c + 1 / 10 ^ k := by
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    have := Int.floor_le (c * 10 ^ k)
    push_cast [z]
    linarith
  let g : ℕ → ℚ := fun n => (z : ℚ) / 10 ^ k + 1 / (3 * 10 ^ (k + n + 1))
  refine ⟨fun n => ((g n : ℚ) : ℝ), ?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro n n' h
    simp only at h
    have h' : g n = g n' := by exact_mod_cast h
    simp only [g, add_right_inj, one_div, inv_inj] at h'
    have h'' : (10 : ℕ) ^ (k + n + 1) = 10 ^ (k + n' + 1) := by
      have : (10 : ℚ) ^ (k + n + 1) = 10 ^ (k + n' + 1) := by linarith
      exact_mod_cast this
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h''
    omega
  · have : c < g n := by
      have : (0 : ℚ) < 1 / (3 * 10 ^ (k + n + 1)) := by positivity
      simp only [g]; linarith
    show (c : ℝ) < (g n : ℝ)
    exact_mod_cast this
  · have : g n < d := by
      have h1 : (1 : ℚ) / (3 * 10 ^ (k + n + 1)) ≤ 1 / 10 ^ k := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (10 : ℚ) ^ k ≤ 10 ^ (k + n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [pow_pos (show (0 : ℚ) < 10 by norm_num) (k + n + 1)]
      have h2 : (1 : ℚ) / 10 ^ k + 1 / 10 ^ k = 2 / 10 ^ k := by ring
      simp only [g]; linarith
    show (g n : ℝ) < d
    exact_mod_cast this
  · show numClass (g n : ℝ) = 2
    have hg : g n = ((3 * z * 10 ^ (n + 1) + 1 : ℤ) : ℚ) / (3 * 10 ^ (k + n + 1)) := by
      simp only [g]
      push_cast
      field_simp
      ring
    have hnd : ¬ IsDecimalQ (g n) := by
      rintro ⟨w, j, hw⟩
      rw [hg, div_eq_div_iff (by positivity) (by positivity)] at hw
      have hint : ((3 * z * 10 ^ (n + 1) + 1 : ℤ)) * 10 ^ j = w * (3 * 10 ^ (k + n + 1)) := by
        exact_mod_cast hw
      have := congrArg (Int.cast : ℤ → ZMod 3) hint
      push_cast at this
      have h3 : (3 : ZMod 3) = 0 := rfl
      have h10 : (10 : ZMod 3) = 1 := rfl
      rw [h3, h10] at this
      simp at this
      exact absurd this (by decide)
    rw [numClass_two]
    refine ⟨?_, fun hd => hnd ((isDecimalR_cast _).1 hd), ⟨g n, rfl⟩⟩
    rintro ⟨w, hw⟩
    exact hnd ⟨w, 0, by
      have : g n = w := by exact_mod_cast hw
      rw [this]; simp⟩

theorem sqrt_two_lt_two : √2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Infinitely many reals that are not decimals between two rationals. -/
theorem other_witness {c d : ℚ} (hcd : c < d) :
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ n, (c : ℝ) < f n ∧ f n < d ∧ numClass (f n) = 3 := by
  have hdc : (0 : ℝ) < d - c := by exact_mod_cast sub_pos.2 hcd
  have hs1 : 0 < √2 - 1 := by linarith [Real.one_lt_sqrt_two]
  have hs2 : √2 - 1 < 1 := by linarith [sqrt_two_lt_two]
  let f : ℕ → ℝ := fun n => c + (d - c) * ((√2 - 1) / (n + 2))
  refine ⟨f, ?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro n n' h
    simp only [f, add_right_inj] at h
    have h2 : (√2 - 1) / ((n : ℝ) + 2) = (√2 - 1) / ((n' : ℝ) + 2) :=
      mul_left_cancel₀ hdc.ne' h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have : ((n : ℝ) + 2) = n' + 2 := by
      have := mul_left_cancel₀ hs1.ne' (by linarith : (√2 - 1) * ((n' : ℝ) + 2) = (√2 - 1) * (n + 2))
      linarith
    exact_mod_cast (by linarith : (n : ℝ) = n')
  · have : 0 < (d - c) * ((√2 - 1) / ((n : ℝ) + 2)) := by positivity
    simp only [f]; linarith
  · have h1 : (√2 - 1) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : (d - c) * ((√2 - 1) / ((n : ℝ) + 2)) < (d - c) * 1 := mul_lt_mul_of_pos_left h1 hdc
    simp only [f]; push_cast at this ⊢; linarith
  · have hirr : Irrational (f n) := by
      have h1 : Irrational (√2 - 1) := by
        have := irrational_sqrt_two.sub_intCast 1
        simpa using this
      have hq : ((d - c) / (n + 2) : ℚ) ≠ 0 := by
        have : (0 : ℚ) < (n : ℚ) + 2 := by positivity
        exact div_ne_zero (sub_pos.2 hcd).ne' this.ne'
      have h2 := (h1.ratCast_mul hq).ratCast_add c
      convert h2 using 1
      simp only [f]
      push_cast
      ring
    rw [numClass_three]
    refine ⟨?_, fun hd => ?_, fun ⟨q, hq⟩ => hirr ⟨q, hq.symm⟩⟩
    · rintro ⟨z, hz⟩
      exact hirr ⟨z, by rw [hz]; push_cast; rfl⟩
    · obtain ⟨q, hq⟩ := rat_of_isDecimalR hd
      exact hirr ⟨q, hq.symm⟩

end Witness

/-! ## Sizes -/

section Sizes

variable {as : List BAtom}

theorem encard_pt {w : ValOf ℚ} (hw : w ∈ allPts as) : {v | cellOf as v = .pt w}.encard = 1 := by
  have : {v | cellOf as v = .pt w} = {toVal w} := by
    ext v
    simp only [Set.mem_setOf_eq, cellOf_eq_pt_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.2.symm, fun h => ⟨hw, h.symm⟩⟩
  rw [this, Set.encard_singleton]

/-- A cell with infinitely many values off the points is infinite. -/
theorem encard_top_of_inj {c : Cell} (f : ℕ → Val) (hf : Function.Injective f)
    (hc : ∀ n, (¬ ∃ w ∈ allPts as, toVal w = f n) → cellOf as (f n) = c) :
    {v | cellOf as v = c}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  have hB : (toVal '' {w | w ∈ allPts as}).Finite := (List.finite_toSet _).image _
  refine ((Set.infinite_range_of_injective hf).diff hB).mono ?_
  rintro v ⟨⟨n, rfl⟩, hn⟩
  refine hc n fun ⟨w, hw, he⟩ => hn ⟨w, hw, he⟩

theorem gapPairs_lt {P : List ℚ} {lo hi : Option ℚ} (hg : (lo, hi) ∈ gapPairs P) :
    ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
  intro a ha b hb
  cases ha
  cases hb
  have := (List.mem_filter.1 hg).2
  simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- The lower end of a rational interval inside a gap. -/
def gc : Option ℚ → Option ℚ → ℚ
  | some a, _ => a
  | none, some b => b - 1
  | none, none => 0

/-- The upper end of a rational interval inside a gap. -/
def gd : Option ℚ → Option ℚ → ℚ
  | _, some b => b
  | some a, none => a + 1
  | none, none => 1

theorem gc_lt_gd {lo hi : Option ℚ} (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) : gc lo hi < gd lo hi := by
  rcases lo with _ | a <;> rcases hi with _ | b <;> simp only [gc, gd]
  · norm_num
  · linarith
  · linarith
  · exact h a rfl b rfl

theorem inGap_mk {lo hi : Option ℚ} {x : ℝ} (h1 : ∀ a, lo = some a → (a : ℝ) < x)
    (h2 : ∀ b, hi = some b → x < (b : ℝ)) : InGap lo hi x :=
  ⟨fun a ha => h1 a ha, fun b hb => h2 b hb⟩

theorem inGap_of {lo hi : Option ℚ} {x : ℝ} (h1 : (gc lo hi : ℝ) < x) (h2 : x < gd lo hi) :
    InGap lo hi x := by
  rcases lo with _ | a <;> rcases hi with _ | b <;> simp only [gc, gd] at h1 h2 <;>
    refine inGap_mk ?_ ?_ <;> intro c hc <;> simp only [reduceCtorEq, Option.some.injEq] at hc <;>
    subst hc <;> assumption

/-- Infinitely many values of a gap class from real witnesses. -/
theorem encard_gap_inf {lo hi : Option ℚ} {c : Fin 4} (hg : (lo, hi) ∈ gapPairs (numPts as))
    (f : ℕ → ℝ) (hf : Function.Injective f) (hin : ∀ n, InGap lo hi (f n) ∧ numClass (f n) = c) :
    {v | cellOf as v = .gap lo hi c}.encard = ⊤ :=
  encard_top_of_inj (fun n => .num (f n)) (fun n n' h => hf (by simpa using h))
    fun n _ => (cellOf_eq_gap_iff hg).2 ⟨f n, rfl, (hin n).1, (hin n).2⟩

theorem encard_gap (hg : (lo, hi) ∈ gapPairs (numPts as)) (c : Fin 4) :
    {v | cellOf as v = .gap lo hi c}.encard = toE (cellSize as (.gap lo hi c)) := by
  have hlt := gc_lt_gd (gapPairs_lt hg)
  obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  · -- integers
    rcases lo with _ | a <;> rcases hi with _ | b
    · refine (encard_gap_inf hg (fun n => ((n : ℤ) : ℝ)) ?_ fun n =>
        ⟨inGap_mk (by simp) (by simp), numClass_zero.2 ⟨n, rfl⟩⟩).trans rfl
      intro n n' h; simpa using h
    · refine (encard_gap_inf hg (fun n => ((⌊b⌋ - 1 - n : ℤ) : ℝ)) ?_ fun n =>
        ⟨inGap_mk (by simp) ?_, numClass_zero.2 ⟨_, rfl⟩⟩).trans rfl
      · intro n n' h; simp at h; omega
      · intro b' h
        cases h
        have h1 := Int.floor_le b
        have h2 : ((⌊b⌋ - 1 - n : ℤ) : ℚ) < b := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
        beta_reduce
        exact_mod_cast h2
    · refine (encard_gap_inf hg (fun n => ((⌈a⌉ + 1 + n : ℤ) : ℝ)) ?_ fun n =>
        ⟨inGap_mk ?_ (by simp), numClass_zero.2 ⟨_, rfl⟩⟩).trans rfl
      · intro n n' h; simp at h; omega
      · intro a' h
        cases h
        have h1 := Int.le_ceil a
        have h2 : a < ((⌈a⌉ + 1 + n : ℤ) : ℚ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
        beta_reduce
        exact_mod_cast h2
    · -- integers strictly between `a` and `b`
      have hset : {v | cellOf as v = .gap (some a) (some b) 0} =
          (fun z : ℤ => (ValOf.num (z : ℝ) : Val)) '' ↑(Finset.Ioo ⌊a⌋ ⌈b⌉) := by
        ext v
        rw [Set.mem_setOf_eq, cellOf_eq_gap_iff hg]
        constructor
        · rintro ⟨x, rfl, ⟨h1, h2⟩, hc⟩
          obtain ⟨z, rfl⟩ := numClass_zero.1 hc
          refine ⟨z, ?_, rfl⟩
          have ha : a < (z : ℚ) := by exact_mod_cast h1 a rfl
          have hb : (z : ℚ) < b := by exact_mod_cast h2 b rfl
          simp only [Finset.coe_Ioo, Set.mem_Ioo]
          exact ⟨Int.floor_lt.2 ha, Int.lt_ceil.2 hb⟩
        · rintro ⟨z, hz, rfl⟩
          simp only [Finset.coe_Ioo, Set.mem_Ioo] at hz
          have ha : a < (z : ℚ) := Int.floor_lt.1 hz.1
          have hb : (z : ℚ) < b := Int.lt_ceil.1 hz.2
          refine ⟨z, rfl, inGap_mk ?_ ?_, numClass_zero.2 ⟨z, rfl⟩⟩
          · intro a' h; cases h; exact_mod_cast ha
          · intro b' h; cases h; exact_mod_cast hb
      rw [hset, Function.Injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Int.card_Ioo]
      · rfl
      · intro z z' h; simpa using h
  · obtain ⟨f, hf, hfin⟩ := dec_witness hlt
    rw [encard_gap_inf hg f hf fun n => ⟨inGap_of (hfin n).1 (hfin n).2.1, (hfin n).2.2⟩]
    rcases lo with _ | a <;> rcases hi with _ | b <;> rfl
  · obtain ⟨f, hf, hfin⟩ := rat_witness hlt
    rw [encard_gap_inf hg f hf fun n => ⟨inGap_of (hfin n).1 (hfin n).2.1, (hfin n).2.2⟩]
    rcases lo with _ | a <;> rcases hi with _ | b <;> rfl
  · obtain ⟨f, hf, hfin⟩ := other_witness hlt
    rw [encard_gap_inf hg f hf fun n => ⟨inGap_of (hfin n).1 (hfin n).2.1, (hfin n).2.2⟩]
    rcases lo with _ | a <;> rcases hi with _ | b <;> rfl

/-- `A \ B` has `N - L` elements if `A` has `N` and `A ∩ B` has `L`. -/
theorem encard_diff_eq {α : Type} {A B : Set α} {N L : ℕ} (hA : A.encard = N)
    (hB : (A ∩ B).encard = L) : (A \ B).encard = ((N - L : ℕ) : ℕ∞) := by
  have h := Set.encard_diff_add_encard_of_subset (Set.inter_subset_left : A ∩ B ⊆ A)
  rw [Set.diff_self_inter, hA, hB] at h
  have hfin : (A \ B).encard ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at h
    exact ENat.coe_ne_top N h.symm
  obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hx] at h ⊢
  have : x + L = N := by exact_mod_cast h
  congr 1
  omega

theorem encard_list_image {L : List (ValOf ℚ)} (hL : L.Nodup) :
    (toVal '' {w | w ∈ L}).encard = L.length := by
  classical
  rw [toVal_injective.encard_image]
  have : {w | w ∈ L} = ((L.toFinset : Finset (ValOf ℚ)) : Set (ValOf ℚ)) := by ext; simp
  rw [this, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hL]

theorem encard_range_float {e m : Nat} (mk : FloatV e m → Val) (hmk : Function.Injective mk) :
    (Set.range mk).encard = FloatV.card e m := by
  rw [← Set.image_univ, hmk.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    FloatV.card_eq]

/-- The values of a rest cell `c` are the values off the points whose
`restCell` is `c`. -/
theorem cellOf_eq_rest_iff {v : Val} {c : Cell} (hc : c ∈ restCells as) :
    cellOf as v = c ↔
      (¬ ∃ w ∈ allPts as, toVal w = v) ∧ restCell as v = c ∧ (∀ x, v ≠ .num x) ∧ isValidTime v = false := by
  classical
  constructor
  · intro h
    by_cases hv : ∃ w ∈ allPts as, toVal w = v
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [cellOf_pt hw] at h
      subst h
      simp [restCells] at hc
    · cases v with
      | num x =>
        have hx : ∀ q ∈ numPts as, (q : ℝ) ≠ x := fun q hq he => hv (num_pt_iff.2 ⟨q, hq, he⟩)
        rw [cellOf_num_gap hx] at h
        subst h
        simp [restCells] at hc
      | dbl x =>
        rw [cellOf_dbl hv] at h
        subst h
        exact absurd hc (fCell_not_rest _ _ _ _)
      | flt x =>
        rw [cellOf_flt hv] at h
        subst h
        exact absurd hc (fCell_not_rest _ _ _ _)
      | time t z =>
        by_cases hok : (decQ t && offOK z) = true
        · rw [cellOf_time hv hok] at h
          subst h
          exact absurd hc (tCell_not_rest _ _ _)
        · have hht : isValidTime (.time t z) = false := Bool.eq_false_iff.2 hok
          rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) hht] at h
          exact ⟨hv, h, (by intro x h; cases h), hht⟩
      | _ =>
        rw [cellOf_rest hv (by intro x h; cases h) (by intro x h; cases h) (by intro x h; cases h) rfl] at h
        exact ⟨hv, h, (by intro x h; cases h), rfl⟩
  · rintro ⟨hv, hr, hn, hht⟩
    obtain ⟨hf, hg⟩ := restCell_float_not_mem (hr ▸ hc)
    rw [cellOf_rest hv hn hf hg hht, hr]

theorem dbl_pts : Set.range (ValOf.dbl : FloatV 11 52 → Val) ∩ toVal '' {w | w ∈ allPts as} =
    toVal '' {w | w ∈ (otherPts as).filter isDbl} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_setOf_eq, List.mem_filter]
  constructor
  · rintro ⟨⟨y, rfl⟩, w, hw, he⟩
    have hw' : w = .dbl y := by cases w <;> simp_all [toVal, ValOf.map]
    subst hw'
    refine ⟨.dbl y, ⟨?_, rfl⟩, rfl⟩
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨q, -, he⟩ := List.mem_map.1 h; cases he
    · exact h
  · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
    cases w <;> simp only [isDbl, reduceCtorEq] at hd
    exact ⟨⟨_, rfl⟩, _, List.mem_append_right _ hw, rfl⟩

theorem flt_pts : Set.range (ValOf.flt : FloatV 8 23 → Val) ∩ toVal '' {w | w ∈ allPts as} =
    toVal '' {w | w ∈ (otherPts as).filter isFlt} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_setOf_eq, List.mem_filter]
  constructor
  · rintro ⟨⟨y, rfl⟩, w, hw, he⟩
    have hw' : w = .flt y := by cases w <;> simp_all [toVal, ValOf.map]
    subst hw'
    refine ⟨.flt y, ⟨?_, rfl⟩, rfl⟩
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨q, -, he⟩ := List.mem_map.1 h; cases he
    · exact h
  · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
    cases w <;> simp only [isFlt, reduceCtorEq] at hd
    exact ⟨⟨_, rfl⟩, _, List.mem_append_right _ hw, rfl⟩

theorem otherPts_nodup : (otherPts as).Nodup := List.nodup_dedup _

theorem decQ_nat (n : Nat) : decQ (n : ℚ) = true := by
  simp [decQ]


theorem encard_uriRest {len : Option Nat} (hlen : len ∈ lengthCells as) :
    {v | cellOf as v = .uriR len}.encard = toE (cellSize as (.uriR len)) := by
  have hm : Cell.uriR len ∈ restCells as := (uriR_mem_restCells as len).2 hlen
  have hset : {v | cellOf as v = .uriR len} =
      {v : Val | ∃ s, v = .uri s ∧ xmlString s = true ∧
        ValueLength.Band (lengthLimit as) len s.length ∧
        ¬ ∃ w ∈ otherPts as, toVal w = v} := by
    ext v
    rw [Set.mem_setOf_eq,cellOf_eq_rest_iff hm]
    simp only [restCell_uriR_iff,Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp,⟨s,rfl,hx,hl⟩,-⟩
      exact ⟨s,rfl,hx,(lengthCell_band as _ _).1 hl,by simpa only [uri_allPts_iff] using hp⟩
    · rintro ⟨s,rfl,hx,hl,hp⟩
      exact ⟨by simpa only [uri_allPts_iff] using hp,
        ⟨s,rfl,hx,(lengthCell_band as _ _).2 hl⟩,(by intro x h; cases h),rfl⟩
  rw [hset]
  have hi : ∀ n ∈ len, n < lengthLimit as := by
    cases len <;> simpa [lengthCells] using hlen
  have hcard := ValueLength.uri_band_encard (otherPts as) (lengthLimit as) len hi
  cases len <;> simpa [cellSize,ValueLength.uriBandSize,toE] using hcard

theorem encard_binaryRest (hex : Bool) {len : Option Nat} (hlen : len ∈ lengthCells as) :
    {v | cellOf as v = binaryRestCell hex len}.encard =
      toE (cellSize as (binaryRestCell hex len)) := by
  have hm : binaryRestCell hex len ∈ restCells as := (binaryRestCell_mem as hex len).2 hlen
  have hset : {v | cellOf as v = binaryRestCell hex len} =
      {v : Val | ∃ bs, v = ValueLength.binaryVal hex bs ∧
        ValueLength.Band (lengthLimit as) len bs.length ∧
        ¬ ∃ w ∈ otherPts as, toVal w = v} := by
    ext v
    rw [Set.mem_setOf_eq,cellOf_eq_rest_iff hm]
    simp only [restCell_binary_iff,Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp,⟨bs,rfl,hl⟩,-⟩
      exact ⟨bs,rfl,(lengthCell_band as _ _).1 hl,by simpa only [binary_allPts_iff] using hp⟩
    · rintro ⟨bs,rfl,hl,hp⟩
      refine ⟨by simpa only [binary_allPts_iff] using hp,
        ⟨bs,rfl,(lengthCell_band as _ _).2 hl⟩,?_,?_⟩
      · cases hex <;> intro x h <;> cases h
      · cases hex <;> rfl
  rw [hset]
  have hi : ∀ n ∈ len, n < lengthLimit as := by
    cases len <;> simpa [lengthCells] using hlen
  have hcard := ValueLength.binary_band_encard hex (otherPts as) (lengthLimit as) len hi
  cases hex <;> cases len <;> simpa [binaryRestCell,cellSize,ValueLength.binaryBandSize,toE] using hcard

/-- Every rest cell has its size. -/
theorem encard_rest {c : Cell} (hc : c ∈ restCells as) :
    {v | cellOf as v = c}.encard = toE (cellSize as c) := by
  have key : ∀ (f : ℕ → Val), Function.Injective f → (∀ n, restCell as (f n) = c) →
      (∀ n x, f n ≠ .num x) → (∀ n, isValidTime (f n) = false) → {v | cellOf as v = c}.encard = ⊤ :=
    fun f hf hr hn ht =>
      encard_top_of_inj f hf fun n hp => (cellOf_eq_rest_iff hc).2 ⟨hp, hr n, hn n, ht n⟩
  have hmem := hc
  simp only [restCells, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and] at hc
  rcases hc with (⟨level, len, hlen, rfl⟩ | hc) | hc
  · have hset : {v | cellOf as v = .strR level len} =
        {v : Val | ∃ s, v = .str s none ∧ xmlString s = true ∧
          StringRefinement.profile s.toList = level ∧ lengthCell as s.length = len ∧
          ¬ ∃ w ∈ otherPts as, toVal w = v} := by
      ext v
      rw [Set.mem_setOf_eq, cellOf_eq_rest_iff hmem]
      simp only [restCell_strR_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hp, ⟨s, rfl, hx, hprofile, hl⟩, -⟩
        exact ⟨s, rfl, hx, hprofile, hl, by simpa only [string_allPts_iff] using hp⟩
      · rintro ⟨s, rfl, hx, hprofile, hl, hp⟩
        exact ⟨by simpa only [string_allPts_iff] using hp,
          ⟨s, rfl, hx, hprofile, hl⟩, (by intro x h; cases h), rfl⟩
    rw [hset]
    cases len with
    | some n =>
      have hn : n < lengthLimit as := by simpa [lengthCells] using hlen
      simpa only [lengthCell_some, hn, and_true, cellSize, toE] using
        StringRefinement.Length.fixed_encard (otherPts as) level n
    | none =>
      simpa only [lengthCell_none, Set.mem_image, Set.mem_setOf_eq, cellSize, toE] using
        StringRefinement.Length.tail_encard level (lengthLimit as)
          (toVal '' {w | w ∈ otherPts as}) ((List.finite_toSet _).image _)
  · obtain ⟨len,hlen,hc⟩ := hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact encard_uriRest hlen
    · exact encard_binaryRest true hlen
    · exact encard_binaryRest false hlen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact key (fun n => .str (String.ofList (List.replicate n 'a')) (some "en"))
      (fun n n' h => rep_inj (by simpa using h))
      (fun n => by
        simp only [restCell, xmlString_rep, Bool.true_and]
        rw [if_pos (by decide)])
      (by intro n x h; cases h) (fun _ => rfl)
  · exact key (fun n => .xml (String.ofList (List.replicate n 'a')))
      (fun n n' h => rep_inj (by simpa using h)) (fun n => by simp [restCell, xmlString_rep])
      (by intro n x h; cases h) (fun _ => rfl)
  · exact key (fun n => .extra n) (fun n n' h => by simpa using h) (fun n => rfl)
      (by intro n x h; cases h) (fun _ => rfl)

/-! ### Float cells -/

open Classical in
theorem encard_fIdx (d : Bool) {S : Set Int} (hS : ∀ z ∈ S, -fTop d ≤ z ∧ z ≤ fTop d) :
    ({v : Val | ∃ z, fIdx d v = some z ∧ z ∈ S} : Set Val).encard =
      Set.encard S + (if (0 : Int) ∈ S then 1 else 0) := by
  cases d
  · have hset : ({v : Val | ∃ z, fIdx false v = some z ∧ z ∈ S} : Set Val) =
        (ValOf.flt : FloatV 8 23 → Val) '' {x | x ≠ .nan ∧ x.ord ∈ S} := by
      ext v
      rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
        simp [fIdx] <;> split_ifs <;> simp_all
    rw [hset, Function.Injective.encard_image (f := (ValOf.flt : FloatV 8 23 → Val)) (fun a b h => by cases h; rfl),
      FloatV.encard_ord (by norm_num) (fun z hz => hS z hz)]
  · have hset : ({v : Val | ∃ z, fIdx true v = some z ∧ z ∈ S} : Set Val) =
        (ValOf.dbl : FloatV 11 52 → Val) '' {x | x ≠ .nan ∧ x.ord ∈ S} := by
      ext v
      rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n <;>
        simp [fIdx] <;> split_ifs <;> simp_all
    rw [hset, Function.Injective.encard_image (f := (ValOf.dbl : FloatV 11 52 → Val)) (fun a b h => by cases h; rfl),
      FloatV.encard_ord (by norm_num) (fun z hz => hS z hz)]

theorem encard_Ioo_int (lo hi : Int) : (Set.Ioo lo hi).encard = ((hi - lo - 1).toNat : ℕ∞) := by
  rw [← Finset.coe_Ioo, Set.encard_coe_eq_coe_finsetCard, Int.card_Ioo]

theorem otherPts_of_fIdx {d : Bool} {w : ValOf ℚ} (hw : w ∈ allPts as) {z : Int}
    (h : fIdx d (toVal w) = some z) : w ∈ otherPts as := by
  rcases List.mem_append.1 hw with h' | h'
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h'
    cases d <;> simp [fIdx, toVal, ValOf.map] at h
  · exact h'

theorem encard_fI {d : Bool} {lo hi : Int} (hg : (lo, hi) ∈ fPairs (fOrds d as) (fTop d)) :
    {v | cellOf as v = .fI d lo hi}.encard = toE (cellSize as (.fI d lo hi)) := by
  classical
  have hP : ∀ p ∈ fOrds d as, -fTop d ≤ p ∧ p ≤ fTop d := fun p hp => fOrds_mem hp
  have hset : {v | cellOf as v = .fI d lo hi} = {v | ∃ z, fIdx d v = some z ∧ z ∈ Set.Ioo lo hi} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    by_cases hv : ∃ w ∈ allPts as, toVal w = v
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [cellOf_pt hw]
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro z hz h1 h2
      exact (mem_fPairs.1 hg).2.2.2 z (fIdx_pt hw hz) ⟨h1, h2⟩
    · rw [(cellOf_eq_f_iff hv d).2.2 lo hi]
      constructor
      · rintro ⟨z, hz, h⟩
        exact ⟨z, hz, (fPair_iff hP hg (fIdx_mem hz).1 (fIdx_mem hz).2).1 h⟩
      · rintro ⟨z, hz, h⟩
        exact ⟨z, hz, (fPair_iff hP hg (fIdx_mem hz).1 (fIdx_mem hz).2).2 h⟩
  have hsub : ∀ z ∈ Set.Ioo lo hi, -fTop d ≤ z ∧ z ≤ fTop d := by
    obtain ⟨hlo, hhi, -, -⟩ := mem_fPairs.1 hg
    rintro z ⟨h1, h2⟩
    constructor
    · rcases hlo with h | h
      · omega
      · have := hP lo h; omega
    · rcases hhi with h | h
      · have := hP hi h; omega
      · omega
  rw [hset, encard_fIdx d hsub, encard_Ioo_int]
  simp only [cellSize, toE, Set.mem_Ioo]
  split_ifs <;> simp

theorem encard_fA {d : Bool} {p : Int} (hp : p ∈ fOrds d as) :
    {v | cellOf as v = .fA d p}.encard = toE (cellSize as (.fA d p)) := by
  classical
  have hset : {v | cellOf as v = .fA d p} =
      {v | ∃ z, fIdx d v = some z ∧ z ∈ ({p} : Set Int)} \ toVal '' {w | w ∈ allPts as} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, Set.mem_image, exists_eq_right]
    by_cases hv : ∃ w ∈ allPts as, toVal w = v
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [cellOf_pt hw]
      simp only [reduceCtorEq, false_iff, not_and, not_not]
      exact fun _ => ⟨w, hw, rfl⟩
    · rw [(cellOf_eq_f_iff hv d).2.1 p]
      simp only [hp, and_true]
      exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  have hA : ({v | ∃ z, fIdx d v = some z ∧ z ∈ ({p} : Set Int)} : Set Val).encard =
      ((if p = 0 then 2 else 1 : ℕ) : ℕ∞) := by
    rw [encard_fIdx d (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact fOrds_mem hp),
      Set.encard_singleton]
    simp only [Set.mem_singleton_iff]
    by_cases h0 : p = 0
    · rw [if_pos h0.symm, if_pos h0]; rfl
    · rw [if_neg (Ne.symm h0), if_neg h0]; rfl
  have hB : ({v | ∃ z, fIdx d v = some z ∧ z ∈ ({p} : Set Int)} ∩ toVal '' {w | w ∈ allPts as}).encard =
      (((otherPts as).filter fun w => fpOrd d w == some p).length : ℕ∞) := by
    rw [← encard_list_image (otherPts_nodup.filter _)]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_eq_right,
      Set.mem_image, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hz, w, hw, rfl⟩
      exact ⟨w, ⟨otherPts_of_fIdx hw hz, by rw [fpOrd_eq]; exact hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
      rw [fpOrd_eq] at hz
      exact ⟨hz, w, List.mem_append_right _ hw, rfl⟩
  rw [hset, encard_diff_eq hA hB]
  rfl

theorem encard_fN (d : Bool) : {v | cellOf as v = .fN d}.encard = toE (cellSize as (.fN d)) := by
  classical
  have hset : {v | cellOf as v = .fN d} = {toVal (nanOf d)} \ toVal '' {w | w ∈ allPts as} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff, Set.mem_image]
    by_cases hv : ∃ w ∈ allPts as, toVal w = v
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [cellOf_pt hw]
      simp only [reduceCtorEq, false_iff, not_and, not_not]
      exact fun _ => ⟨w, hw, rfl⟩
    · rw [(cellOf_eq_f_iff hv d).1]
      exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  have hA : ({toVal (nanOf d)} : Set Val).encard = ((1 : ℕ) : ℕ∞) := by
    rw [Set.encard_singleton]; rfl
  have hB : ({toVal (nanOf d)} ∩ toVal '' {w | w ∈ allPts as}).encard =
      (((otherPts as).filter fun w => w == nanOf d).length : ℕ∞) := by
    rw [← encard_list_image (otherPts_nodup.filter _)]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_image,
      List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨rfl, w, hw, he⟩
      have hwn : w = nanOf d := toVal_injective he
      subst hwn
      refine ⟨nanOf d, ⟨?_, rfl⟩, rfl⟩
      rcases List.mem_append.1 hw with h' | h'
      · obtain ⟨q, -, hq⟩ := List.mem_map.1 h'
        cases d <;> cases hq
      · exact h'
    · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
      exact ⟨rfl, nanOf d, List.mem_append_right _ hw, rfl⟩
  rw [hset, encard_diff_eq hA hB]
  rfl

theorem encard_fCells {d : Bool} {c : Cell} (hc : c ∈ fCells d as) :
    {v | cellOf as v = c}.encard = toE (cellSize as c) := by
  unfold fCells at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact encard_fN d
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact encard_fA hp
  · obtain ⟨⟨lo, hi⟩, hg, rfl⟩ := List.mem_map.1 hc
    exact encard_fI hg

/-! ### Time cells -/

theorem cellOf_eq_tA_iff {v : Val} (hv : ¬ ∃ w ∈ allPts as, toVal w = v) (tz : Bool) (p : ℚ) :
    cellOf as v = .tA tz p ↔
      p ∈ timePts as ∧ decQ p = true ∧ ∃ z, v = .time p z ∧ offOK z = true ∧ z.isSome = tz := by
  classical
  unfold cellOf
  rw [dif_neg hv]
  rcases v with x | x | x | ⟨s, _ | t⟩ | b | bs | bs | s | ⟨t, z⟩ | s | n
  · simp
  · simp only [fCell]; split_ifs <;> simp
  · simp only [fCell]; split_ifs <;> simp
  · simp only [restCell]; split_ifs <;> simp
  · simp only [restCell]; split_ifs <;> simp
  · simp [restCell]
  · simp [restCell]
  · simp [restCell]
  · simp only [restCell]; split_ifs <;> simp
  · simp only [tCell, Bool.and_eq_true]
    split_ifs with h1 h2
    · simp only [Cell.tA.injEq, ValOf.time.injEq]
      exact ⟨fun ⟨h3, h4⟩ => ⟨h4 ▸ h2, h4 ▸ h1.1, z, ⟨h4, rfl⟩, h1.2, h3⟩,
        fun ⟨_, _, z', ⟨h4, hz⟩, _, h3⟩ => ⟨hz.symm ▸ h3, h4⟩⟩
    · simp only [false_iff, not_and, not_exists]
      intro hp _ z' htz _ _
      cases htz
      exact h2 hp
    · simp only [false_iff, not_and, not_exists]
      intro _ hd z' htz ho _
      cases htz
      exact h1 ⟨hd, ho⟩
  · simp only [restCell]; split_ifs <;> simp
  · simp [restCell]

theorem encard_tI {tz : Bool} {lo hi : Option ℚ} (hg : (lo, hi) ∈ gapPairs (timePts as)) :
    {v | cellOf as v = .tI tz lo hi}.encard = toE (cellSize as (.tI tz lo hi)) := by
  classical
  obtain ⟨f, hf, hfin⟩ := dec_witness (gc_lt_gd (gapPairs_lt hg))
  have hex : ∀ n, ∃ q : ℚ, f n = (q : ℝ) :=
    fun n => rat_of_isDecimalR (numClass_one.1 (hfin n).2.2).2
  let g : ℕ → ℚ := fun n => (hex n).choose
  have hg_eq : ∀ n, ((g n : ℚ) : ℝ) = f n := fun n => (hex n).choose_spec.symm
  let z : Option Int := if tz then some 0 else none
  have hz_some : z.isSome = tz := by cases tz <;> rfl
  have hz_ok : offOK z = true := by cases tz <;> decide
  refine (encard_top_of_inj (fun n => .time (g n) z) ?_ ?_).trans rfl
  · intro n n' h
    have hq : g n = g n' := by simpa using h
    have hr : f n = f n' := by rw [← hg_eq n, ← hg_eq n', hq]
    exact hf hr
  · intro n hn
    have hdec : decQ (g n) = true :=
      (isDecimalQ_iff (g n)).1 ((isDecimalR_cast (g n)).1 (by rw [hg_eq n]; exact (numClass_one.1 (hfin n).2.2).2))
    have hin : InGap lo hi (g n : ℝ) := by
      rw [hg_eq n]
      exact inGap_of (hfin n).1 (hfin n).2.1
    obtain ⟨hnp, h1, h2⟩ := of_mem_gapPairs hg hin
    have hnot : g n ∉ timePts as := fun hp => hnp (g n) hp rfl
    rw [cellOf_time hn (by simp [hdec, hz_ok])]
    unfold tCell
    rw [if_neg hnot, hz_some, h1, h2]

theorem encard_tA {tz : Bool} {p : ℚ} (hp : p ∈ timePts as) :
    {v | cellOf as v = .tA tz p}.encard = toE (cellSize as (.tA tz p)) := by
  classical
  by_cases hdec : decQ p = true
  · let T : Set Val := {v | ∃ z, v = .time p z ∧ offOK z = true ∧ z.isSome = tz}
    have hset : {v | cellOf as v = .tA tz p} = T \ toVal '' {w | w ∈ allPts as} := by
      ext v
      simp only [T, Set.mem_setOf_eq, Set.mem_diff, Set.mem_image]
      by_cases hv : ∃ w ∈ allPts as, toVal w = v
      · obtain ⟨w, hw, rfl⟩ := hv
        rw [cellOf_pt hw]
        simp only [reduceCtorEq, false_iff, not_and, not_not]
        exact fun _ => ⟨w, hw, rfl⟩
      · rw [cellOf_eq_tA_iff hv tz p]
        simp only [hp, hdec, true_and]
        exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
    have hA : T.encard = ((if tz then 1681 else 1 : ℕ) : ℕ∞) := by
      cases tz
      · have hT0 : T = {(.time p none : Val)} := by
          ext v
          simp only [T, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_ | z, rfl, -, hs⟩
            · rfl
            · cases hs
          · rintro rfl; exact ⟨none, rfl, rfl, rfl⟩
        rw [hT0, Set.encard_singleton]; rfl
      · have hT1 : T = (fun m : Int => (ValOf.time p (some m) : Val)) '' ↑(Finset.Icc (-840 : Int) 840) := by
          ext v
          simp only [T, Set.mem_setOf_eq, Set.mem_image, Finset.coe_Icc, Set.mem_Icc]
          constructor
          · rintro ⟨_ | m, rfl, hok, hs⟩
            · cases hs
            · simp only [offOK, Option.all, decide_eq_true_eq] at hok
              exact ⟨m, hok, rfl⟩
          · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
            refine ⟨some m, rfl, ?_, rfl⟩
            simp only [offOK, Option.all, decide_eq_true_eq]
            exact ⟨h1, h2⟩
        rw [hT1, Function.Injective.encard_image (fun a b h => by simpa using h),
          Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
        rfl
    have hB : (T ∩ toVal '' {w | w ∈ allPts as}).encard =
        (((otherPts as).filter (isTimeAt tz p)).length : ℕ∞) := by
      rw [← encard_list_image (otherPts_nodup.filter _)]
      congr 1
      ext v
      simp only [T, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, List.mem_filter]
      constructor
      · rintro ⟨⟨z, rfl, hok, hzs⟩, w, hw, he⟩
        have hw' : w = .time p z := toVal_injective he
        subst hw'
        refine ⟨.time p z, ⟨?_, ?_⟩, rfl⟩
        · rcases List.mem_append.1 hw with h' | h'
          · obtain ⟨q, -, hq⟩ := List.mem_map.1 h'; cases hq
          · exact h'
        · simp [isTimeAt, hdec, hok, hzs]
      · rintro ⟨w, ⟨hw, htw⟩, rfl⟩
        cases w with
        | time t z =>
          simp only [isTimeAt, Bool.and_eq_true, beq_iff_eq] at htw
          obtain ⟨⟨⟨rfl, hzs⟩, _⟩, hok⟩ := htw
          exact ⟨⟨z, rfl, hok, hzs⟩, .time t z, List.mem_append_right _ hw, rfl⟩
        | _ => cases htw
    rw [hset, encard_diff_eq hA hB]
    simp [cellSize, toE, hdec]
  · have hset : {v | cellOf as v = .tA tz p} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hv : ∃ w ∈ allPts as, toVal w = v
      · obtain ⟨w, hw, rfl⟩ := hv
        rw [cellOf_pt hw]; exact fun h => by cases h
      · rw [cellOf_eq_tA_iff hv tz p]
        exact fun ⟨_, hd, _⟩ => hdec hd
    rw [hset, Set.encard_empty]
    simp [cellSize, toE, hdec]

theorem encard_tCells {tz : Bool} {c : Cell} (hc : c ∈ tCells tz as) :
    {v | cellOf as v = c}.encard = toE (cellSize as c) := by
  unfold tCells at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact encard_tA hp
  · obtain ⟨⟨lo, hi⟩, hg, rfl⟩ := List.mem_map.1 hc
    exact encard_tI hg

end Sizes

/-- **The cells are exact.** -/
theorem cellSpec (as : List BAtom) : CellSpec (cellOf as) (cellsOf as) (cellSize as) := by
  refine ⟨cellOf_mem, List.nodup_dedup _, fun c hc => ?_⟩
  unfold cellsOf at hc
  rw [List.mem_dedup] at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
      exact encard_pt hw
    · obtain ⟨⟨lo, hi⟩, hg, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      exact encard_gap hg k
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · rcases List.mem_append.1 hc with hc | hc
          · exact encard_rest hc
          · exact encard_fCells hc
        · exact encard_fCells hc
      · exact encard_tCells hc
    · exact encard_tCells hc

end ContextCalculus.OWL.Datatypes

#print axioms ContextCalculus.OWL.Datatypes.cellSpec
