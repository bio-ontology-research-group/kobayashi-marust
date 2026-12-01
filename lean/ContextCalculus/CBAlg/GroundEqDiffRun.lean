import ContextCalculus.CBAlg.GroundEqRun

/-!
# KM's ground clauses for `DifferentIndividuals` never fire without merges

KM's frontend writes `DifferentIndividuals(a, b)` as the ground clause
`a ≈ b → ⊥` (`km ofn`, `s49_coverage/d0.ofn`), which enters KM's ground
context with the ABox.  `GroundEqRun` models KM's run without these
clauses.  Here the run *with* them: `roundKD` adds a set `Dc` of ground
clauses whose literals are all body equations `o ≈ t` with an individual
`o` on the larger side (`DcShape`), and applies KM's rules (`StepK`,
`StepL`) to the whole state, these clauses included.

* `stepK_D`, `stepL_D`, `gsuccK_D`: on a state whose clauses have no head
  equation `o ≈ t'` for an individual `o` of `Dc` (`NoPosOn`), the rules
  read the same with or without the clauses of `Dc`: every premise of
  Sup+, Factor, Sup-into-atoms, Hyper, Pred and the successor triggers
  needs a head literal (`Dc` has none), and the only rule that takes a
  body equation, Sup-, needs a premise with the head equation `o ≈ t`.
* **`runKD_eq`**, **`ksatD_eq`**: if KM's saturated state without `Dc` has
  no such head equation, the run with `Dc` is, round by round, the run
  without it plus (some of) the clauses of `Dc`, which take part in no
  inference.
* **`ksatD_bot_iff`**: the empty clause is in the saturated state with
  `Dc` iff it is in the one without (`Dc` has no empty clause).

This is the step that section 4.65 argued about the engine: a
`DifferentIndividuals` clause never fires when no individual of it is
merged.
-/

namespace ContextCalculus.CBAlg.GroundEqDiffRun

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqRun

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- A clause of `DifferentIndividuals` kind: no head literal, a body
equation with an individual on its larger side for each literal, at least
one literal. -/
def DcShape (Ds : Ind → Prop) (d : KC F Con Rol Ind) : Prop :=
  d.pos = ∅ ∧ d.neg.Nonempty ∧ ∀ l ∈ d.neg, ∃ o t, Ds o ∧ l = KA.e (.i o) t

/-- No head equation with an individual of `Ds` on its larger side. -/
def NoPosOn (Ds : Ind → Prop) (KS : Finset (KC F Con Rol Ind)) : Prop :=
  ∀ c ∈ KS, ∀ o t, Ds o → KA.e (.i o) t ∉ c.pos

section Defs

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] (K : KSetup F Con Rol Ind Ctx)
  (Dc : Finset (KC F Con Rol Ind))

/-- One round of KM's run with the input clauses `Dc` in the ground
context: KM's rules on the whole state, `Dc` added. -/
noncomputable def roundKD (X : XK F Con Rol Ind Ctx) : XK F Con Rol Ind Ctx :=
  ((roundK K X).1 ∪ Dc, (roundK K X).2)

noncomputable def runKD (n : ℕ) : XK F Con Rol Ind Ctx := (roundKD K Dc)^[n] (∅, fun _ => ∅)

/-- KM's saturated state with the clauses `Dc` (same bound as `ksat`). -/
noncomputable def ksatD [Fintype Ctx] : XK F Con Rol Ind Ctx :=
  runKD K Dc (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx))

end Defs

section Steps

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] {K : KSetup F Con Rol Ind Ctx}
  {Ds : Ind → Prop} {D' : Finset (KC F Con Rol Ind)} {X : XK F Con Rol Ind Ctx}

theorem mem_of_pos (hD : ∀ d ∈ D', DcShape Ds d) {c : KC F Con Rol Ind} (hc : c ∈ X.1 ∪ D')
    {y : KA F Con Rol Ind} (hy : y ∈ c.pos) : c ∈ X.1 := by
  rcases Finset.mem_union.1 hc with h | h
  · exact h
  · rw [(hD c h).1] at hy; exact absurd hy (Finset.notMem_empty _)

theorem mem_of_maxP (hD : ∀ d ∈ D', DcShape Ds d) {c : KC F Con Rol Ind} (hc : c ∈ X.1 ∪ D')
    {y : KA F Con Rol Ind} (hy : IsMaxKC K.tr K.lr c (true, y)) : c ∈ X.1 :=
  mem_of_pos hD hc (mem_pos_of_max hy)

theorem gsuccK_D (hD : ∀ d ∈ D', DcShape Ds d) (o : Ind) (k : F) :
    gsuccK K (X.1 ∪ D') o k = gsuccK K X.1 o k := by
  classical
  have hf : gfactsK (X.1 ∪ D') o k = gfactsK X.1 o k := by
    unfold gfactsK
    congr 1; ext a
    constructor
    · rintro ⟨x, hx, ha, hm⟩
      exact ⟨x, hx, ha, mem_of_pos hD hm (Finset.mem_singleton_self _)⟩
    · rintro ⟨x, hx, ha, hm⟩
      exact ⟨x, hx, ha, Finset.mem_union_left _ hm⟩
  have ht : gtrigK K (X.1 ∪ D') o k = gtrigK K X.1 o k := by
    unfold gtrigK
    congr 1; ext a
    constructor
    · rintro ⟨x, hx, ha, c, hc, hm⟩
      exact ⟨x, hx, ha, c, mem_of_maxP hD hc hm, hm⟩
    · rintro ⟨x, hx, ha, c, hc, hm⟩
      exact ⟨x, hx, ha, c, Finset.mem_union_left _ hc, hm⟩
  unfold gsuccK
  rw [hf, ht]

/-- **KM's ground rules ignore the clauses of `Dc`** on a state without a
head equation on an individual of `Dc`. -/
theorem stepK_D (hD : ∀ d ∈ D', DcShape Ds d) (hX : NoPosOn Ds X.1) (c : KC F Con Rol Ind) :
    StepK K (X.1 ∪ D', X.2) c ↔ StepK K X c := by
  have hg : ∀ o k, gsuccK K (X.1 ∪ D') o k = gsuccK K X.1 o k := gsuccK_D hD
  constructor
  · rintro (h | ⟨c₀, h₀, c₁, h₁, s, t, u, m₀, m₁, hne, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, m₀, m₁, rfl⟩ |
      ⟨c₁, h₁, s, t, t', m₁, hm, hne, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, x, m₀, m₁, hon, rfl⟩ |
      ⟨o, oc, hoc, σ, prem, hp, hq, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hp, rfl⟩ |
      ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨o, k, v, hv, c', hc', B, hB, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c₀, mem_of_maxP hD h₀ m₀, c₁, mem_of_maxP hD h₁ m₁, s, t, u, m₀, m₁, hne, rfl⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨c₀, mem_of_maxP hD h₀ m₀, c₁, ?_, s, t, u, m₀, m₁, rfl⟩))
      rcases Finset.mem_union.1 h₁ with h | h
      · exact h
      · exfalso
        obtain ⟨o, t'', ho, he⟩ := (hD c₁ h).2.2 _ (mem_neg_of_max m₁)
        cases he
        exact hX c₀ (mem_of_maxP hD h₀ m₀) o t ho (mem_pos_of_max m₀)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, mem_of_maxP hD h₁ m₁, s, t, t', m₁, hm, hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c₀, mem_of_maxP hD h₀ m₀, c₁, mem_of_maxP hD h₁ m₁, s, t, x, m₀, m₁, hon, rfl⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, oc, hoc, σ, prem, fun a ha => ?_, hq, rfl⟩)))))
      obtain ⟨h1, h2⟩ := hp a ha
      exact ⟨mem_of_pos hD h1 h2.1, h2⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨o, k, v, by rw [← hg]; exact hv, c', hc', hI, prem, fun a ha => ?_, rfl⟩))))))
      obtain ⟨h1, h2⟩ := hp a ha
      exact ⟨mem_of_pos hD h1 h2.1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨o, k, v, by rw [← hg]; exact hv, a, ha, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨o, k, v, by rw [← hg]; exact hv, c', hc', B, hB, rfl⟩)))))))
  · have hs : X.1 ⊆ X.1 ∪ D' := Finset.subset_union_left
    rintro (h | ⟨c₀, h₀, c₁, h₁, s, t, u, m₀, m₁, hne, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, u, m₀, m₁, rfl⟩ |
      ⟨c₁, h₁, s, t, t', m₁, hm, hne, rfl⟩ | ⟨c₀, h₀, c₁, h₁, s, t, x, m₀, m₁, hon, rfl⟩ |
      ⟨o, oc, hoc, σ, prem, hp, hq, rfl⟩ | ⟨o, k, v, hv, c', hc', hI, prem, hp, rfl⟩ |
      ⟨o, k, v, hv, a, ha, rfl⟩ | ⟨o, k, v, hv, c', hc', B, hB, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c₀, hs h₀, c₁, hs h₁, s, t, u, m₀, m₁, hne, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c₀, hs h₀, c₁, hs h₁, s, t, u, m₀, m₁, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, hs h₁, s, t, t', m₁, hm, hne, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, hs h₀, c₁, hs h₁, s, t, x, m₀, m₁, hon, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨o, oc, hoc, σ, prem, fun a ha => ⟨hs (hp a ha).1, (hp a ha).2⟩, hq, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨o, k, v, by rw [hg]; exact hv, c', hc', hI, prem,
          fun a ha => ⟨hs (hp a ha).1, (hp a ha).2⟩, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨o, k, v, by rw [hg]; exact hv, a, ha, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨o, k, v, by rw [hg]; exact hv, c', hc', B, hB, rfl⟩)))))))

theorem stepL_D (hD : ∀ d ∈ D', DcShape Ds d) (v : Ctx) (c : LCg F Con Rol) :
    StepL K (X.1 ∪ D', X.2) v c ↔ StepL K X v c := by
  have hg : ∀ o k, gsuccK K (X.1 ∪ D') o k = gsuccK K X.1 o k := gsuccK_D hD
  constructor
  · rintro (⟨c', hc', o, k, x, m, hx, hv, rfl⟩ | ⟨c', hc', o, B, m, k, hv, rfl⟩)
    · exact Or.inl ⟨c', mem_of_maxP hD hc' m, o, k, x, m, hx, by rw [← hg]; exact hv, rfl⟩
    · exact Or.inr ⟨c', mem_of_maxP hD hc' m, o, B, m, k, by rw [← hg]; exact hv, rfl⟩
  · rintro (⟨c', hc', o, k, x, m, hx, hv, rfl⟩ | ⟨c', hc', o, B, m, k, hv, rfl⟩)
    · exact Or.inl ⟨c', Finset.mem_union_left _ hc', o, k, x, m, hx, by rw [hg]; exact hv, rfl⟩
    · exact Or.inr ⟨c', Finset.mem_union_left _ hc', o, B, m, k, by rw [hg]; exact hv, rfl⟩

variable (K) in
/-- One round with `Dc` on the run without it plus clauses of `Dc`. -/
theorem roundKD_D {Dc : Finset (KC F Con Rol Ind)} (hDc : ∀ d ∈ Dc, DcShape Ds d) (hD' : D' ⊆ Dc)
    (hX : NoPosOn Ds X.1) :
    roundKD K Dc (X.1 ∪ D', X.2) = ((roundK K X).1 ∪ Dc, (roundK K X).2) := by
  classical
  have hD : ∀ d ∈ D', DcShape Ds d := fun d hd => hDc d (hD' hd)
  have h1 : Finset.univ.filter (StepK K (X.1 ∪ D', X.2)) = Finset.univ.filter (StepK K X) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact stepK_D hD hX c
  have h2 : ∀ v, Finset.univ.filter (StepL K (X.1 ∪ D', X.2) v) = Finset.univ.filter (StepL K X v) := by
    intro v; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact stepL_D hD v c
  unfold roundKD roundK
  simp only [h1, h2]
  refine Prod.ext ?_ rfl
  show X.1 ∪ D' ∪ _ ∪ Dc = X.1 ∪ _ ∪ Dc
  ext c
  simp only [Finset.mem_union]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (hD' h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end Steps

section Run

variable [Fintype F] [Fintype Con] [Fintype Rol] [Fintype Ind] [Fintype Ctx]
  (K : KSetup F Con Rol Ind Ctx) {Ds : Ind → Prop} {Dc : Finset (KC F Con Rol Ind)}

theorem runK_mono (n m : ℕ) : (runK K n).1 ⊆ (runK K (n + m)).1 := by
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ih =>
    rw [← Nat.add_assoc, runK_succ]
    exact ih.trans (roundK_sub K _).1

theorem runK_bound (m : ℕ) :
    runK K (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx) + m) = ksat K := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, runK_succ, ih]; exact ksat_fixed K

theorem runK_sub_ksat (n : ℕ) : (runK K n).1 ⊆ (ksat K).1 := by
  have := runK_mono K n (kbound (F := F) (Con := Con) (Rol := Rol) (Ind := Ind) (Ctx := Ctx))
  rwa [Nat.add_comm, runK_bound] at this

theorem runKD_succ (n : ℕ) : runKD K Dc (n + 1) = roundKD K Dc (runKD K Dc n) :=
  Function.iterate_succ_apply' _ _ _

/-- **KM's run with the clauses `Dc`, round by round**: the run without
them plus clauses of `Dc`. -/
theorem runKD_eq (hDc : ∀ d ∈ Dc, DcShape Ds d) (hno : NoPosOn Ds (ksat K).1) (n : ℕ) :
    ∃ D' ⊆ Dc, runKD K Dc n = ((runK K n).1 ∪ D', (runK K n).2) := by
  induction n with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp [runKD, runK]⟩
  | succ n ih =>
    obtain ⟨D', hD', he⟩ := ih
    refine ⟨Dc, Finset.Subset.refl _, ?_⟩
    rw [runKD_succ, he, runK_succ]
    exact roundKD_D K hDc hD' (fun c hc => hno c (runK_sub_ksat K n hc))

/-- **The saturated state with `Dc`** is the one without it plus clauses of
`Dc`. -/
theorem ksatD_eq (hDc : ∀ d ∈ Dc, DcShape Ds d) (hno : NoPosOn Ds (ksat K).1) :
    ∃ D' ⊆ Dc, ksatD K Dc = ((ksat K).1 ∪ D', (ksat K).2) :=
  runKD_eq K hDc hno _

/-- **The empty clause with and without `Dc`.** -/
theorem ksatD_bot_iff (hDc : ∀ d ∈ Dc, DcShape Ds d) (hno : NoPosOn Ds (ksat K).1) :
    PClause.bot ∈ (ksatD K Dc).1 ↔ PClause.bot ∈ (ksat K).1 := by
  obtain ⟨D', hD', he⟩ := ksatD_eq K hDc hno
  rw [he]
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact h
    · obtain ⟨-, ⟨l, hl⟩, -⟩ := hDc _ (hD' h)
      exact absurd hl (by simp [PClause.bot])
  · exact fun h => Finset.mem_union_left _ h

/-- **The successor contexts with and without `Dc`.** -/
theorem ksatD_ctx (hDc : ∀ d ∈ Dc, DcShape Ds d) (hno : NoPosOn Ds (ksat K).1) :
    (ksatD K Dc).2 = (ksat K).2 := by
  obtain ⟨D', -, he⟩ := ksatD_eq K hDc hno
  rw [he]

end Run

end ContextCalculus.CBAlg.GroundEqDiffRun
