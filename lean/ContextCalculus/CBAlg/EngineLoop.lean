import ContextCalculus.CBAlg.GroundPush
import ContextCalculus.CBAlg.GroundHyper

/-!
# A model of KM's nominal-mode saturation loop (twenty-second session)

The closure hypotheses of `posnom_model_full` are conditions on the *final*
state.  KM's loop (engine.rs) decides some of them when a clause is scanned
and later deletes clauses by subsumption.  This module models the loop per
context as a sequence of clause sets where each step keeps the set, inserts a
clause, or deletes a clause that another clause of the set subsumes (forward
and backward subsumption deletion, engine.rs `has_clause` / the arena's
`retire`), and shows which final-state conditions survive.

* `LoopStep`, `Mono`, **`mono_of_steps`**: every clause ever present is
  subsumed by a clause of every later state.
* **`starOK_of_later`**: a (*)-blocker present at scan time has a blocker in
  every later state, so (*) at the end implies (*) at scan time.
* `RSuccClS`: r-Succ with the hypothesis `a → a` present *up to
  subsumption* (the ground context may replace it by `→ a`, or refute it by
  `a →`).  **`rsuccClS_of_run`**: the scan-time decision gives `RSuccClS` in
  the final state.  `RSuccCl` (membership) is not preserved
  (`nv_rsuccCl_lost`).
* **`hyp_prem`**, **`inv_fullS`**: the inverse obligation of
  `GroundHyper.inv_full` from `RSuccClS`: a subsumer `→ a` serves as the
  Hyper premise; a subsumer with empty head is refuted through r-Pred.
* **`rsuccPushCl_of_run`**: KM's r-Succ for ground atoms with the exchange
  cut decided at scan time (pushed, blocked by (*), or covered) gives
  `RSuccPushCl` in the final state, although the covering ground clause may
  later be replaced by a strengthening: a strengthening that keeps the atom
  is again a cover, one that drops it is delivered by r-Pred (`KMDeliver`)
  and blocks the push.  This is engine.rs's comment on `rsucc_covered`
  ("the check is monotone") as a theorem.
* **`gsupp_of_hyp`**, **`gsupp_ann_of_rsucc`**, **`gsupp_all`**,
  **`root_ground_gsupp`**: the ground supports `GSupp` that
  `posnom_model_full` asks for, from the r-Succ closure: pushed atoms through
  their (possibly subsumed) hypothesis, covered atoms through the cover,
  produced atoms through the candidate model's own supports.
-/

namespace ContextCalculus.CBAlg.EngineLoop

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundRoot
  ContextCalculus.CBAlg.GroundPush ContextCalculus.CBAlg.GroundHyper ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.GroundReal

set_option linter.unusedSectionVars false

section Gen

variable {α β Ind : Type} [DecidableEq α] [DecidableEq β]

/-! ## The loop: insertion and subsumption deletion -/

/-- One step of one context's clause set: unchanged, a clause inserted, or a
clause deleted because another clause of the set subsumes it. -/
def LoopStep (S S' : Finset (PClause α)) : Prop :=
  S' = S ∨ (∃ c, S' = insert c S) ∨
    ∃ c ∈ S, ∃ d ∈ S, d ≠ c ∧ d.neg ⊆ c.neg ∧ d.pos ⊆ c.pos ∧ S' = S.erase c

/-- Clauses persist up to subsumption. -/
def Mono (S : ℕ → Finset (PClause α)) : Prop :=
  ∀ i j, i ≤ j → ∀ c ∈ S i, SubX' c (S j)

theorem subX_refl {c : PClause α} {S : Finset (PClause α)} (h : c ∈ S) : SubX' c S :=
  ⟨c, h, subset_rfl, subset_rfl⟩

theorem subX_trans {c : PClause α} {S S' : Finset (PClause α)} (h : SubX' c S)
    (hS : ∀ d ∈ S, SubX' d S') : SubX' c S' := by
  obtain ⟨d, hd, hn, hp⟩ := h
  obtain ⟨e, he, hen, hep⟩ := hS d hd
  exact ⟨e, he, hen.trans hn, hep.trans hp⟩

theorem subX_step {S S' : Finset (PClause α)} (h : LoopStep S S') : ∀ d ∈ S, SubX' d S' := by
  intro d hd
  rcases h with rfl | ⟨c, rfl⟩ | ⟨c, -, e, he, hne, hn, hp, rfl⟩
  · exact subX_refl hd
  · exact subX_refl (Finset.mem_insert_of_mem hd)
  · by_cases hdc : d = c
    · subst hdc; exact ⟨e, Finset.mem_erase.2 ⟨hne, he⟩, hn, hp⟩
    · exact subX_refl (Finset.mem_erase.2 ⟨hdc, hd⟩)

/-- **Persistence up to subsumption** along a run of loop steps. -/
theorem mono_of_steps {S : ℕ → Finset (PClause α)} (h : ∀ k, LoopStep (S k) (S (k + 1))) :
    Mono S := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun c hc => subX_refl hc
  | succ k _ ih => exact fun c hc => subX_trans (ih c hc) (subX_step (h k))

theorem subX_mono {S : ℕ → Finset (PClause α)} (hm : Mono S) {i j : ℕ} (hij : i ≤ j)
    {c : PClause α} (h : SubX' c (S i)) : SubX' c (S j) :=
  subX_trans h (hm i j hij)

/-- **(*) is decided monotonically**: a blocker at scan time leaves a blocker
in every later state. -/
theorem starOK_of_later {S : ℕ → Finset (PClause α)} (hm : Mono S) {i j : ℕ} (hij : i ≤ j)
    {eqA : α → Prop} {c : PClause α} {a : α} (h : StarOK eqA (S j) c a) :
    StarOK eqA (S i) c a := by
  rintro ⟨d, hd, hdn, hdp⟩
  obtain ⟨e, he, hen, hep⟩ := hm i j hij d hd
  exact h ⟨e, he, hen.trans hdn, fun b hb => hdp b (hep hb)⟩

/-! ## r-Succ with the hypothesis up to subsumption -/

/-- r-Succ into the ground context, the hypothesis present up to subsumption. -/
def RSuccClS (lt : α → α → Prop) (eqA trig : α → Prop) (S Sr : Finset (PClause α)) : Prop :=
  ∀ c ∈ S, ∀ a, trig a → MaxA lt c a → StarOK eqA S c a → SubX' (hypA a) Sr

theorem rsuccClS_of_rsuccCl {lt : α → α → Prop} {eqA trig : α → Prop}
    {S Sr : Finset (PClause α)} (h : RSuccCl lt eqA trig S Sr) : RSuccClS lt eqA trig S Sr :=
  fun c hc a ht hm hs => subX_refl (h c hc a ht hm hs)

/-- **r-Succ in the final state from the scan-time decision.**  Every final
receiver clause with a maximal trigger was scanned at some time `i`, where the
push was blocked by (*) or the hypothesis was (or had been) added. -/
theorem rsuccClS_of_run {lt : α → α → Prop} {eqA trig : α → Prop}
    {SQ SR : ℕ → Finset (PClause α)} (hQ : Mono SQ) (hR : Mono SR) {n : ℕ}
    (hscan : ∀ c ∈ SQ n, ∀ a, trig a → MaxA lt c a →
      ∃ i ≤ n, ¬ StarOK eqA (SQ i) c a ∨ SubX' (hypA a) (SR i)) :
    RSuccClS lt eqA trig (SQ n) (SR n) := by
  intro c hc a ht hm hs
  obtain ⟨i, hi, h | h⟩ := hscan c hc a ht hm
  · exact absurd (starOK_of_later hQ hi hs) h
  · exact subX_mono hR hi h

theorem mem_resA_neg {free : α → Prop} [DecidablePred free] {body head : Finset α}
    {prem : α → PClause α} {x : α} (h : x ∈ (resA free body head prem).neg) :
    (x ∈ body ∧ free x) ∨ ∃ a ∈ body, ¬ free a ∧ x ∈ (prem a).neg := by
  simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at h
  rcases h with h | ⟨a, ⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, h1, h2, h3⟩

theorem mem_resA_pos {free : α → Prop} [DecidablePred free] {body head : Finset α}
    {prem : α → PClause α} {x : α} (h : x ∈ (resA free body head prem).pos) :
    (∃ a ∈ body, ¬ free a ∧ x ∈ (prem a).pos.erase a) ∨ x ∈ head := by
  simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at h
  rcases h with ⟨a, ⟨h1, h2⟩, h3⟩ | h
  · exact Or.inl ⟨a, h1, h2, h3⟩
  · exact Or.inr h

/-- **A subsumed hypothesis still gives a Hyper premise.**  If `a → a` is
subsumed in the ground context and `a` has a support in the sender that meets
(*), the subsumer is `→ a` or `a → a` (a premise with `a` maximal); a subsumer
with empty head is refuted through r-Pred. -/
theorem hyp_prem {free : α → Prop} [DecidablePred free] {lt ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {eqA : α → Prop} {S Sr : Finset (PClause α)} {V : α → Prop}
    (hrp : RPredCl free lt eqA S Sr) (hsat : ∀ c ∈ S, c.sat V) {a : α} (hfa : ¬ free a)
    {sp : PClause α} (hsp : sp ∈ S) (hmx : MaxA lt sp a) (hst : StarOK eqA S sp a)
    (hspn : ∀ b ∈ sp.neg, V b) (hspp : ∀ b ∈ sp.pos, b ≠ a → ¬ V b)
    (hsub : SubX' (hypA a) Sr) :
    ∃ d ∈ Sr, MaxA ltr d a ∧ d.neg ⊆ {a} ∧ d.pos ⊆ {a} := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  simp only [hypA] at hdn hdp
  by_cases ha : a ∈ d.pos
  · exact ⟨d, hd, ⟨ha, fun b hb => by rw [Finset.mem_singleton.1 (hdp hb)]; exact hirr a⟩,
      hdn, hdp⟩
  exfalso
  obtain ⟨k, hk, hkn, hkp⟩ := hrp d hd (fun _ => sp) (fun x hx _ => by
    rw [Finset.mem_singleton.1 (hdn hx)]; exact ⟨hsp, hmx, hst⟩)
  obtain ⟨z, hz, hVz⟩ := hsat k hk (fun y hy => by
    rcases mem_resA_neg (hkn hy) with ⟨h1, h2⟩ | ⟨x, -, -, h3⟩
    · exact absurd (Finset.mem_singleton.1 (hdn h1) ▸ h2) hfa
    · exact hspn y h3)
  rcases mem_resA_pos (hkp hz) with ⟨x, hx, -, h3⟩ | h
  · rw [Finset.mem_singleton.1 (hdn hx)] at h3
    exact hspp z (Finset.mem_erase.1 h3).2 (Finset.mem_erase.1 h3).1 hVz
  · exact ha (Finset.mem_singleton.1 (hdp h) ▸ h)

/-- **The inverse obligation with the hypotheses up to subsumption.**
`GroundHyper.inv_full` with `RSuccClS` in place of `RSuccCl`. -/
theorem inv_fullS {free : α → Prop} [DecidablePred free] {lt ltr : α → α → Prop}
    (hirr : ∀ a, ¬ ltr a a) {eqA trig : α → Prop} {S Sr : Finset (PClause α)} {V : α → Prop}
    {body head : Finset α} (htrig : ∀ a ∈ body, ¬ free a → trig a)
    (hrs : RSuccClS lt eqA trig S Sr) (hhy : HyperFull ltr Sr body head)
    (hrp : RPredCl free lt eqA S Sr) (hg : GoodG free lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a ∈ body, free a → V a → GSupp free ltr Sr V a)
    (hb : ∀ a ∈ body, V a) : ∃ a ∈ head, V a := by
  classical
  let sp : α → PClause α := fun a =>
    if h : V a ∧ ¬ free a then Classical.choose (hg.2 a h.1 h.2) else PClause.bot
  have hsp : ∀ a, V a → ¬ free a → sp a ∈ S ∧ MaxA lt (sp a) a ∧
      (∀ b ∈ (sp a).neg, V b) ∧ ∀ b ∈ (sp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hg.2 a h1 h2)
    simp only [sp, dif_pos (And.intro h1 h2)]
    exact this
  have hhp : ∀ a ∈ body, ¬ free a →
      ∃ d ∈ Sr, MaxA ltr d a ∧ d.neg ⊆ {a} ∧ d.pos ⊆ {a} := by
    intro a ha hf
    obtain ⟨h1, h2, h3, h4⟩ := hsp a (hb a ha) hf
    have hst := star_of_supp hg.1 hneq h3 h4
    exact hyp_prem hirr hrp hg.1 hf h1 h2 hst h3 h4 (hrs _ h1 a (htrig a ha hf) h2 hst)
  let hq : α → PClause α := fun a =>
    if h : a ∈ body ∧ ¬ free a then Classical.choose (hhp a h.1 h.2) else PClause.bot
  have hhq : ∀ a ∈ body, ¬ free a → hq a ∈ Sr ∧ MaxA ltr (hq a) a ∧ (hq a).neg ⊆ {a} ∧
      (hq a).pos ⊆ {a} := by
    intro a h1 h2
    have := Classical.choose_spec (hhp a h1 h2)
    simp only [hq, dif_pos (And.intro h1 h2)]
    exact this
  let gp : α → PClause α := fun a =>
    if h : a ∈ body ∧ free a then Classical.choose (hgs a h.1 h.2 (hb a h.1)) else PClause.bot
  have hgp : ∀ a ∈ body, free a → gp a ∈ Sr ∧ MaxA ltr (gp a) a ∧ (∀ b ∈ lits (gp a), free b) ∧
      (∀ b ∈ (gp a).neg, V b) ∧ ∀ b ∈ (gp a).pos, b ≠ a → ¬ V b := by
    intro a h1 h2
    have := Classical.choose_spec (hgs a h1 h2 (hb a h1))
    simp only [gp, dif_pos (And.intro h1 h2)]
    exact this
  let pr : α → PClause α := fun a => if free a then gp a else hq a
  obtain ⟨d, hd, hdn, hdp⟩ := hhy pr (fun a ha => by
    by_cases hf : free a
    · simp only [pr, if_pos hf]; exact ⟨(hgp a ha hf).1, (hgp a ha hf).2.1⟩
    · simp only [pr, if_neg hf]; exact ⟨(hhq a ha hf).1, (hhq a ha hf).2.1⟩)
  have hdneg : ∀ x ∈ d.neg, V x := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_resF_neg (hdn hx)
    by_cases hf : free a
    · simp only [pr, if_pos hf] at hxa; exact (hgp a ha hf).2.2.2.1 x hxa
    · simp only [pr, if_neg hf] at hxa
      rw [Finset.mem_singleton.1 ((hhq a ha hf).2.2.1 hxa)]; exact hb a ha
  have hdpos : ∀ x ∈ d.pos, V x → x ∈ head := by
    intro x hx hVx
    rcases mem_resF_pos (hdp hx) with ⟨a, ha, hxa⟩ | h
    · by_cases hf : free a
      · simp only [pr, if_pos hf] at hxa
        exact absurd hVx ((hgp a ha hf).2.2.2.2 x (Finset.mem_erase.1 hxa).2
          (Finset.mem_erase.1 hxa).1)
      · simp only [pr, if_neg hf] at hxa
        exact absurd (Finset.mem_singleton.1 ((hhq a ha hf).2.2.2 (Finset.mem_erase.1 hxa).2))
          (Finset.mem_erase.1 hxa).1
    · exact h
  obtain ⟨k, hk, hkn, hkp⟩ := hrp d hd sp (fun x hx hf => by
    obtain ⟨h1, h2, h3, h4⟩ := hsp x (hdneg x hx) hf
    exact ⟨h1, h2, star_of_supp hg.1 hneq h3 h4⟩)
  obtain ⟨z, hz, hVz⟩ := hg.1 k hk (by
    intro y hy
    rcases Finset.mem_union.1 (hkn hy) with h | h
    · exact hdneg y (Finset.mem_filter.1 h).1
    · obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 h
      have hx' := Finset.mem_filter.1 hx
      exact (hsp x (hdneg x hx'.1) hx'.2).2.2.1 y hyx)
  rcases Finset.mem_union.1 (hkp hz) with h | h
  · obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.1 h
    have hx' := Finset.mem_filter.1 hx
    rw [Finset.mem_erase] at hzx
    exact absurd hVz ((hsp x (hdneg x hx'.1) hx'.2).2.2.2 z hzx.2 hzx.1)
  · exact ⟨z, hdpos z h hVz, hVz⟩

/-! ## KM's r-Succ for ground atoms with the exchange cut, after subsumption -/

/-- **The r-Succ closure for ground atoms in the final state from the
scan-time decision.**  At scan time `i` the atom was pushed, blocked by (*)
in the receiver, or covered by a ground clause of the ground context.  The
blocker and the cover may later be replaced by strengthenings; pushes are
never withdrawn. -/
theorem rsuccPushCl_of_run {lt : α → α → Prop} {ltq : β → β → Prop} {eqL : β → Prop}
    {A : Ind → Prop} {inds : α → Finset Ind} {P : ℕ → α → Prop} {emb : α → β}
    (hemb : Function.Injective emb)
    {SG : ℕ → Finset (PClause α)} {SQ : ℕ → Finset (PClause β)} (hG : Mono SG) (hQ : Mono SQ)
    {n : ℕ} (hP : ∀ i ≤ n, ∀ a, P i a → P n a)
    (hdel : KMDeliver A inds (P n) emb (SG n) (SQ n))
    (hscan : ∀ d ∈ SQ n, ∀ a, Ann A inds a → MaxA ltq d (emb a) → ∃ i ≤ n,
      P i a ∨ (∃ b ∈ SQ i, b.neg ⊆ d.neg ∧ ∀ x ∈ b.pos, x ∈ d.pos.erase (emb a) ∨ eqL x) ∨
      (∃ e ∈ SG i, MaxA lt e a ∧ e.pos.image emb ⊆ d.pos ∧ e.neg.image emb ⊆ d.neg ∧
        (∀ b ∈ e.neg, P i b) ∧ ∀ b ∈ lits e, Ann A inds b)) :
    RSuccPushCl lt ltq eqL A inds (P n) emb (SG n) (SQ n) := by
  intro d hd a hA hmax
  obtain ⟨i, hi, hP' | ⟨b, hb, hbn, hbp⟩ | ⟨e, he, hme, hep, hen, hPe, heA⟩⟩ :=
    hscan d hd a hA hmax
  · exact Or.inl (hP i hi a hP')
  · obtain ⟨b', hb', hbn', hbp'⟩ := hQ i n hi b hb
    exact Or.inr (Or.inl ⟨b', hb', hbn'.trans hbn, fun x hx => hbp x (hbp' hx)⟩)
  obtain ⟨e', he', hen', hep'⟩ := hG i n hi e he
  have hA' : ∀ b ∈ lits e', Ann A inds b := fun b hb => heA b (by
    rcases mem_lits.1 hb with h | h
    · exact mem_lits.2 (Or.inl (hen' h))
    · exact mem_lits.2 (Or.inr (hep' h)))
  have hP'' : ∀ b ∈ e'.neg, P n b := fun b hb => hP i hi b (hPe b (hen' hb))
  by_cases ha : a ∈ e'.pos
  · refine Or.inr (Or.inr ⟨e', he', ⟨ha, fun b hb => hme.2 b (hep' hb)⟩,
      (Finset.image_subset_image hep').trans hep, (Finset.image_subset_image hen').trans hen,
      hP'', hA'⟩)
  · obtain ⟨q, hq, hqn, hqp⟩ := hdel e' he' hA' hP''
    refine Or.inr (Or.inl ⟨q, hq, fun x hx => ?_, fun x hx => Or.inl ?_⟩)
    · exact hen (Finset.image_subset_image hen' (hqn hx))
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hqp hx)
      refine Finset.mem_erase.2 ⟨fun h => ha (hemb h ▸ hy), ?_⟩
      exact hep (Finset.mem_image_of_mem _ (hep' hy))

/-! ## Ground supports from the r-Succ closure -/

/-- A pushed atom that the ground model makes true has a ground support: its
hypothesis or the clause that subsumed it. -/
theorem gsupp_of_hyp {free : α → Prop} {ltr : α → α → Prop} (hirr : ∀ a, ¬ ltr a a)
    {Sr : Finset (PClause α)} {V : α → Prop} (hsat : ∀ c ∈ Sr, c.sat V) {a : α}
    (hfa : free a) (hVa : V a) (h : SubX' (hypA a) Sr) : GSupp free ltr Sr V a := by
  obtain ⟨d, hd, hdn, hdp⟩ := h
  simp only [hypA] at hdn hdp
  have hall : ∀ b ∈ d.neg, V b := fun b hb => by rw [Finset.mem_singleton.1 (hdn hb)]; exact hVa
  by_cases ha : a ∈ d.pos
  · refine ⟨d, hd, ⟨ha, fun b hb => by rw [Finset.mem_singleton.1 (hdp hb)]; exact hirr a⟩,
      fun b hb => ?_, hall, fun b hb hba => absurd (Finset.mem_singleton.1 (hdp hb)) hba⟩
    rcases mem_lits.1 hb with h | h
    · rw [Finset.mem_singleton.1 (hdn h)]; exact hfa
    · rw [Finset.mem_singleton.1 (hdp h)]; exact hfa
  · obtain ⟨z, hz, -⟩ := hsat d hd hall
    exact absurd (Finset.mem_singleton.1 (hdp hz) ▸ hz) ha

/-- **Ground supports of the announced atoms from KM's r-Succ rule.**  A true
announced ground atom that the receiver supports is pushed (its hypothesis,
up to subsumption, supports it), cannot be blocked, or is covered (the cover
supports it). -/
theorem gsupp_ann_of_rsucc {lt : α → α → Prop} (hirr : ∀ a, ¬ lt a a) {ltq : β → β → Prop}
    {eqL : β → Prop} {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    (hemb : Function.Injective emb)
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop} {G : α → Prop}
    (hrs : RSuccPushCl lt ltq eqL A inds P emb SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hneq : ∀ x, eqL x → ¬ J x) (hGs : ∀ c ∈ SG, c.sat G)
    (hGJ : ∀ a, Ann A inds a → (G a ↔ J (emb a)))
    (hPh : ∀ a, P a → SubX' (hypA a) SG)
    {a : α} (hA : Ann A inds a) (hGa : G a) (hsupp : SuppA ltq SQ J (emb a)) :
    GSupp (fun _ => True) lt SG G a := by
  obtain ⟨d, hd, hmax, hdn, hdp⟩ := hsupp
  rcases hrs d hd a hA hmax with hP | ⟨b, hb, hbn, hbp⟩ | ⟨e, he, hme, hep, hen, -, heA⟩
  · exact gsupp_of_hyp hirr hGs trivial hGa (hPh a hP)
  · exfalso
    obtain ⟨x, hx, hJx⟩ := hJ b hb (fun y hy => hdn y (hbn hy))
    rcases hbp x hx with hx' | hx'
    · exact hdp x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1 hJx
    · exact hneq x hx' hJx
  · refine ⟨e, he, hme, fun _ _ => trivial, fun b hb => ?_, fun b hb hba hGb => ?_⟩
    · exact (hGJ b (heA b (mem_lits.2 (Or.inl hb)))).2 (hdn _ (hen (Finset.mem_image_of_mem _ hb)))
    · exact hdp _ (hep (Finset.mem_image_of_mem _ hb)) (fun h => hba (hemb h))
        ((hGJ b (heA b (mem_lits.2 (Or.inr hb)))).1 hGb)

/-- **Every true ground atom has a ground support**, for a ground model that
satisfies the ground context, agrees with the receiver on the announced
interface and supports the atoms it produces. -/
theorem gsupp_all {lt : α → α → Prop} (hirr : ∀ a, ¬ lt a a) {ltq : β → β → Prop}
    {eqL : β → Prop} {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    (hemb : Function.Injective emb)
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop} {G : α → Prop}
    (hrs : RSuccPushCl lt ltq eqL A inds P emb SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hneq : ∀ x, eqL x → ¬ J x) (hGs : ∀ c ∈ SG, c.sat G)
    (hGJ : ∀ a, Ann A inds a → (G a ↔ J (emb a)))
    (hprod : ∀ a, ¬ Ann A inds a → G a → SuppA lt SG G a)
    (hPh : ∀ a, P a → SubX' (hypA a) SG)
    (hsuppQ : ∀ a, Ann A inds a → J (emb a) → SuppA ltq SQ J (emb a)) :
    ∀ a, G a → GSupp (fun _ => True) lt SG G a := by
  intro a hGa
  by_cases hA : Ann A inds a
  · exact gsupp_ann_of_rsucc hirr hemb hrs hJ hneq hGs hGJ hPh hA hGa
      (hsuppQ a hA ((hGJ a hA).1 hGa))
  · obtain ⟨c, hc, hm, hn, hp⟩ := hprod a hA hGa
    exact ⟨c, hc, hm, fun _ _ => trivial, hn, hp⟩

/-- **The root side with ground supports.**  From KM's Join closure, r-Pred
delivery, the r-Succ closure and the receiver's supports: a model of the
ground context that agrees with the receiver on the announced interface and
in which every true ground atom has a ground support (`GSupp`, the hypothesis
`hgs` of `posnom_model_full`). -/
theorem root_ground_gsupp [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {inds : α → Finset Ind} (hR2 : ∀ a b, lt a b → inds a ⊆ inds b)
    {ltq : β → β → Prop} {eqL : β → Prop}
    {A : Ind → Prop} {P : α → Prop} {emb : α → β} (hemb : Function.Injective emb)
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : JoinCl lt SG) (hdel : KMDeliver A inds P emb SG SQ)
    (hrs : RSuccPushCl lt ltq eqL A inds P emb SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hsuppQ : ∀ a, Ann A inds a → J (emb a) → SuppA ltq SQ J (emb a))
    (hneq : ∀ x, eqL x → ¬ J x) (hPh : ∀ a, P a → SubX' (hypA a) SG) :
    ∃ G : α → Prop, (∀ c ∈ SG, c.sat G) ∧ (∀ a, Ann A inds a → (G a ↔ J (emb a))) ∧
      ∀ a, G a → GSupp (fun _ => True) lt SG G a := by
  classical
  obtain ⟨rk, hinj, hext, hlow⟩ :=
    exists_rank_extending_lower lt hirr htrans (Ann A inds) (ann_down A hR2)
  have hpush := pushCut_of_rsucc hemb hrs hJ
    (fun _ _ a _ hA hJa => hsuppQ a hA hJa) hneq
  obtain ⟨hsat, hagr⟩ := root_ground_cut_rank rk hinj (closedR_of_closedMaximal hext
    (closedMaximal_of_join hcl)) hcl hlow hdel hpush hJ
  refine ⟨_, hsat, hagr, gsupp_all hirr hemb hrs hJ hneq hsat hagr (fun a hA hGa => ?_) hPh
    hsuppQ⟩
  exact produced_suppG rk SG (Ann A inds) _ lt hirr
    (fun c _ a _ b _ hab => hext a b hab) hA hGa

/-- **Ground supports along an atom map** (the ground context over
`Con × Ind` seen in the element language). -/
theorem gsupp_mapC {lt : α → α → Prop} {ltr : β → β → Prop} {isG : β → Prop} {emb : α → β}
    (hg : ∀ a, isG (emb a))
    (hltr : ∀ a b, ltr (emb a) (emb b) → lt a b)
    {SG : Finset (PClause α)} {G : α → Prop} {V : β → Prop} (hV : ∀ a, V (emb a) ↔ G a)
    {a : α} (h : GSupp (fun _ => True) lt SG G a) :
    GSupp isG ltr (SG.image (mapC emb)) V (emb a) := by
  obtain ⟨e, he, hm, -, hn, hp⟩ := h
  refine ⟨mapC emb e, Finset.mem_image_of_mem _ he, ⟨Finset.mem_image_of_mem _ hm.1, ?_⟩,
    fun b hb => ?_, fun b hb => ?_, fun b hb hba => ?_⟩
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact fun h => hm.2 b hb (hltr a b h)
  · rcases mem_lits.1 hb with h | h <;>
    · obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 h; exact hg b'
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb; exact (hV b').2 (hn b' hb')
  · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    exact fun h => hp b' hb' (fun h' => hba (h' ▸ rfl)) ((hV b').1 h)

/-- **The receiver's supports of ground atoms** (item (iii) of section 4.33):
the candidate model of a context without interface (the query context)
supports every true atom, ground atoms included. -/
theorem root_suppQ (rk : β → ℕ) (SQ : Finset (PClause β)) (J0 : β → Prop) {ltq : β → β → Prop}
    (hirr : ∀ a, ¬ ltq a a)
    (hord : ∀ c ∈ SQ, ∀ a ∈ c.pos, ∀ b ∈ c.pos, ltq a b → rk a < rk b) :
    ∀ a, ItrueOver rk SQ (fun _ => False) J0 a →
      SuppA ltq SQ (ItrueOver rk SQ (fun _ => False) J0) a :=
  fun _ ha => produced_suppG rk SQ (fun _ => False) J0 ltq hirr hord (fun h => h) ha

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- **`RealOK.inv` over `XB` with full Hyper in the ground context**, the r-Succ
hypotheses present up to subsumption (`RSuccClS`). -/
theorem inv_of_rulesB_fullS {O : List (OClause F Con Rol)}
    {lt ltr : XB F Con Rol Ind → XB F Con Rol Ind → Prop} (hirr : ∀ a, ¬ ltr a a)
    {eqA : XB F Con Rol Ind → Prop} {S Sr : Finset (PClause (XB F Con Rol Ind))}
    {V : XB F Con Rol Ind → Prop}
    (hrs : RSuccClS lt eqA TrigB S Sr)
    (hhy : ∀ oc ∈ O, ∀ o : Ind, HyperFull ltr Sr
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : RPredCl IsGB lt eqA S Sr) (hg : GoodG IsGB lt S V) (hneq : ∀ b, eqA b → ¬ V b)
    (hgs : ∀ a, IsGB a → V a → GSupp IsGB ltr Sr V a) :
    ∀ oc ∈ O, ∀ o : Ind, (∀ a ∈ oc.body, V (.a (invX o a))) →
      ∃ a ∈ oc.head, V (.a (invX o a)) := by
  intro oc hoc o hb
  obtain ⟨a, ha, hVa⟩ := inv_fullS (free := IsGB) hirr (fun a ha hf => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact trig_invX o b (fun h => hf ((isGB_a _).2 h)))
    hrs (hhy oc hoc o) hrp hg hneq (fun a _ hf hV => hgs a hf hV) (by
      intro a ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact hb b hb')
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  exact ⟨b, hb', hVa⟩

/-- **Every field of `RealOK`** with full Hyper in the ground context
(`HyperFull`) and ground supports (`GSupp`) in place of `HyperCl IsGB`. -/
theorem realOK_of_forest_fullS {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (r : Real F Con Rol Ind E) (VB : E → XB F Con Rol Ind → Prop)
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) (par : E → Option (E × F)) (G : Con → Ind → Prop)
    (SE Sr : E → Finset (PClause (XB F Con Rol Ind)))
    (lt ltr : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (eqA : XB F Con Rol Ind → Prop)
    (hgood : ∀ e, GoodG IsGB (lt e) (SE e) (VB e))
    (hG : ∀ e B o, VB e (.a (.g B o)) ↔ G B o)
    (hI : ∀ e p i, par e = some (p, i) → ∀ a, IfcB a → (VB e a ↔ VB p (upB i a)))
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = some (e, i))
    (hgc : ∀ B o, r.gc B o ↔ G B o)
    (hrootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o)
    (hrootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o')
    (hrootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o)
    (hindInj : Function.Injective r.ind)
    (hchildNR : ∀ e i o, r.ρ e i = none → r.next e i ≠ r.ind o)
    (hnomExact : ∀ o o', r.gc (nom o) o' ↔ o' = o)
    (hnonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o))))
    (hloc : ∀ e, LocClB O (lt e) (r.ρ e) (SE e))
    (hirr : ∀ e a, ¬ ltr e a a)
    (hrs : ∀ e, RSuccClS (lt e) eqA TrigB (SE e) (Sr e))
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
    (hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (ltr e) (Sr e) (VB e) a) :
    RealOK O nom r := by
  obtain ⟨hgnd, hifc, -⟩ := real_gnd_ifc r VB hVr par G hpar hG hI hgc
  refine ⟨hgnd, hrootC, hrootRo, hrootRi, hindInj, hchildNR, hifc, hnomExact, hnonRoot,
    fun e oc hoc t ht hb => ?_, fun e oc hoc o hb => ?_⟩
  · simp only [hVr] at hb ⊢
    exact loc_of_clB (hloc e) (hgood e) oc hoc t ht hb
  · simp only [hVr] at hb ⊢
    exact inv_of_rulesB_fullS (hirr e) (hrs e) (hhy e) (hrp e) (hgood e) (hneq e) (hgs e) oc hoc o hb

/-- **The end-to-end model for positive nominals after subsumption deletion**:
`posnom_model_full` with `RSuccClS` (hypotheses up to subsumption) for `RSuccCl`; with full Hyper in the
ground context: `posnom_model` with `HyperFull` and ground supports in place
of `HyperCl IsGB`. -/
theorem posnom_model_fullS {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    (hO : ∀ oc ∈ O, RShape oc)
    (r : Real F Con Rol Ind E) (VB : E → XB F Con Rol Ind → Prop)
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a))
    (dep : E → ℕ) (par : E → Option (E × F))
    (hdep : ∀ e p i, par e = some (p, i) → dep p < dep e)
    (SE Sr : E → Finset (PClause (XB F Con Rol Ind))) (core : E → Finset (XB F Con Rol Ind))
    (lt ltr : E → XB F Con Rol Ind → XB F Con Rol Ind → Prop) (rk : E → XB F Con Rol Ind → ℕ)
    (eqA : XB F Con Rol Ind → Prop) (G : Con → Ind → Prop)
    (hirr : ∀ e a, ¬ lt e a a) (hirrr : ∀ e a, ¬ ltr e a a)
    (hroot : ∀ e, par e = none →
      GoodG IsGB (lt e) (SE e) (VB e) ∧ ∀ B o, VB e (.a (.g B o)) ↔ G B o)
    (hV : ∀ e p i, par e = some (p, i) →
      VB e = ItrueOver (rk e) (SE e) IfcB (childValB i (VB p)))
    (hinj : ∀ e p i, par e = some (p, i) → Function.Injective (rk e))
    (htm : ∀ e p i, par e = some (p, i) → TermMajor (rk e))
    (hord : ∀ e, ∀ c ∈ SE e, ∀ a ∈ c.pos, ∀ b ∈ c.pos, lt e a b → rk e a < rk e b)
    (hbody : ∀ e p i, par e = some (p, i) → ∀ c ∈ SE e, ∀ a ∈ c.neg, IfcB a)
    (hcl : ∀ e p i, par e = some (p, i) →
      PredGClG IsGB (upB i) IfcB (lt p) (core e) (SE e) (SE p))
    (hcore : ∀ e p i, par e = some (p, i) → ∀ a ∈ core e, VB p (upB i a))
    (hdel : ∀ e p i, par e = some (p, i) →
      DeliverCl IsGB (upB i) IfcB (lt p) (lt e) (SE p) (SE e))
    (hpar : ∀ e i, r.ρ e i = none → HasF (r.V e) i → par (r.next e i) = some (e, i))
    (hgc : ∀ B o, r.gc B o ↔ G B o)
    (hrootC : ∀ o B, r.V (r.ind o) (.l (.cx B)) ↔ r.gc B o)
    (hrootRo : ∀ o R o', r.V (r.ind o) (.ro R o') ↔ r.gr R o o')
    (hrootRi : ∀ o R o', r.V (r.ind o) (.ri R o') ↔ r.gr R o' o)
    (hindInj : Function.Injective r.ind)
    (hchildNR : ∀ e i o, r.ρ e i = none → r.next e i ≠ r.ind o)
    (hnomExact : ∀ o o', r.gc (nom o) o' ↔ o' = o)
    (hnonRoot : ∀ e, (∀ o, e ≠ r.ind o) → ∀ o, ¬ r.V e (.l (.cx (nom o))))
    (hloc : ∀ e, LocClB O (lt e) (r.ρ e) (SE e))
    (hrs : ∀ e, RSuccClS (lt e) eqA TrigB (SE e) (Sr e))
    (hhy : ∀ e, ∀ oc ∈ O, ∀ o : Ind, HyperFull (ltr e) (Sr e)
      (oc.body.map (fun a => XB.a (invX o a))).toFinset
      (oc.head.map (fun a => XB.a (invX o a))).toFinset)
    (hrp : ∀ e, RPredCl IsGB (lt e) eqA (SE e) (Sr e))
    (hneq : ∀ e b, eqA b → ¬ VB e b)
    (hgs : ∀ e a, IsGB a → VB e a → GSupp IsGB (ltr e) (Sr e) (VB e) a)
    {e0 : E} {Q : Con} (hQ : VB e0 (.a (.l (.cx Q)))) :
    Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0 := by
  classical
  let G' : XB F Con Rol Ind → Prop := fun a => match a with
    | .a (.g B o) => G B o
    | _ => False
  have hf := ground_forestD (isG := IsGB) upB IfcB gB_ifc gB_up upB_ng dep par hdep SE core lt rk
    VB G' hirr (fun e he => ⟨(hroot e he).1, fun a ha => by
      rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
      exact (hroot e he).2 B o⟩) hV hinj (fun e p i h => ifcB_lower (htm e p i h)) hord hbody
    hcl hcore hdel
  have hok := realOK_of_forest_fullS (nom := nom) r VB hVr par G SE Sr lt ltr eqA (fun e => (hf e).1)
    (fun e B o => (hf e).2.1 (.a (.g B o)) trivial) (fun e => (hf e).2.2) hpar hgc hrootC
    hrootRo hrootRi hindInj hchildNR hnomExact hnonRoot hloc hirrr hrs hhy hrp hneq hgs
  obtain ⟨h1, h2, h3, -⟩ := GroundReal.forest_model hO hok
  exact ⟨h1, h2, h3, (hVr e0 _).2 hQ⟩

/-- The ground concept atoms in the element language. -/
def embGB : Con × Ind → XB F Con Rol Ind := fun p => .a (.g p.1 p.2)

theorem embGB_inj : Function.Injective (embGB : Con × Ind → XB F Con Rol Ind) := by
  rintro ⟨B, o⟩ ⟨B', o'⟩ h
  simp only [embGB, XB.a.injEq, XA.g.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- **`posnom_model_full`'s ground supports from the root side.**  With the
ground context of the element taken as the image of the ground context over
`Con × Ind`, and the element reading the ground atoms off `G`, every true
ground atom has a ground support (`hgs`), given the support property of
`root_ground_gsupp`. -/
theorem hgs_of_root {lt : Con × Ind → Con × Ind → Prop}
    {ltr : XB F Con Rol Ind → XB F Con Rol Ind → Prop}
    (hltr : ∀ a b, ltr (embGB a) (embGB b) → lt a b)
    {SG : Finset (PClause (Con × Ind))} {G : Con × Ind → Prop} {V : XB F Con Rol Ind → Prop}
    (hV : ∀ B o, V (.a (.g B o)) ↔ G (B, o))
    (hG : ∀ a, G a → GSupp (fun _ => True) lt SG G a) :
    ∀ a, IsGB a → V a → GSupp IsGB ltr (SG.image (mapC embGB)) V a := by
  intro a ha hVa
  rcases a with (a | ⟨B, o⟩ | _ | _ | _) | _ | _ <;> simp only [IsGB] at ha
  exact gsupp_mapC (emb := embGB) (fun _ => trivial) hltr (fun p => hV p.1 p.2)
    (hG (B, o) ((hV B o).1 hVa))

/-! ## The readout of the counter-model -/

/-- Every nominal concept denotes exactly one element. -/
def NomOK {D : Type} (I : Interp F Con Rol D) (nom : Ind → Con) : Prop :=
  ∀ o, ∃ d, ∀ e, I.conc (nom o) e ↔ e = d

/-- `O ⊨ A ⊑ B` over the models in which every nominal is a singleton. -/
def EntailsNom (O : List (OClause F Con Rol)) (nom : Ind → Con) (A B : Con) : Prop :=
  ∀ (D : Type) (I : Interp F Con Rol D), Model I O → NomOK I nom → ∀ d, I.conc A d → I.conc B d

/-- `O` has a model in which every nominal is a singleton. -/
def ConsistentNom (O : List (OClause F Con Rol)) (nom : Ind → Con) : Prop :=
  ∃ (D : Type) (I : Interp F Con Rol D), Model I O ∧ NomOK I nom

/-- **Readout of a non-subsumption.**  The conclusion of
`posnom_model_fullS` (or `posnom_model_full`) and a query valuation in which
`B(x)` is false refute `O ⊨ Q ⊑ B` (nominal semantics); the model also shows
`O` consistent. -/
theorem posnom_readout {E : Type} {O : List (OClause F Con Rol)} {nom : Ind → Con}
    {r : Real F Con Rol Ind E} {VB : E → XB F Con Rol Ind → Prop}
    (hVr : ∀ e a, r.V e a ↔ VB e (.a a)) {e0 : E} {Q B : Con}
    (hfull : Model r.interp O ∧ (∀ o e, r.interp.conc (nom o) e ↔ e = r.ind o) ∧
      (∀ B o, r.interp.conc B (r.ind o) ↔ r.gc B o) ∧ r.interp.conc Q e0)
    (hB : ¬ VB e0 (.a (.l (.cx B)))) :
    ¬ EntailsNom O nom Q B ∧ ConsistentNom O nom := by
  have hnom : NomOK r.interp nom := fun o => ⟨r.ind o, hfull.2.1 o⟩
  refine ⟨fun h => hB ?_, ⟨E, r.interp, hfull.1, hnom⟩⟩
  exact (hVr e0 _).1 (h E r.interp hfull.1 hnom e0 hfull.2.2.2)

end ContextCalculus.CBAlg.EngineLoop
