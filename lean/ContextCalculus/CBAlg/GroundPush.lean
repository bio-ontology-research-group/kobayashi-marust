import ContextCalculus.CBAlg.GroundRoot

/-!
# `PushOK` from KM's r-Succ rule with the exchange cut (work item 1)

`GroundRoot.root_ground` needs `PushOK`: every announced ground atom that the
receiver's model makes true and that occurs in a ground-clause body was
pushed by the receiver.  KM does not meet `PushOK` as stated: its r-Succ scan
(engine.rs, the `root_succ_form` branch of the Succ scan) skips the push of a
maximal ground atom `a` of a receiver clause `c` when

* (*) blocks it (`rsucc_blocked`: a receiver clause with body inside `c`'s
  body and head inside `c`'s other head atoms plus merge-form equality
  literals), or
* the exchange cut covers it (`rsucc_covered`, docs/PER-CONTEXT-ORDERING.md
  section 14.2: a worked-off ground clause `e` with `a` maximal, every head
  literal of `e` a head literal of `c`, every body atom of `e` pushed by the
  receiver and a body atom of `c`).

In the covered case the ground context's consequences of `a` are not
delivered under `a`, but under the body of `e` (Join of `e` with the clause
that reads `a`).  This module proves that this suffices.

* `CutCover`, `PushCut`: the semantic form: a true announced body atom is
  pushed, or covered by a ground clause whose body is pushed and true and
  whose other head atoms are false.  `pushCut_of_pushOK`: weaker than
  `PushOK`.
* **`iface_sat_cut`**: under `JoinCl`, `KMDeliver` and `PushCut`, the receiver's
  model satisfies every ground clause inside the announced interface (by
  induction on the number of unpushed body atoms: each Join with a cover
  replaces one unpushed atom by pushed ones).
* **`root_ground_cut_rank`**, **`root_ground_cut`**, **`root_groundX_cut`**:
  `root_ground_rank`, `root_ground`, `root_groundX` with `PushCut`.
* `RSuccPushCl`: KM's r-Succ rule for ground atoms as a closure condition on
  the final state (pushed, blocked by (*), or covered; merge hypotheses as
  cover bodies are not modelled).  **`pushCut_of_rsucc`**: `PushCut` from
  `RSuccPushCl`, supports of the receiver's true ground atoms (the receiver's
  candidate model, `GroundAgree.produced_suppG`) and no true equality
  literal.
* **`root_ground_rsucc`**, **`root_groundX_rsucc`**: the root side with
  `PushOK` replaced by these engine conditions.
-/

namespace ContextCalculus.CBAlg.GroundPush

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRoot

set_option linter.unusedSectionVars false

section Gen

variable {α β Ind : Type} [DecidableEq α] [DecidableEq β]

/-- The exchange cut's cover of a true ground atom `a`: a ground clause with
`a` maximal, every body atom pushed by the receiver and true in its model,
every other head atom false, every literal announced. -/
def CutCover (lt : α → α → Prop) (A : Ind → Prop) (inds : α → Finset Ind) (P : α → Prop)
    (emb : α → β) (SG : Finset (PClause α)) (J : β → Prop) (a : α) : Prop :=
  ∃ e ∈ SG, MaxA lt e a ∧ (∀ b ∈ e.neg, P b ∧ J (emb b)) ∧
    (∀ b ∈ e.pos, b ≠ a → ¬ J (emb b)) ∧ ∀ b ∈ lits e, Ann A inds b

/-- Every announced atom that the receiver's model makes true and that occurs
in a body of the ground context was pushed by the receiver or is covered. -/
def PushCut (lt : α → α → Prop) (A : Ind → Prop) (inds : α → Finset Ind) (P : α → Prop)
    (emb : α → β) (SG : Finset (PClause α)) (J : β → Prop) : Prop :=
  ∀ c ∈ SG, ∀ a ∈ c.neg, Ann A inds a → J (emb a) → P a ∨ CutCover lt A inds P emb SG J a

theorem pushCut_of_pushOK {lt : α → α → Prop} {A : Ind → Prop} {inds : α → Finset Ind}
    {P : α → Prop} {emb : α → β} {SG : Finset (PClause α)} {J : β → Prop}
    (h : PushOK A inds P emb SG J) : PushCut lt A inds P emb SG J :=
  fun c hc a ha hA hJ => Or.inl (h c hc a ha hA hJ)

/-- **The receiver's model satisfies the announced ground clauses**, with the
exchange cut. -/
theorem iface_sat_cut {lt : α → α → Prop} {A : Ind → Prop} {inds : α → Finset Ind}
    {P : α → Prop} {emb : α → β} {SG : Finset (PClause α)} {SQ : Finset (PClause β)}
    {J : β → Prop}
    (hcl : JoinCl lt SG) (hdel : KMDeliver A inds P emb SG SQ)
    (hpush : PushCut lt A inds P emb SG J) (hJ : ∀ d ∈ SQ, d.sat J) :
    ∀ c ∈ SG, (∀ a ∈ lits c, Ann A inds a) → c.sat (fun a => J (emb a)) := by
  classical
  suffices H : ∀ n, ∀ c ∈ SG, (c.neg.filter (fun a => ¬ P a)).card = n →
      (∀ a ∈ lits c, Ann A inds a) → c.sat (fun a => J (emb a)) from
    fun c hc hall => H _ c hc rfl hall
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc hn hall hneg
    by_cases hP : ∀ a ∈ c.neg, P a
    · obtain ⟨d, hd, hstr⟩ := hdel c hc hall hP
      exact (sat_mapC emb J c).1 (sat_of_strengthens J hstr (hJ d hd)) hneg
    push Not at hP
    obtain ⟨a, ha, hPa⟩ := hP
    rcases hpush c hc a ha (hall a (mem_lits.2 (Or.inl ha))) (hneg a ha) with hPa' | hcov
    · exact absurd hPa' hPa
    obtain ⟨e, he, hmax, hen, hep, heA⟩ := hcov
    have hae : a ∉ e.neg := fun h => hPa (hen a h).1
    -- every body atom of the resolvent is true
    have hbody : ∀ x ∈ e.neg ∪ c.neg.erase a, J (emb x) := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (hen x hx).2
      · exact hneg x (Finset.mem_erase.1 hx).2
    -- a true head atom of the resolvent lies in `c.pos`
    have hhead : ∀ x ∈ e.pos.erase a ∪ c.pos, J (emb x) → x ∈ c.pos := by
      intro x hx hJx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact absurd hJx (hep x (Finset.mem_erase.1 hx).2 (Finset.mem_erase.1 hx).1)
      · exact hx
    rcases hcl e he c hc a hae hmax ha with ⟨x, hxn, hxp⟩ | ⟨r, hr, hrn, hrp⟩
    · exact ⟨x, hhead x hxp (hbody x hxn), hbody x hxn⟩
    · have hlt : (r.neg.filter (fun a => ¬ P a)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · obtain ⟨hxr, hxP⟩ := Finset.mem_filter.1 hx
          rcases Finset.mem_union.1 (hrn hxr) with hx' | hx'
          · exact absurd (hen x hx').1 hxP
          · exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hx').2, hxP⟩
        · obtain ⟨har, -⟩ := Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨ha, hPa⟩))
          rcases Finset.mem_union.1 (hrn har) with h' | h'
          · exact hae h'
          · exact (Finset.mem_erase.1 h').1 rfl
      have hrA : ∀ x ∈ lits r, Ann A inds x := by
        intro x hx
        rcases mem_lits.1 hx with hx | hx
        · rcases Finset.mem_union.1 (hrn hx) with hx' | hx'
          · exact heA x (mem_lits.2 (Or.inl hx'))
          · exact hall x (mem_lits.2 (Or.inl (Finset.mem_erase.1 hx').2))
        · rcases Finset.mem_union.1 (hrp hx) with hx' | hx'
          · exact heA x (mem_lits.2 (Or.inr (Finset.mem_erase.1 hx').2))
          · exact hall x (mem_lits.2 (Or.inr hx'))
      obtain ⟨x, hx, hJx⟩ := ih _ hlt r hr rfl hrA (fun y hy => hbody y (hrn hy))
      exact ⟨x, hhead x (hrp hx) hJx, hJx⟩

/-- **The root side with the exchange cut, with a rank.** -/
theorem root_ground_cut_rank (rk : α → ℕ) (hinj : Function.Injective rk) {lt : α → α → Prop}
    {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hclR : ClosedR rk SG) (hcl : JoinCl lt SG) (hlow : LowerSet rk (Ann A inds))
    (hdel : KMDeliver A inds P emb SG SQ) (hpush : PushCut lt A inds P emb SG J)
    (hJ : ∀ d ∈ SQ, d.sat J) :
    (∀ c ∈ SG, c.sat (ItrueOver rk SG (Ann A inds) (fun a => J (emb a)))) ∧
      ∀ a, Ann A inds a → (ItrueOver rk SG (Ann A inds) (fun a => J (emb a)) a ↔ J (emb a)) :=
  ⟨based_model_correct rk SG _ _ hinj hclR hlow (iface_sat_cut hcl hdel hpush hJ),
    fun _ ha => ItrueOver_of_V rk SG _ _ ha⟩

/-- **The root side with the exchange cut.**  `root_ground` with `PushCut`
in place of `PushOK`. -/
theorem root_ground_cut [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {inds : α → Finset Ind} (hR2 : ∀ a b, lt a b → inds a ⊆ inds b)
    {A : Ind → Prop} {P : α → Prop} {emb : α → β}
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : JoinCl lt SG)
    (hdel : KMDeliver A inds P emb SG SQ) (hpush : PushCut lt A inds P emb SG J)
    (hJ : ∀ d ∈ SQ, d.sat J) :
    ∃ G : α → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ J (emb a)) := by
  classical
  obtain ⟨rk, hinj, hext, hlow⟩ :=
    exists_rank_extending_lower lt hirr htrans (Ann A inds) (ann_down A hR2)
  exact ⟨_, root_ground_cut_rank rk hinj (closedR_of_closedMaximal hext
    (closedMaximal_of_join hcl)) hcl hlow hdel hpush hJ⟩

/-- **KM's r-Succ rule for ground atoms** as a closure condition on the
final state (engine.rs, the `root_succ_form` branch of the Succ scan): for
every receiver clause `d` with an announced ground atom maximal, the atom was
pushed, or the push is blocked by (*) (`rsucc_blocked`: a receiver clause
with body inside `d`'s body and head inside `d`'s other head atoms plus
equality literals `eqL`), or covered (`rsucc_covered`: a ground clause with
the atom maximal, head inside `d`'s head, body pushed and inside `d`'s
body). -/
def RSuccPushCl (lt : α → α → Prop) (ltq : β → β → Prop) (eqL : β → Prop) (A : Ind → Prop)
    (inds : α → Finset Ind) (P : α → Prop) (emb : α → β) (SG : Finset (PClause α))
    (SQ : Finset (PClause β)) : Prop :=
  ∀ d ∈ SQ, ∀ a, Ann A inds a → MaxA ltq d (emb a) →
    P a ∨ (∃ b ∈ SQ, b.neg ⊆ d.neg ∧ ∀ x ∈ b.pos, x ∈ d.pos.erase (emb a) ∨ eqL x) ∨
      (∃ e ∈ SG, MaxA lt e a ∧ e.pos.image emb ⊆ d.pos ∧ e.neg.image emb ⊆ d.neg ∧
        (∀ b ∈ e.neg, P b) ∧ ∀ b ∈ lits e, Ann A inds b)

/-- **`PushCut` from KM's r-Succ rule.**  If the receiver's model supports
its true announced ground atoms that occur in ground bodies (as its candidate
model does, `produced_suppG`) and makes no equality literal true, the r-Succ
closure gives `PushCut`. -/
theorem pushCut_of_rsucc {lt : α → α → Prop} {ltq : β → β → Prop} {eqL : β → Prop}
    {A : Ind → Prop} {inds : α → Finset Ind} {P : α → Prop} {emb : α → β}
    (hemb : Function.Injective emb)
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hrs : RSuccPushCl lt ltq eqL A inds P emb SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hsupp : ∀ c ∈ SG, ∀ a ∈ c.neg, Ann A inds a → J (emb a) → SuppA ltq SQ J (emb a))
    (hneq : ∀ x, eqL x → ¬ J x) :
    PushCut lt A inds P emb SG J := by
  intro c hc a ha hA hJa
  obtain ⟨d, hd, hmax, hdn, hdp⟩ := hsupp c hc a ha hA hJa
  rcases hrs d hd a hA hmax with hP | ⟨b, hb, hbn, hbp⟩ | ⟨e, he, hme, hep, hen, hPe, heA⟩
  · exact Or.inl hP
  · exfalso
    obtain ⟨x, hx, hJx⟩ := hJ b hb (fun y hy => hdn y (hbn hy))
    rcases hbp x hx with hx' | hx'
    · exact hdp x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1 hJx
    · exact hneq x hx' hJx
  · refine Or.inr ⟨e, he, hme, fun b hb => ⟨hPe b hb, hdn _ (hen (Finset.mem_image_of_mem _ hb))⟩,
      fun b hb hba hJb => hdp _ (hep (Finset.mem_image_of_mem _ hb))
        (fun h => hba (hemb h)) hJb, heA⟩

/-- **The root side from KM's r-Succ rule.**  `root_ground` with `PushOK`
replaced by the r-Succ closure, supports and no true equality literal. -/
theorem root_ground_rsucc [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {inds : α → Finset Ind} (hR2 : ∀ a b, lt a b → inds a ⊆ inds b)
    {ltq : β → β → Prop} {eqL : β → Prop}
    {A : Ind → Prop} {P : α → Prop} {emb : α → β} (hemb : Function.Injective emb)
    {SG : Finset (PClause α)} {SQ : Finset (PClause β)} {J : β → Prop}
    (hcl : JoinCl lt SG) (hdel : KMDeliver A inds P emb SG SQ)
    (hrs : RSuccPushCl lt ltq eqL A inds P emb SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hsupp : ∀ c ∈ SG, ∀ a ∈ c.neg, Ann A inds a → J (emb a) → SuppA ltq SQ J (emb a))
    (hneq : ∀ x, eqL x → ¬ J x) :
    ∃ G : α → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ J (emb a)) :=
  root_ground_cut lt hirr htrans hR2 hcl hdel (pushCut_of_rsucc hemb hrs hJ hsupp hneq) hJ

end Gen

variable {F Con Rol Ind : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

theorem embG_inj : Function.Injective (embG : Con × Ind → XA F Con Rol Ind) := by
  rintro ⟨B, o⟩ ⟨B', o'⟩ h
  simp only [embG, XA.g.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- **The root side in the extended language from KM's r-Succ rule.**
`root_groundX` with `PushOK` replaced by `RSuccPushCl`, supports of the query
model's true announced ground atoms, and no true equality literal. -/
theorem root_groundX_rsucc [Fintype Con] [Fintype Ind]
    (ltG : Con × Ind → Con × Ind → Prop) [DecidableRel ltG]
    (hirrG : ∀ a, ¬ ltG a a) (htransG : ∀ a b c, ltG a b → ltG b c → ltG a c)
    (hR2 : ∀ a b, ltG a b → a.2 = b.2)
    {ltq : XA F Con Rol Ind → XA F Con Rol Ind → Prop} {eqL : XA F Con Rol Ind → Prop}
    {A : Ind → Prop} {P : Con × Ind → Prop} {SG : Finset (PClause (Con × Ind))}
    {SQ : Finset (PClause (XA F Con Rol Ind))} {J : XA F Con Rol Ind → Prop}
    (hclG : JoinCl ltG SG) (hdel : KMDeliver A indsG P embG SG SQ)
    (hrs : RSuccPushCl ltG ltq eqL A indsG P embG SG SQ) (hJ : ∀ d ∈ SQ, d.sat J)
    (hsupp : ∀ c ∈ SG, ∀ a ∈ c.neg, Ann A indsG a → J (embG a) → SuppA ltq SQ J (embG a))
    (hneq : ∀ x, eqL x → ¬ J x) :
    ∃ G : Con × Ind → Prop, (∀ c ∈ SG, c.sat G) ∧
      ∀ B o, A o → (G (B, o) ↔ J (.g B o)) := by
  classical
  obtain ⟨G, hGS, hGJ⟩ := root_ground_rsucc ltG hirrG htransG
    (inds := indsG) (fun a b h => by simp [indsG, hR2 a b h]) embG_inj hclG hdel hrs hJ hsupp
    hneq
  exact ⟨G, hGS, fun B o hA => hGJ (B, o) (fun o' ho' => by
    simp only [indsG, Finset.mem_singleton] at ho'; exact ho' ▸ hA)⟩

end ContextCalculus.CBAlg.GroundPush
