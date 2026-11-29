import ContextCalculus.CBAlg.PredK

/-!
# `ProvSupp` from KM's r-Pred: an induction over the bodies of ground supports

Section 4.37 of docs/CB-ALGORITHM-PROOF.md left `ProvSupp` (every true
ground atom that the receiver provides has a support there) as an obligation,
with `provSupp_of_deliv` deriving it from delivered supports.  Here it is
derived from KM's r-Pred closure itself.

KM's r-Pred (engine.rs `apply_pred_payload` on payloads from the ground
context) resolves every body atom of a ground clause that the receiver
provides against the receiver's providers and copies the others.  Take a true
provided ground atom `a` and a ground support `e` of `a` in the ground
context whose body atoms lie below `a` in a rank (`GSuppR`, which the ground
model construction gives for every atom it produces, `gsuppR_of_produced`).
Every provided body atom `b` of `e` has a support in the receiver by
induction on the rank; resolving `e` against those supports gives, up to
subsumption, a clause of the receiver whose body is true and whose only true
head atom is `a`.  `a` is maximal there under KM's order on ground atoms
(calc.rs: term-major with `x < individuals < Skolem terms`, R2 removes the
comparisons among ground atoms), which the two order conditions `hG1`,
`hG2` state.

* **`provSupp_of_rpred`**: `ProvSupp` from `RPredCl (FreeK …)`, the order
  conditions and, for every true provided ground atom, either a support in
  the receiver (the receiver's own atoms: the query context's announced
  atoms, `hsuppQ` of `root_ground_gsupp`) or a rank-decreasing ground
  support.
* **`gsuppR_of_produced`**: the atoms the ground model produces have
  rank-decreasing ground supports.
* **`provSupp_of_rpred_produced`**: the two together, for a receiver whose
  true ground atoms are either supported by itself or produced in the ground
  model.
-/

namespace ContextCalculus.CBAlg.ProvSuppK

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.PredK
  ContextCalculus.CBAlg.GroundAgree

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-- A ground support of `a` in the ground context whose body atoms have
smaller rank than `a`. -/
def GSuppR (isG : α → Prop) (rk : α → ℕ) (Sr : Finset (PClause α)) (V : α → Prop) (a : α) :
    Prop :=
  ∃ e ∈ Sr, a ∈ e.pos ∧ (∀ b ∈ lits e, isG b) ∧ (∀ b ∈ e.neg, V b ∧ rk b < rk a) ∧
    ∀ b ∈ e.pos, b ≠ a → ¬ V b

/-- **`ProvSupp` from KM's r-Pred**, by induction on the rank of the ground
supports' body atoms. -/
theorem provSupp_of_rpred {isG : α → Prop} {lt : α → α → Prop} {eqA : α → Prop}
    {S Sr : Finset (PClause α)} {V : α → Prop} (rk : α → ℕ)
    (hsat : ∀ c ∈ S, c.sat V) (hneq : ∀ b, eqA b → ¬ V b)
    (hG1 : ∀ a b, isG a → isG b → ¬ lt a b)
    (hG2 : ∀ a b c, isG a → isG b → lt a c → lt b c)
    (hrp : RPredCl (FreeK isG lt S) lt eqA S Sr)
    (hgs : ∀ a, isG a → V a → (∃ d ∈ S, MaxA lt d a) →
      SuppA lt S V a ∨ GSuppR isG rk Sr V a) :
    ProvSupp isG lt S V := by
  classical
  suffices h : ∀ n a, rk a = n → isG a → V a → (∃ d ∈ S, MaxA lt d a) → SuppA lt S V a from
    fun a hg hV hp => h _ a rfl hg hV hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hrk hga hVa hpr
    rcases hgs a hga hVa hpr with hs | ⟨e, he, hae, hge, hen, hep⟩
    · exact hs
    -- supports of the provided body atoms, by induction
    have hsb : ∀ b ∈ e.neg, ¬ FreeK isG lt S b → SuppA lt S V b := fun b hb hf =>
      ih (rk b) (hrk ▸ (hen b hb).2) b rfl (hge b (mem_lits.2 (Or.inl hb))) (hen b hb).1
        (not_freeK (hge b (mem_lits.2 (Or.inl hb))) hf)
    let prem : α → PClause α := fun b =>
      if h : b ∈ e.neg ∧ ¬ FreeK isG lt S b then Classical.choose (hsb b h.1 h.2) else PClause.bot
    have hprem : ∀ b ∈ e.neg, ¬ FreeK isG lt S b → prem b ∈ S ∧ MaxA lt (prem b) b ∧
        (∀ x ∈ (prem b).neg, V x) ∧ ∀ x ∈ (prem b).pos, x ≠ b → ¬ V x := by
      intro b h1 h2
      have := Classical.choose_spec (hsb b h1 h2)
      simp only [prem, dif_pos (And.intro h1 h2)]
      exact this
    obtain ⟨k, hk, hkn, hkp⟩ := hrp e he prem (fun b hb hf => by
      obtain ⟨p1, p2, p3, p4⟩ := hprem b hb hf
      exact ⟨p1, p2, star_of_supp hsat hneq p3 p4⟩)
    have hkneg : ∀ x ∈ k.neg, V x := by
      intro x hx
      rcases mem_resA_neg (hkn hx) with ⟨hx', -⟩ | ⟨b, hb, hf, hxb⟩
      · exact (hen x hx').1
      · exact (hprem b hb hf).2.2.1 x hxb
    have hkpos : ∀ x ∈ k.pos, x ≠ a → ¬ V x := by
      intro x hx hxa hVx
      rcases mem_resA_pos (hkp hx) with ⟨b, hb, hf, hxb⟩ | hxe
      · exact (hprem b hb hf).2.2.2 x (Finset.mem_erase.1 hxb).2 (Finset.mem_erase.1 hxb).1 hVx
      · exact hep x hxe hxa hVx
    obtain ⟨z, hz, hVz⟩ := hsat k hk hkneg
    have hza : z = a := by
      by_contra hne; exact hkpos z hz hne hVz
    subst hza
    refine ⟨k, hk, ⟨hz, fun y hy hlt => ?_⟩, hkneg, hkpos⟩
    rcases mem_resA_pos (hkp hy) with ⟨b, hb, hf, hyb⟩ | hye
    · exact (hprem b hb hf).2.1.2 y (Finset.mem_erase.1 hyb).2
        (hG2 z b y hga (hge b (mem_lits.2 (Or.inl hb))) hlt)
    · exact hG1 z y hga (hge y (mem_lits.2 (Or.inr hye))) hlt

/-- **The atoms the ground model produces have rank-decreasing ground
supports** (the productive clause of the candidate model). -/
theorem gsuppR_of_produced {isG : α → Prop} (rk : α → ℕ) (Sr : Finset (PClause α))
    (Ifc β : α → Prop) (hgr : ∀ c ∈ Sr, ∀ b ∈ lits c, isG b) {a : α} (hIa : ¬ Ifc a)
    (ha : ItrueOver rk Sr Ifc β a) : GSuppR isG rk Sr (ItrueOver rk Sr Ifc β) a := by
  rw [ItrueOver_def rk Sr Ifc β a] at ha
  rcases ha with ⟨h, _⟩ | ⟨_, c, hc, hsm, hneg, hpos⟩
  · exact absurd h hIa
  refine ⟨c, hc, hsm.1, hgr c hc, fun b hb => ⟨hneg b hb, ?_⟩, hpos⟩
  exact hsm.2.2 b (mem_lits.2 (Or.inl hb)) (by rintro rfl; exact hsm.2.1 hb)

/-- **`ProvSupp` for a receiver reading the ground model**: the receiver's
true ground atoms are those of the ground model `ItrueOver rk Sr Ifc β`; the
interface atoms of the ground model (the receiver's announced atoms) that are
true and provided have a support in the receiver; the others are produced. -/
theorem provSupp_of_rpred_produced {isG : α → Prop} {lt : α → α → Prop} {eqA : α → Prop}
    {S Sr : Finset (PClause α)} {V : α → Prop} (rk : α → ℕ) (Ifc β : α → Prop)
    (hsat : ∀ c ∈ S, c.sat V) (hneq : ∀ b, eqA b → ¬ V b)
    (hG1 : ∀ a b, isG a → isG b → ¬ lt a b)
    (hG2 : ∀ a b c, isG a → isG b → lt a c → lt b c)
    (hrp : RPredCl (FreeK isG lt S) lt eqA S Sr)
    (hgr : ∀ c ∈ Sr, ∀ b ∈ lits c, isG b)
    (hVG : ∀ a, isG a → (V a ↔ ItrueOver rk Sr Ifc β a))
    (hown : ∀ a, isG a → Ifc a → V a → (∃ d ∈ S, MaxA lt d a) → SuppA lt S V a) :
    ProvSupp isG lt S V := by
  refine provSupp_of_rpred rk hsat hneq hG1 hG2 hrp (fun a hga hVa hpr => ?_)
  by_cases hI : Ifc a
  · exact Or.inl (hown a hga hI hVa hpr)
  · obtain ⟨e, he, hae, hge, hen, hep⟩ :=
      gsuppR_of_produced (isG := isG) rk Sr Ifc β hgr hI ((hVG a hga).1 hVa)
    refine Or.inr ⟨e, he, hae, hge, fun b hb => ⟨(hVG b (hge b (mem_lits.2 (Or.inl hb)))).2
      (hen b hb).1, (hen b hb).2⟩, fun b hb hba hVb => hep b hb hba ?_⟩
    exact (hVG b (hge b (mem_lits.2 (Or.inr hb)))).1 hVb

end ContextCalculus.CBAlg.ProvSuppK
