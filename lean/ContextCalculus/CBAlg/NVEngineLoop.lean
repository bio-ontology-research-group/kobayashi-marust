import ContextCalculus.CBAlg.EngineLoop
import ContextCalculus.CBAlg.NVGroundReal

/-!
# Non-vacuity of the loop model (`EngineLoop.lean`)

* `nv_rsuccCl_lost`: a run of the ground context in which the r-Succ
  hypothesis `a → a` is added and later deleted because `→ a` subsumes it.
  At the end `RSuccCl` (membership) fails, `RSuccClS` holds by
  `rsuccClS_of_run`, and `inv_fullS` applies.
* `nv_cover_replaced`: a run in which the exchange cut skipped the push of
  `a = B(o)` because of the cover `C(o) → B(o)`, which the ground context
  later deletes for its strengthening `C(o) →`.  The scan-time cover is gone
  from the final state, yet `rsuccPushCl_of_run` gives `RSuccPushCl`: r-Pred
  delivered `C(o) →` to the receiver, where it blocks the push.
* `nv_posnom_readout`: the end-to-end model of `NVGroundReal` read out:
  `1 ⊑ {o}` is not entailed and the clauses are consistent.
-/

namespace ContextCalculus.CBAlg.NVEngineLoop

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundRoot
  ContextCalculus.CBAlg.GroundPush ContextCalculus.CBAlg.GroundHyper ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.EngineLoop

/-! ## The hypothesis subsumed -/

def ltN : Fin 2 → Fin 2 → Prop := fun _ _ => False
def hy : PClause (Fin 2) := ⟨{0}, {0}⟩
def g0 : PClause (Fin 2) := ⟨∅, {0}⟩
def w1 : PClause (Fin 2) := ⟨∅, {1}⟩

/-- The ground context over time: `a → a`, then `→ a` and `→ b`, then the
hypothesis deleted. -/
def SR : ℕ → Finset (PClause (Fin 2))
  | 0 => {hy}
  | 1 => {hy, g0}
  | 2 => {hy, g0, w1}
  | _ => {g0, w1}

/-- The sender (constant). -/
def SQ : ℕ → Finset (PClause (Fin 2)) := fun _ => {g0, w1}

theorem sr_steps : ∀ k, LoopStep (SR k) (SR (k + 1)) := by
  intro k
  match k with
  | 0 => exact Or.inr (Or.inl ⟨g0, by decide⟩)
  | 1 => exact Or.inr (Or.inl ⟨w1, by decide⟩)
  | 2 => exact Or.inr (Or.inr ⟨hy, by decide, g0, by decide, by decide, by decide, by decide,
      by decide⟩)
  | k + 3 => exact Or.inl rfl

theorem sq_steps : ∀ k, LoopStep (SQ k) (SQ (k + 1)) := fun _ => Or.inl rfl

def trigN : Fin 2 → Prop := fun a => a = 0

theorem rsuccS : RSuccClS ltN (fun _ => False) trigN (SQ 3) (SR 3) :=
  rsuccClS_of_run (mono_of_steps sq_steps) (mono_of_steps sr_steps) (fun c _ a ht _ =>
    ⟨0, by omega, Or.inr (by
      simp only [trigN] at ht; subst ht
      exact subX_refl (by decide))⟩)

theorem not_rsucc : ¬ RSuccCl ltN (fun _ => False) trigN (SQ 3) (SR 3) := by
  intro h
  have := h g0 (by decide) 0 rfl ⟨by decide, fun _ _ h => h⟩ (by
    rintro ⟨d, hd, hdn, hdp⟩
    simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact absurd (hdp 0 (by decide)) (by simp [g0])
    · exact absurd (hdp 1 (by decide)) (by simp [g0]))
  revert this; decide

theorem hyperN : HyperFull ltN (SR 3) {0} {1} := by
  intro prem hp
  obtain ⟨hm, hmax⟩ := hp 0 (by simp)
  have h0 : prem 0 = g0 := by
    simp only [SR, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact absurd (h ▸ hmax.1) (by simp [w1])
  refine ⟨w1, by decide, fun x hx => by simp [w1] at hx, fun x hx => ?_⟩
  simp only [w1, Finset.mem_singleton] at hx; subst hx
  simp [resA]

theorem rpredN : RPredCl (fun _ => False) ltN (fun _ => False) (SQ 3) (SR 3) := by
  intro d hd prem _
  refine ⟨d, by simpa [SQ, SR] using hd, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [SR, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [g0, w1] at hx
  · simp only [resA, Finset.mem_union]; exact Or.inr hx

theorem goodN : GoodG (fun _ => False) ltN (SQ 3) (fun _ => True) := by
  refine ⟨fun c _ _ => ?_, fun a _ _ => ?_⟩
  · simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at *
    rename_i hc
    rcases hc with rfl | rfl
    · exact ⟨0, by simp [g0], trivial⟩
    · exact ⟨1, by simp [w1], trivial⟩
  · refine ⟨if a = 0 then g0 else w1, ?_, ⟨?_, fun _ _ h => h⟩, fun _ _ => trivial,
      fun b hb hne => ?_⟩
    · split <;> decide
    · split <;> rename_i h
      · simp [g0, h]
      · simp [w1]; omega
    · split at hb <;> rename_i h
      · simp [g0] at hb; exact absurd (hb.trans h.symm) hne
      · simp [w1] at hb; exact absurd (by omega) hne

/-- **Non-vacuity**: the hypothesis `a → a` was deleted by subsumption,
`RSuccCl` fails at the end, and `inv_fullS` applies. -/
theorem nv_rsuccCl_lost :
    ¬ RSuccCl ltN (fun _ => False) trigN (SQ 3) (SR 3) ∧
      RSuccClS ltN (fun _ => False) trigN (SQ 3) (SR 3) ∧
      ∃ a ∈ ({1} : Finset (Fin 2)), (fun _ => True) a :=
  ⟨not_rsucc, rsuccS, inv_fullS (free := fun _ => False) (lt := ltN) (ltr := ltN)
    (fun _ h => h) (fun a ha _ => by simpa [trigN] using ha) rsuccS hyperN rpredN goodN
    (fun _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ => trivial)⟩

/-! ## The cover replaced by a strengthening -/

/-- Atoms: `0 = B(o)`, `1 = C(o)`. -/
def eC : PClause (Fin 2) := ⟨{1}, {0}⟩   -- `C(o) → B(o)`, the cover
def hC : PClause (Fin 2) := ⟨{1}, {1}⟩   -- the pushed hypothesis `C(o)`
def eS : PClause (Fin 2) := ⟨{1}, ∅⟩     -- `C(o) →`, its strengthening
def dR : PClause (Fin 2) := ⟨{1}, {0}⟩   -- the receiver's `C(o) → B(o)`

def SG : ℕ → Finset (PClause (Fin 2))
  | 0 => {eC, hC}
  | 1 => {eC, hC, eS}
  | _ => {hC, eS}

def SQr : ℕ → Finset (PClause (Fin 2))
  | 0 => {dR}
  | 1 => {dR}
  | _ => {dR, eS}

theorem sg_steps : ∀ k, LoopStep (SG k) (SG (k + 1)) := by
  intro k
  match k with
  | 0 => exact Or.inr (Or.inl ⟨eS, by decide⟩)
  | 1 => exact Or.inr (Or.inr ⟨eC, by decide, eS, by decide, by decide, by decide, by decide,
      by decide⟩)
  | k + 2 => exact Or.inl rfl

theorem sqr_steps : ∀ k, LoopStep (SQr k) (SQr (k + 1)) := by
  intro k
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl ⟨eS, by decide⟩)
  | k + 2 => exact Or.inl rfl

def PP : ℕ → Fin 2 → Prop := fun _ a => a = 1

theorem delN : KMDeliver (fun _ : Unit => True) (fun _ => ∅) (PP 2) id (SG 2) (SQr 2) := by
  intro c hc _ _
  refine ⟨eS, by decide, ?_⟩
  simp only [SG, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp [Strengthens, mapC, eS, hC]

/-- **Non-vacuity**: the scan-time cover `C(o) → B(o)` is not in the final
ground context, and the final state meets KM's r-Succ closure. -/
theorem nv_cover_replaced :
    eC ∉ SG 2 ∧
      RSuccPushCl ltN ltN (fun _ => False) (fun _ : Unit => True) (fun _ => ∅) (PP 2) id
        (SG 2) (SQr 2) :=
  ⟨by decide, rsuccPushCl_of_run (P := PP) (fun _ _ h => h) (mono_of_steps sg_steps)
    (mono_of_steps sqr_steps) (fun _ _ _ h => h) delN (by
      intro d hd a _ hmax
      simp only [SQr, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · have ha : a = 0 := by simpa [dR] using hmax.1
        subst ha
        refine ⟨0, by omega, Or.inr (Or.inr ⟨eC, by decide, ⟨by decide, fun _ _ h => h⟩,
          by simp [eC, dR], by simp [eC, dR], fun b hb => ?_, fun _ _ _ h => by simp at h⟩)⟩
        simpa [eC, PP] using hb
      · exact absurd hmax.1 (by simp [eS]))⟩

/-! ## The readout -/

/-- **Non-vacuity of `posnom_readout`** on the instance of
`NVGroundReal.nv_posnom_model`: the query element (concept `1`) does not make
the nominal concept `0` true, so `1 ⊑ 0` is not entailed. -/
theorem nv_posnom_readout :
    ¬ EntailsNom NVGroundReal.O (fun _ : Unit => (0 : Fin 3)) 1 0 ∧
      ConsistentNom NVGroundReal.O (fun _ : Unit => (0 : Fin 3)) :=
  posnom_readout (r := NVGroundReal.r) (VB := NVGroundReal.VB) (fun _ _ => Iff.rfl)
    NVGroundReal.nv_posnom_model (by simp [NVGroundReal.VB])

end ContextCalculus.CBAlg.NVEngineLoop
