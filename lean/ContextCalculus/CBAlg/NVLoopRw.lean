import ContextCalculus.CBAlg.LoopRw

/-!
# Non-vacuity of `LoopRw`

A successor `f(x)` merged into the predecessor (`f(x) ≈ y`) with a loop
`R(f(x), f(x))` and a second role atom `S(f(x), x)`: the clause
`→ R(f, f) ∨ S(f, x)` (`kc`). KM's order puts `R(f, f)` on top; the first
rewrite gives `R(y, f) ∨ S(f, x)` (`kc1`), where `S(f, x)` is now maximal
(`(y, f) < (f, x)` lexicographically), so KM rewrites it next (`kc2`:
`R(y, f) ∨ S(y, x)`) and only then completes the loop (`kc3`:
`R(y, y) ∨ S(y, x)`). The five clauses are closed under KM's one-position
Eq (`nv_closed`), every hypothesis of `km_supRF` holds, and the renamed
state subsumes the full rewrite (`nv_supRF`) but **not** the one-atom
rewrite `EqPred.supR` of the loop concept (`nv_not_supR`): the renamed
state is not closed in the sense `EqPred.Closed` had before this session.
-/

namespace ContextCalculus.CBAlg.NVLoopRw

open ContextCalculus.PropRes ContextCalculus.CBAlg HyperSelfRun LoopRw

abbrev E := HyperSelfRun.EA Unit Unit (Fin 2)

def fT : EqGlobal.LT Unit := some (.f ())
def yT : EqGlobal.LT Unit := some .y
def xT : EqGlobal.LT Unit := none

def tk : EqGlobal.LT Unit → ℕ := EqGlobal.trk (fun _ => 0)
def rr : Fin 2 → ℕ := Fin.val

def kc0 : KC Unit Unit (Fin 2) := ⟨∅, {(true, .e fT yT)}⟩
def kc : KC Unit Unit (Fin 2) := ⟨∅, {(true, .r 0 fT fT), (true, .r 1 fT xT)}⟩
def kc1 : KC Unit Unit (Fin 2) := ⟨∅, {(true, .r 0 yT fT), (true, .r 1 fT xT)}⟩
def kc2 : KC Unit Unit (Fin 2) := ⟨∅, {(true, .r 0 yT fT), (true, .r 1 yT xT)}⟩
def kc3 : KC Unit Unit (Fin 2) := ⟨∅, {(true, .r 0 yT yT), (true, .r 1 yT xT)}⟩

def kS : Finset (KC Unit Unit (Fin 2)) := {kc0, kc, kc1, kc2, kc3}

theorem tk_inj : Function.Injective tk := EqGlobal.trk_inj (fun _ _ _ => rfl)
theorem rr_inj : Function.Injective rr := Fin.val_injective

theorem nv_closed : EqClosed tk rr kS := by
  intro c₀ hc₀ c hc l r p p' hM₀ hM hP hmt hrw
  have h0 := hM₀.1
  simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc₀ hc
  rcases hc₀ with rfl | rfl | rfl | rfl | rfl <;>
    simp [kc0, kc, kc1, kc2, kc3] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have h1 := hM.1
  have h2 := hM.2
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [kc0, kc, kc1, kc2, kc3, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      true_and] at h1 h2 <;>
    rcases h1 with rfl | rfl <;>
    simp [isP, mt, tk, EqGlobal.trk, fT, yT, xT] at hP hmt <;>
    simp [EA.rw, fT, yT, xT] at hrw <;> subst hrw
  · exact ⟨kc1, by simp [kS], by simp [eqC, kc1, kc, kc0], by decide⟩
  · exfalso
    exact h2 _ (Or.inl rfl) (by decide) (by simp [kle, predLe, isBot, tk, EqGlobal.trk, fT, xT])
  · exfalso
    exact h2 _ (Or.inr rfl) (by decide) (by simp [kle, predLe, isBot, tk, EqGlobal.trk, fT, yT, xT])
  · exact ⟨kc2, by simp [kS], by simp [eqC, kc2, kc1, kc0], by decide⟩
  · exact ⟨kc3, by simp [kS], by simp [eqC, kc3, kc2, kc0], by decide⟩

theorem nv_kmax0 : KMax tk rr kc0.head (true, .e fT yT) :=
  ⟨by simp [kc0], fun k hk hne => by simp [kc0] at hk; exact absurd hk hne⟩

theorem nv_hyps :
    (∀ c ∈ kS, ∀ k ∈ c.head, isP k.2 = true → k.1 = true) ∧
    (∀ c ∈ kS, ∀ k ∈ c.head, ∀ s t, k.2 = .e s t → tk t < tk s) ∧
    (∀ k ∈ kc.head, Bnd tk fT k) ∧ AllRen kc0 ∧ AllRen kc := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc k hk _
    simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [kc0, kc, kc1, kc2, kc3] at hk <;> rcases hk with rfl | rfl <;> rfl
  · intro c hc k hk s t hst
    simp only [kS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [kc0, kc, kc1, kc2, kc3] at hk <;> (try rcases hk with rfl | rfl) <;>
      simp at hst
    obtain ⟨rfl, rfl⟩ := hst
    decide
  · intro k hk u hu
    simp [kc] at hk
    rcases hk with rfl | rfl <;> simp [tms] at hu <;> rcases hu with rfl | rfl <;> decide
  · exact ⟨by simp [kc0], by intro k hk; simp [kc0] at hk; subst hk; simp [ren]⟩
  · refine ⟨by simp [kc], ?_⟩
    intro k hk; simp [kc] at hk; rcases hk with rfl | rfl <;> simp [ren, fT, xT]

/-- `km_supRF` applies: the renamed state subsumes the full rewrite. -/
theorem nv_supRF :
    EqPred.Subsumed (EqPred.supRF (renC kc0) (renC kc) fT yT) (renS kS) := by
  obtain ⟨hw, hor, hb, hR₀, hR⟩ := nv_hyps
  exact km_supRF tk_inj rr_inj hw hor nv_closed rfl (by simp [yT]) (by simp [kS]) (by simp [kS])
    nv_kmax0 hb hR₀ hR

/-- The one-atom rewrite of the loop concept is **not** subsumed. -/
theorem nv_not_supR :
    ¬ EqPred.Subsumed (EqPred.supR (renC kc0) (renC kc) fT yT (.c (.inr 0))) (renS kS) := by
  classical
  rintro ⟨d, hd, -, hdp⟩
  simp only [renS, Finset.mem_image, Finset.mem_filter, kS, Finset.mem_insert,
    Finset.mem_singleton] at hd
  obtain ⟨c, ⟨hc, hcR⟩, rfl⟩ := hd
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have := @hdp (.e fT yT) (by simp [renC, kc0, ren])
    simp [EqPred.supR, renC, kc0, kc, ren, fT, yT, xT] at this
  · have := @hdp (.p (.c (.inr 0)) fT) (by simp [renC, kc, ren])
    simp [EqPred.supR, renC, kc0, kc, ren, fT, yT, xT] at this
  · exact absurd (hcR.2 (true, .r 0 yT fT) (by simp [kc1])) (by simp [ren, yT, fT])
  · exact absurd (hcR.2 (true, .r 0 yT fT) (by simp [kc2])) (by simp [ren, yT, fT])
  · have := @hdp (.p (.i 1) yT) (by simp [renC, kc3, ren, yT, xT])
    simp [EqPred.supR, renC, kc0, kc, ren, fT, yT, xT] at this

end ContextCalculus.CBAlg.NVLoopRw
