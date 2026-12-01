import ContextCalculus.CBAlg.Fair

/-!
# Non-vacuity of `Fair`

One context, the instance `a → b` (`0 → 1`).  Step 0 works off `→ a`; the
given-clause step resolves it with the instance and puts `→ b` on `todo`
(`S 1`); step 1 works off `→ b`.  The obligation holds (`fair_run`) and
`hyperCl_of_fair` gives Hyper closure of the quiescent worked-off set
(`nv_hyperCl_of_fair`).  `nv_unfair`: a loop that works off `→ a` without
performing the inference reaches a quiescent state that is not closed, so the
obligation is what closure rests on.
-/

namespace ContextCalculus.CBAlg.NVFair

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.Redirect
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.Fair

abbrev ca : PClause (Fin 2) := ⟨∅, {0}⟩
abbrev cb : PClause (Fin 2) := ⟨∅, {1}⟩

def W : ℕ → Finset (PClause (Fin 2))
  | 0 => ∅
  | 1 => {ca}
  | _ => {ca, cb}

def S : ℕ → Finset (PClause (Fin 2))
  | 0 => ∅
  | _ => {ca, cb}

def ltN : Fin 2 → Fin 2 → Prop := fun _ _ => False

theorem mono_S : Mono S := by
  intro i j hij c hc
  rcases i with _ | i
  · simp [S] at hc
  · rcases j with _ | j
    · omega
    · exact subX_refl (by simpa [S] using hc)

theorem resA_ca (prem : Fin 2 → PClause (Fin 2)) (h : prem 0 = ca) :
    SubX' (resA (fun _ => False) {0} {1} prem) {ca, cb} :=
  ⟨cb, by simp, by simp, by simp [resA, h]⟩

theorem fair_run : FiresOnActivation (actW W) (tokH (fun _ => False) {0})
    (fun prem => ∀ a ∈ ({0} : Finset (Fin 2)), ¬ False → MaxA ltN (prem a) a)
    (fun k prem => SubX' (resA (fun _ => False) {0} {1} prem) (S (k + 1))) := by
  intro k prem hap hall _
  have h0 : prem 0 ∈ W (k + 1) := hall (some (prem 0)) (by simp [tokH])
  have hm := (hap 0 (by simp) not_false).1
  have hpa : prem 0 = ca := by
    rcases k with _ | k
    · simpa [W] using h0
    · simp only [W, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h
      · exact h
      · rw [h] at hm; simp at hm
  simpa [S] using resA_ca prem hpa

/-- **Non-vacuity of `hyperCl_of_fair`.** -/
theorem nv_hyperCl_of_fair : HyperCl (fun _ => False) ltN (W 2) {0} {1} :=
  hyperCl_of_fair (fun _ => False) ltN {0} {1} (W := W) (S := S) rfl mono_S fair_run
    (by norm_num) rfl

/-- **The obligation is needed**: worked off `→ a`, never resolved. -/
theorem nv_unfair : ¬ HyperCl (fun _ => False) ltN ({ca} : Finset (PClause (Fin 2))) {0} {1} := by
  intro h
  obtain ⟨d, hd, -, hp⟩ := h (fun _ => ca) (by
    intro a ha _
    simp only [Finset.mem_singleton] at ha; subst ha
    exact ⟨by simp, by simp [MaxA, ltN]⟩)
  simp only [Finset.mem_singleton] at hd; subst hd
  have : (0 : Fin 2) ∈ (resA (fun _ => False) {0} {1} (fun _ => ca)).pos := hp (by simp)
  simp [resA] at this

end ContextCalculus.CBAlg.NVFair
