import ContextCalculus.CBAlg.GroundHyper

/-!
# Non-vacuity of full Hyper in the ground context (`GroundHyper`)

Atoms `0 = B(o)`, `1 = C(o)` (ground), `2 = D(x)`; the inverse instance
`B(o) → D(x)`.  Nobody pushed `B(o)`, so the ground context has no
hypothesis `B(o) → B(o)`; it holds the ground clause `C(o) → B(o)` and the
Hyper conclusion `C(o) → D(x)` (premise `C(o) → B(o)`, a ground premise with
a body).  The element holds both by r-Pred (ground body atoms copied).

* `nv_inv_full`: every hypothesis of `inv_full` holds and it gives `D(x)`.
* `nv_not_hyperCl`: the old condition `HyperCl` (ground body atoms kept,
  i.e. `B(o) → D(x)` in the ground context) fails on this state, so
  `GroundRules.inv_of_rules` does not apply.
-/

namespace ContextCalculus.CBAlg.NVGroundHyper

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk ContextCalculus.CBAlg.GroundHyper
  ContextCalculus.CBAlg.Redirect

def free : Fin 3 → Prop := fun a => a ≠ 2
instance : DecidablePred free := fun a => inferInstanceAs (Decidable (a ≠ 2))

def ltN : Fin 3 → Fin 3 → Prop := fun a b => a < b

def e1 : PClause (Fin 3) := ⟨{1}, {0}⟩
def d1 : PClause (Fin 3) := ⟨{1}, {2}⟩

def Sr : Finset (PClause (Fin 3)) := {e1, d1}
def S : Finset (PClause (Fin 3)) := {e1, d1}

def V : Fin 3 → Prop := fun _ => True

theorem hyperFull : HyperFull ltN Sr {0} {2} := by
  intro prem hp
  obtain ⟨hm, hmax⟩ := hp 0 (by simp)
  have h0 : prem 0 = e1 := by
    simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact absurd (h ▸ hmax.1) (by simp [d1])
  refine ⟨d1, by simp [Sr], ?_, ?_⟩
  · intro x hx; simp only [d1, Finset.mem_singleton] at hx; subst hx
    simp [resA, h0, e1]
  · intro x hx; simp only [d1, Finset.mem_singleton] at hx; subst hx
    simp [resA]

theorem rpred : RPredCl free ltN (fun _ => False) S Sr := by
  intro d hd prem _
  refine ⟨d, by simpa [S, Sr] using hd, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [resA, Finset.mem_union, Finset.mem_filter]
    refine Or.inl ⟨hx, ?_⟩
    simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp_all [e1, d1, free]
  · simp only [resA, Finset.mem_union]; exact Or.inr hx

theorem good : GoodG free ltN S V := by
  refine ⟨fun c _ _ => ?_, fun a _ hf => ?_⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at *
    rename_i hc
    rcases hc with rfl | rfl
    · exact ⟨0, by simp [e1], trivial⟩
    · exact ⟨2, by simp [d1], trivial⟩
  · have ha : a = 2 := by simpa [free] using hf
    subst ha
    exact ⟨d1, by simp [S], ⟨by simp [d1], fun b hb => by
      simp [d1] at hb; subst hb; exact lt_irrefl _⟩, fun _ _ => trivial,
      fun b hb hne => absurd (by simpa [d1] using hb) hne⟩

theorem nv_inv_full : ∃ a ∈ ({2} : Finset (Fin 3)), V a :=
  inv_full (free := free) (lt := ltN) (ltr := ltN) (fun a h => lt_irrefl a h)
    (eqA := fun _ => False) (trig := fun _ => False)
    (fun a ha hf => by simp at ha; subst ha; exact absurd (by decide) hf)
    (fun _ _ _ h => h.elim) hyperFull rpred good (fun _ h _ => h)
    (fun a ha _ _ => by
      simp at ha; subst ha
      exact ⟨e1, by simp [Sr], ⟨by simp [e1], fun b hb => by
        simp [e1] at hb; subst hb; exact lt_irrefl _⟩,
        fun b hb => by
          simp only [mem_lits, e1, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> decide,
        fun _ _ => trivial, fun b hb hne => absurd (by simpa [e1] using hb) hne⟩)
    (fun _ _ => trivial)

theorem nv_not_hyperCl : ¬ HyperCl free ltN Sr {0} {2} := by
  intro h
  obtain ⟨d, hd, hdn, -⟩ := h (fun _ => PClause.bot) (fun a ha hf => by
    simp at ha; subst ha; exact absurd (by decide) hf)
  have h1 : (1 : Fin 3) ∈ d.neg := by
    simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [e1, d1]
  have := hdn h1
  simp [resA, free] at this

end ContextCalculus.CBAlg.NVGroundHyper
