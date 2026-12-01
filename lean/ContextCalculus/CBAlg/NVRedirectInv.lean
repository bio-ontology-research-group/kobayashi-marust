import ContextCalculus.CBAlg.RedirectInv
import ContextCalculus.CBAlg.NVRedirect

/-!
# Non-vacuity of `inv_of_closed`

The element `w` of `NVRedirect` with extended clauses: units for its true
local atoms and for `r(x, o)`, the r-Pred image `{o}(o) → D(x)` of the
inverse universal `{o} ⊑ ∀r⁻.D`, and `A(o) → ⊥` (the ground model has no
`A(o)`).  `InvCl`, satisfaction and supports hold, so `inv_of_closed`
derives `RealOK.inv` at `w` (which `NVRedirect.okN` proved by hand).
-/

namespace ContextCalculus.CBAlg.NVRedirectInv

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.NVRedirect

def unitX (a : NVRedirect.XAn) : PClause NVRedirect.XAn := ⟨∅, {a}⟩

def SEw : Finset (PClause NVRedirect.XAn) :=
  {unitX (.l (.cx 3)), unitX (.l (.cx 4)), unitX (.l (.cn 0 (.f ()))), unitX (.l (.cn 1 (.f ()))),
   unitX (.l (.out () (.f ()))), unitX (.ro () ()), ⟨{.g 3 ()}, ∅⟩, ⟨{.g 0 ()}, {.l (.cx 4)}⟩}

theorem invCl_w : InvCl O (fun _ _ => False) SEw := by
  intro oc hoc o prem _
  cases o
  simp only [O, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  rotate_left 3
  · exact ⟨⟨{.g 0 ()}, {.l (.cx 4)}⟩, by simp [SEw], by
      intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
      simp [resA, IsG, invX, c4], by
      intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
      simp [resA, invX, c4]⟩
  all_goals exact ⟨⟨{.g 3 ()}, ∅⟩, by simp [SEw], by
    intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp [resA, IsG, invX, c1, c2, c3], by simp⟩

theorem sat_w : ∀ c ∈ SEw, c.sat (rN.V false) := by
  intro c hc
  simp only [SEw, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro hb
  all_goals first
    | exact ⟨_, Finset.mem_singleton_self _, by simp [rN, Lw]⟩
    | (have := hb _ (Finset.mem_singleton_self _); simp [rN, Lw] at this)

theorem supp_w : ∀ a, rN.V false a → ¬ IsG a → SuppA (fun _ _ => False) SEw (rN.V false) a := by
  intro a ha hg
  refine ⟨unitX a, ?_, ⟨by simp [unitX], fun _ _ h => h⟩, by simp [unitX],
    fun b hb hne => absurd (by simpa [unitX] using hb) hne⟩
  simp [rN, Lw] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd trivial hg | simp [SEw, unitX]

/-- **Non-vacuity.**  `inv_of_closed` applies to `w`. -/
theorem nv_inv_closed :
    ∀ oc ∈ O, ∀ o : Unit, (∀ a ∈ oc.body, rN.V false (invX o a)) →
      ∃ a ∈ oc.head, rN.V false (invX o a) :=
  inv_of_closed invCl_w sat_w supp_w

end ContextCalculus.CBAlg.NVRedirectInv
