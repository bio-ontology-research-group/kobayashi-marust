import ContextCalculus.CBAlg.Redirect

/-!
# Non-vacuity of `redirect_model`

The pattern of `SyncEq.nv_sync_not_derivable` (probe `sy6`) with an inverse
universal at the nominal:

* `A ⊑ ∃r.({o} ⊓ (B ⊔ C))` as `A(x) → r(x, f(x))`, `A(x) → {o}(f(x))`,
  `A(x) → B(f(x)) ∨ C(f(x))`;
* `{o} ⊑ ∀r⁻.D` as `{o}(x) ∧ r(z, x) → D(z)`;
* the ground model: `o ∈ {o}`, `o ∈ C`, not `B`.

One element `w` (an `A`), whose own valuation chooses `B(f(x))` (as the
context's candidate model does) but whose successor is redirected to `o`.
Every hypothesis of `redirect_model` holds; the model puts `w`'s
`r`-successor at `o`, which is in `C` and not in `B`, and `w` in `D` (the
inverse universal, `RealOK.inv`).  `SyncOK` fails for the same valuation.
-/

namespace ContextCalculus.CBAlg.NVRedirect

open ContextCalculus.CBAlg ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect

/-- Concept names: `0 = {o}`, `1 = B`, `2 = C`, `3 = A`, `4 = D`. -/
abbrev CN := Fin 5

abbrev OAn := OA Unit CN Unit
abbrev XAn := XA Unit CN Unit Unit

def c1 : OClause Unit CN Unit := ⟨[.cx 3], [.out () (.f ())]⟩
def c2 : OClause Unit CN Unit := ⟨[.cx 3], [.cn 0 (.f ())]⟩
def c3 : OClause Unit CN Unit := ⟨[.cx 3], [.cn 1 (.f ()), .cn 2 (.f ())]⟩
def c4 : OClause Unit CN Unit := ⟨[.cx 0, .inn () (.z 0)], [.cn 4 (.z 0)]⟩

def O : List (OClause Unit CN Unit) := [c1, c2, c3, c4]

/-- `w`'s valuation: `A`, `D`; the successor in `{o}`, `B`, an `r`-edge;
ground atoms `{o}(o)`, `C(o)`; the redirected edge `r(x, o)`. -/
def Lw : List XAn :=
  [.l (.cx 3), .l (.cx 4), .l (.cn 0 (.f ())), .l (.cn 1 (.f ())), .l (.out () (.f ())),
   .g 0 (), .g 2 (), .ro () ()]

/-- `o`'s valuation: its names and the ground atoms. -/
def Lo : List XAn := [.l (.cx 0), .l (.cx 2), .g 0 (), .g 2 ()]

/-- Elements: `true` is the individual `o`, `false` the element `w`. -/
def rN : Real Unit CN Unit Unit Bool where
  V e a := a ∈ (if e then Lo else Lw)
  ρ e _ := if e then none else some ()
  next _ _ := false
  ind _ := true
  gc B _ := B = 0 ∨ B = 2
  gr _ _ _ := False

theorem hasF_o : ¬ HasF (rN.V true) () := by
  rintro ⟨a, ha, hV⟩
  simp only [rN, if_true, Lo, List.mem_cons, List.mem_nil_iff, or_false] at hV
  rcases hV with h | h | h | h <;> cases h <;> simp [LA.isF] at ha

theorem okN : RealOK O (fun _ => (0 : CN)) rN where
  gnd e B o := by cases e <;> cases o <;> simp [rN, Lo, Lw]
  rootC o B := by simp [rN, Lo]
  rootRo o R o' := by simp [rN, Lo]
  rootRi o R o' := by simp [rN, Lo]
  indInj a b _ := rfl
  childNR e i o h := by cases e <;> simp [rN] at h ⊢
  ifc e i h hf := by
    cases e
    · simp [rN] at h
    · cases i; exact absurd hf hasF_o
  nomExact o o' := by simp [rN]
  nonRoot e he o := by
    cases e
    · simp [rN, Lw]
    · exact absurd rfl (he ())
  loc e oc hoc σ hb := by
    simp only [O, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    cases e
    · rcases hoc with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_singleton_self _, by simp [rN, Lw, instX, SyncEq.rwA]⟩
      · exact ⟨_, List.mem_singleton_self _, by simp [rN, Lw, instX, SyncEq.rwA]⟩
      · exact ⟨.cn 2 (.f ()), by simp [c3], by simp [rN, Lw, instX, SyncEq.rwA]⟩
      · have := hb (.cx 0) (by simp [c4]); simp [rN, Lw, instX] at this
    · rcases hoc with rfl | rfl | rfl | rfl
      all_goals try (have := hb (.cx 3) (by simp [c1, c2, c3]); simp [rN, Lo, instX] at this)
      have := hb (.inn () (.z 0)) (by simp [c4])
      simp only [instX] at this
      generalize σ 0 = t at this
      rcases t with _ | i | o <;> simp [rN, Lo, SyncEq.rwA] at this
  inv e oc hoc o hb := by
    simp only [O, List.mem_cons, List.mem_nil_iff, or_false] at hoc
    cases o
    cases e
    · rcases hoc with rfl | rfl | rfl | rfl
      all_goals try (have := hb (.cx 3) (by simp [c1, c2, c3]); simp [rN, Lw, invX] at this)
      exact ⟨_, List.mem_singleton_self _, by simp [rN, Lw, invX]⟩
    · rcases hoc with rfl | rfl | rfl | rfl
      all_goals try (have := hb (.cx 3) (by simp [c1, c2, c3]); simp [rN, Lo, invX] at this)
      have := hb (.inn () (.z 0)) (by simp [c4]); simp [rN, Lo, invX] at this

theorem shapeN : ∀ oc ∈ O, RShape oc := by
  intro oc hoc
  simp only [O, List.mem_cons, List.mem_nil_iff, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  all_goals refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | (intro a ha; simp [c1, c2, c3, c4] at ha; rcases ha with rfl | rfl <;> rfl)
    | (intro a ha; simp [c1, c2, c3, c4] at ha; subst ha; rfl)
    | (intro a ha j hj; simp [c1, c2, c3, c4] at ha
       rcases ha with rfl | rfl | rfl <;> simp [OA.term?] at hj
       all_goals first | exact hj.symm | exact ⟨.inn () (.z 0), by simp [c4], hj ▸ rfl⟩)
    | (intro a ha b hb ga gb; simp [c1, c2, c3, c4] at ha hb
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [OA.guards])
    | (rintro ⟨g, hg, hg0⟩; simp [c1, c2, c3] at hg; subst hg; exact hg0.elim)
    | (intro _ a ha; simp [c4] at ha; subst ha; rfl)

/-- **Non-vacuity.**  `redirect_model` applies; `w`'s `r`-successor is `o`,
which is in `C` and not in `B`; `w` is in `D` by the inverse universal at `o`;
`w`'s own valuation chose `B` at the successor (so `SyncOK.ctx` fails for
it). -/
theorem nv_redirect_model :
    Model rN.interp O ∧ (∀ o e, rN.interp.conc 0 e ↔ e = rN.ind o) ∧
      rN.interp.fn () false = rN.ind () ∧ rN.interp.role () false (rN.ind ()) ∧
      rN.interp.conc 2 (rN.ind ()) ∧ ¬ rN.interp.conc 1 (rN.ind ()) ∧
      rN.interp.conc 4 false ∧ rN.V false (.l (.cn 1 (.f ()))) := by
  obtain ⟨hm, hn, -, -⟩ := redirect_model shapeN okN
  refine ⟨hm, fun o e => hn o e, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inl ⟨(), rfl, by simp [rN, Lw]⟩))
  all_goals simp [Real.interp, rN, Lo, Lw]

end ContextCalculus.CBAlg.NVRedirect
