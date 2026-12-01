import ContextCalculus.CBAlg.GroundEqForest
import ContextCalculus.CBAlg.NVEqForest
import ContextCalculus.CBAlg.GroundProc
import ContextCalculus.CBAlg.EqProc

/-!
# Non-vacuity of `GroundEqForest`

The ontology `eO` of `NonVacuity` (`⊤ ⊑ ∃r` twice, the two successors
equal) with one individual `o` and `A(o)`.  KM's ground state: `r(o, f₀(o))`,
`r(o, f₁(o))`, `f₁(o) ≈ f₀(o)`, `A(o)` (after Eq, `r(o, f₁(o))` rewritten
to `r(o, f₀(o))`); the successor of every `(o, k)` is the context `true` of
`est` (hypotheses `r(y, x)`, `A(y)`).  KM's state is closed under Eq
(`kS3_closed`), of the right shape (`kS3_shape`), and closed under Succ,
the offer of `A(o)`, Pred and core facts with `est` (`kS3_forest`).
**`nv_ground_tree`**: in the merged model `f₁(o)` is merged into `f₀(o)`,
`f₀(o)` is irreducible, its start interface has `r(y, x)` and `A(y)`, and
every node of the tree below `f₀(o)` has the facts (`ground_tree_facts`).
-/

namespace ContextCalculus.CBAlg.GroundEqForest.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest NonVacuity.EqGlobalNV NonVacuity

abbrev T3 := GT EF (Fin 1)
abbrev Q3 := GP (Fin 1) (Fin 1) (Fin 1)

instance : Fintype Q3 :=
  Fintype.ofEquiv (Fin 1 ⊕ (Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) ⊕ Unit)
    { toFun := fun x => match x with
        | .inl B => .c B
        | .inr (.inl (R, o)) => .out R o
        | .inr (.inr (.inl (R, o))) => .inn R o
        | .inr (.inr (.inr _)) => .junk
      invFun := fun q => match q with
        | .c B => .inl B
        | .out R o => .inr (.inl (R, o))
        | .inn R o => .inr (.inr (.inl (R, o)))
        | .junk => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with B | ⟨R, o⟩ | ⟨R, o⟩ | u <;> rfl
      right_inv := fun q => by cases q <;> rfl }

def gtr3 : T3 → ℕ
  | .i _ => 0
  | .f k _ => 1 + k.val

def code3 : Q3 → ℕ
  | .c _ => 0
  | .out _ _ => 1
  | .inn _ _ => 2
  | .junk => 3

def glr3 : Bool × MA T3 Q3 → ℕ
  | (b, .e a c) => 20 * gtr3 a + (if b then 0 else 5) + gtr3 c
  | (_, .p q u) => 20 * gtr3 u + 10 + code3 q

theorem gS3_ord : EqPred.OrdOK gtr3 glr3 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try unfold flr)
  all_goals (try unfold glr3)
  all_goals decide +kernel

theorem glow3 : IndLow gtr3 := fun o k o' => by simp only [gtr3]; omega

abbrev KA3 := KA EF (Fin 1) (Fin 1) (Fin 1)

def f0 : T3 := .f 0 0
def f1 : T3 := .f 1 0

def xs3 : List KA3 := [.a (.r 0 (.i 0) f0), .a (.r 0 (.i 0) f1), .e f1 f0, .a (.c 0 (.i 0))]

def KS3 : Finset (KC EF (Fin 1) (Fin 1) (Fin 1)) :=
  (xs3.map (fun x => (⟨∅, {x}⟩ : KC _ _ _ _))).toFinset

theorem KS3_mem {c : KC EF (Fin 1) (Fin 1) (Fin 1)} : c ∈ KS3 ↔ ∃ x ∈ xs3, c = ⟨∅, {x}⟩ := by
  simp only [KS3, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem kS3_shape : KShape gtr3 KS3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := KS3_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h <;> cases h
    decide
  · intro c hc o t hx
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h | h <;> cases h
  · intro h
    obtain ⟨y, -, hy⟩ := KS3_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem unit_max3 {x y : KA3} {b : Bool}
    (h : IsMaxKC gtr3 glr3 (⟨∅, {x}⟩ : KC _ _ _ _) (b, y)) : b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

theorem kS3_closed : KClosedC gtr3 glr3 KS3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨x₀, hx₀, rfl⟩ := KS3_mem.1 h₀
    obtain ⟨x, hx, rfl⟩ := KS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max3 hM₀
    obtain ⟨-, h2⟩ := unit_max3 hM
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hx
    rcases hx₀ with h | h | h | h <;> cases h
    subst h2
    rcases hx with h | h | h | h <;> cases h
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨x, -, rfl⟩ := KS3_mem.1 h
    exact absurd (unit_max3 hM).1 (by simp)
  · intro c h s t t' hM ht' hne
    obtain ⟨x, hx, rfl⟩ := KS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max3 hM
    simp only [Finset.mem_singleton, KA.e.injEq] at ht'
    exact absurd ht'.2 hne
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨x₀, hx₀, rfl⟩ := KS3_mem.1 h₀
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 h
    obtain ⟨-, rfl⟩ := unit_max3 hM₀
    obtain ⟨-, hxy⟩ := unit_max3 hM
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hx₀ hy
    rcases hx₀ with h | h | h | h <;> cases h
    cases hxy
    rcases hy with h | h | h | h <;> cases h
    · simp [OnS, f0, f1] at hon
    · refine ⟨⟨∅, {.a (.r 0 (.i 0) f0)}⟩, KS3_mem.2 ⟨_, by simp [xs3], rfl⟩, by simp, ?_⟩
      intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
      simp [supRK, rwG, f0, f1]
    · simp [OnS, f0, f1] at hon

/-- The successor of every `(o, k)` is `est`'s context `true`. -/
def gsucc3 : Fin 1 → EF → Option Bool := fun _ _ => some true

theorem predK_hyp {o : Fin 1} {k : EF} {a : LA EF (Fin 1) (Fin 1)}
    {prem : LA EF (Fin 1) (Fin 1) → KC EF (Fin 1) (Fin 1) (Fin 1)} :
    SubsumedK (predK o k (EqGlobal.hypC a) (est.core true) prem) KS3 ∨ prem a ∉ KS3 := by
  by_cases h : prem a ∈ KS3
  · left
    refine ⟨prem a, h, fun b hb => ?_, fun b hb => ?_⟩
    · exact Finset.mem_biUnion.2 ⟨a, by simp [EqGlobal.hypC], hb⟩
    · by_cases hba : b = upE o k a
      · subst hba
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, by simp [EqGlobal.hypC], rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, by simp [EqGlobal.hypC],
          Finset.mem_erase.2 ⟨hba, hb⟩⟩)
  · exact Or.inr h

theorem kS3_forest : KForestClosed gtr3 glr3 est gsucc3 KS3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc o k x hM hO
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    obtain ⟨-, rfl⟩ := unit_max3 hM
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    refine ⟨true, rfl, ?_⟩
    rcases hy with h | h | h | h <;> cases h
    · exact ⟨eH, by simp [est, eS], by simp [eH, EqGlobal.hypC, downE, f0],
        by simp [eH, EqGlobal.hypC, downE, f0]⟩
    · exact ⟨eH, by simp [est, eS], by simp [eH, EqGlobal.hypC, downE, f1],
        by simp [eH, EqGlobal.hypC, downE, f1]⟩
    · exact hO.elim
  · intro c hc o B hM k v hv
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hc
    obtain ⟨-, hyx⟩ := unit_max3 hM
    simp only [gsucc3, Option.some.injEq] at hv; subst hv
    have hB : B = 0 := Subsingleton.elim _ _
    subst hB
    exact ⟨eHy, by simp [est, eS], by simp [eHy, EqGlobal.hypC], by simp [eHy, EqGlobal.hypC]⟩
  · intro o k v hv c hc hI prem hprem _
    simp only [gsucc3, Option.some.injEq] at hv; subst hv
    simp only [est, eS, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hI (.p (.o 0) (some (.f 0))) (by simp [eU])) (by simp [EqGlobal.IsI])
    · exact absurd (hI (.p (.o 0) (some (.f 1))) (by simp [eU])) (by simp [EqGlobal.IsI])
    · exact absurd (hI (.e (some (.f 1)) (some (.f 0))) (by simp [eE])) (by simp [EqGlobal.IsI])
    · have hm := (hprem (.p (.i 0) (some .y)) (by simp [eH])).1
      exact (predK_hyp (a := .p (.i 0) (some .y))).resolve_right (not_not.2 hm)
    · have hm := (hprem (.p (.c 0) (some .y)) (by simp [eHy])).1
      exact (predK_hyp (a := .p (.c 0) (some .y))).resolve_right (not_not.2 hm)
  · intro o k v hv a ha
    simp only [gsucc3, Option.some.injEq] at hv; subst hv
    simp [est, ecore] at ha

/-- **The tree below `f₀(o)`**: `f₁(o)` is merged into `f₀(o)`, `f₀(o)` is
irreducible, its start interface has `r(y, x)` and `A(y)`, and every node of
the tree below it has the facts. -/
theorem nv_ground_tree : ∃ (nf : T3 → T3) (J : Q3 → T3 → Prop),
    nf f1 = f0 ∧ nf f0 = f0 ∧ gJ0 gtr3 nf J 0 0 (.i 0) (some .y) ∧
      gJ0 gtr3 nf J 0 0 (.c 0) (some .y) ∧
      ∀ w v' nf' J', EqGlobal.nodeFrom est efr (fun _ => elr)
          (true, EqGlobal.localM est efr (fun _ => elr) true 2 (gJ0 gtr3 nf J 0 0)) w =
          some (v', nf', J') →
        EqGlobal.FactsF est efr (fun _ => elr)
          (true, EqGlobal.localM est efr (fun _ => elr) true 2 (gJ0 gtr3 nf J 0 0)) w v' nf' J' := by
  obtain ⟨nf, J, hid, hdec, hfix, hsat, hsupp, hred⟩ :=
    km_ground_eq_modelC gS3_ord glow3 kS3_closed kS3_shape
  have unit : ∀ x ∈ xs3, VK gtr3 nf J x := by
    intro x hx
    obtain ⟨y, hy, hyt⟩ := satK hsat (KS3_mem.2 ⟨x, hx, rfl⟩) (by simp)
    simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
  have hf0 : nf f0 = f0 := by
    by_contra h
    obtain ⟨c, hc, t, ht⟩ := hred _ h
    obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 ht
    obtain ⟨y, hy, rfl⟩ := KS3_mem.1 hk
    simp only [Finset.mem_singleton] at hx; subst hx
    simp only [xs3, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [canonC, encC, encA, f0, f1, cnG] at hxe
  have hf1 : nf f1 = f0 := by
    have h := unit (.e f1 f0) (by simp [xs3])
    have : nf f1 = nf f0 := h
    rw [this, hf0]
  refine ⟨nf, J, hf1, hf0, ⟨⟨trivial, fun q t he => ?_⟩, ?_⟩, ⟨⟨trivial, fun q t he => ?_⟩, ?_⟩,
    ground_tree_facts gS3_ord glow3 kS3_shape kS3_forest est_shapeF hfix hsat hsupp est_closed
      (o := 0) (k := 0) rfl hf0⟩
  · simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]
  · exact unit (.a (.r 0 (.i 0) f0)) (by simp [xs3])
  · simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]
  · exact unit (.a (.c 0 (.i 0))) (by simp [xs3])

end ContextCalculus.CBAlg.GroundEqForest.NV
