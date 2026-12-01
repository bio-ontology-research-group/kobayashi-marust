import ContextCalculus.CBAlg.GroundEqModel
import ContextCalculus.CBAlg.NVGroundEqForest

/-!
# Non-vacuity of `GroundEqModel` with a successor merged into its predecessor

H5 step 4 (`y ≈ o`): a tree node's Skolem successor merged into the node's
predecessor, here the individual.  The ontology `yO`:

* `A ⊑ ∃r.B`: `A(x) → r(x, f₀(x))`, `A(x) → B(f₀(x))`;
* `B ⊑ ∃r⁻.⊤`: `B(x) → r(f₁(x), x)`;
* `Functional(r⁻)`: `r(z₀, x) ∧ r(z₁, x) → z₀ ≈ z₁`.

One individual `o` with `A(o)`.  KM's ground units: `A(o)`, `r(o, f₀(o))`,
`B(f₀(o))`.  The successor context `v` (`false`) of `(o, 0)` holds the
hypotheses `r(y, x)`, `B(x)`, `A(y)`, the Hyper conclusions
`B(x) → r(f₁(x), x)` and `r(y, x) ∧ B(x) → f₁(x) ≈ y`; Eq of the equation into
`r(f₁(x), x)` gives `r(y, x) ∧ B(x) → r(y, x)`, subsumed by the hypothesis.
The successor `v'` (`true`) of `v` along `f₁` holds `r(x, y)` and `B(y)`.

**`nv_y_merge`**: `km_eq_model`'s construction applies (`JOK`), the joined
interpretation is a model of `yO` with `A(o)`, `f₀(o)` is an element, and
`f₁` at `f₀(o)` denotes the individual `o`: the start node's local model sends
`f₁` to `y`.
-/

namespace ContextCalculus.CBAlg.GroundEqModel.NVY

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqForest.NV NonVacuity.EqGlobalNV NonVacuity

/-! ## The ontology and the local order -/

/-- Concepts `A = 0`, `B = 1`; one role `r`. -/
abbrev LAY := EqGlobal.GA EF (Fin 2) (Fin 1)
abbrev LCY := EqGlobal.GC EF (Fin 2) (Fin 1)

def yO : List (OClauseE EF (Fin 2) (Fin 1)) :=
  [⟨[.cx 0], [.out 0 (.f 0)], [], []⟩, ⟨[.cx 0], [.cn 1 (.f 0)], [], []⟩,
    ⟨[.cx 1], [.inn 0 (.f 1)], [], []⟩, ⟨[.inn 0 (.z 0), .inn 0 (.z 1)], [], [(.z 0, .z 1)], []⟩]

def ypc : EqGlobal.PS (Fin 2) (Fin 1) → ℕ
  | .c B => B.val
  | .o _ => 2
  | .i _ => 3

def ylr : Bool × LAY → ℕ
  | (b, .e s t) => 20 * EqGlobal.trk efr s + (if b then 0 else 5) + EqGlobal.trk efr t
  | (_, .p q t) => 20 * EqGlobal.trk efr t + 10 + ypc q

theorem ylr_ord : EqPred.OrdOK (EqGlobal.trk efr) ylr := by
  refine ⟨⟨EqGlobal.trk_inj Fin.val_injective, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    (try unfold EqPred.flr) <;> unfold ylr <;> decide +kernel

/-! ## The context structure -/

def rY : LAY := .p (.i 0) (some .y)
def bX : LAY := .p (.c 1) none
def aY : LAY := .p (.c 0) (some .y)
def rF1 : LAY := .p (.i 0) (some (.f 1))
def eqF1 : LAY := .e (some (.f 1)) (some .y)
def rXY : LAY := .p (.o 0) (some .y)
def bY : LAY := .p (.c 1) (some .y)

/-- `B(x) → r(f₁(x), x)`. -/
def cR : LCY := ⟨{bX}, {rF1}⟩
/-- `r(y, x) ∧ B(x) → f₁(x) ≈ y`. -/
def cE : LCY := ⟨{rY, bX}, {eqF1}⟩

def yS : Bool → Finset LCY
  | false => {EqGlobal.hypC rY, EqGlobal.hypC bX, EqGlobal.hypC aY, cR, cE}
  | true => {EqGlobal.hypC rXY, EqGlobal.hypC bY}

def ysucc : Bool → EF → Option Bool := fun u i => if u = false ∧ i = 1 then some true else none

def stY : EqGlobal.CS EF (Fin 2) (Fin 1) Bool := ⟨yS, ysucc, fun _ => ∅⟩

theorem yS_cases {v : Bool} {c : LCY} (hc : c ∈ yS v) :
    (v = false ∧ (c = EqGlobal.hypC rY ∨ c = EqGlobal.hypC bX ∨ c = EqGlobal.hypC aY ∨ c = cR ∨
      c = cE)) ∨ (v = true ∧ (c = EqGlobal.hypC rXY ∨ c = EqGlobal.hypC bY)) := by
  cases v <;> simp only [yS, Finset.mem_insert, Finset.mem_singleton] at hc <;> tauto

/-- The head atoms of the structure. -/
theorem yS_pos {v : Bool} {c : LCY} (hc : c ∈ yS v) {a : LAY} (ha : a ∈ c.pos) :
    (v = false ∧ c = EqGlobal.hypC rY ∧ a = rY) ∨ (v = false ∧ c = EqGlobal.hypC bX ∧ a = bX) ∨
    (v = false ∧ c = EqGlobal.hypC aY ∧ a = aY) ∨ (v = false ∧ c = cR ∧ a = rF1) ∨
    (v = false ∧ c = cE ∧ a = eqF1) ∨ (v = true ∧ c = EqGlobal.hypC rXY ∧ a = rXY) ∨
    (v = true ∧ c = EqGlobal.hypC bY ∧ a = bY) := by
  rcases yS_cases hc with ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp only [EqGlobal.hypC, cR, cE, Finset.mem_singleton] at ha <;> subst ha <;> simp

/-- The body atoms of the structure. -/
theorem yS_neg {v : Bool} {c : LCY} (hc : c ∈ yS v) {a : LAY} (ha : a ∈ c.neg) :
    a = rY ∨ a = bX ∨ a = aY ∨ a = rXY ∨ a = bY := by
  rcases yS_cases hc with ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp only [EqGlobal.hypC, cR, cE, Finset.mem_insert, Finset.mem_singleton] at ha <;> tauto

theorem yS_shapeF : EqGlobal.ShapeF stY efr (fun _ => ylr) := by
  refine ⟨Fin.val_injective, fun _ => ylr_ord, fun v c hc q' t ht => ?_, fun v a ha => ?_,
    fun v c hc s t h => ?_, fun v c hc q' t h => ?_⟩
  · rcases yS_neg hc ht with h | h | h | h | h <;>
      simp only [rY, bX, aY, rXY, bY, EqPred.MA.p.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> trivial
  · simp [stY] at ha
  · rw [Finset.mem_union] at h
    rcases h with h | h
    · rcases yS_neg hc h with h' | h' | h' | h' | h' <;> cases h'
    · rcases yS_pos hc h with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
        ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> cases h'
      exact ⟨by simp, by simp, by simp [EqGlobal.trk, efr]⟩
  · rw [Finset.mem_union] at h
    rcases h with h | h
    · rcases yS_neg hc h with h' | h' | h' | h' | h' <;>
        simp only [rY, bX, aY, rXY, bY, EqPred.MA.p.injEq] at h' <;> obtain ⟨rfl, rfl⟩ := h' <;>
        simp [EqGlobal.SelfP]
    · rcases yS_pos hc h with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
        ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;>
        simp only [rY, bX, aY, rF1, eqF1, rXY, bY, EqPred.MA.p.injEq, reduceCtorEq] at h' <;>
        obtain ⟨rfl, rfl⟩ := h' <;> simp [EqGlobal.SelfP]

/-- The only head equation is `f₁(x) ≈ y` of `cE`. -/
theorem yS_pos_e {v : Bool} {c : LCY} (hc : c ∈ yS v) {s t : EqGlobal.LT EF}
    (h : EqPred.MA.e s t ∈ c.pos) : v = false ∧ c = cE ∧ s = some (.f 1) ∧ t = some .y := by
  rcases yS_pos hc h with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨rfl, rfl, h'⟩ |
    ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp only [rY, bX, aY, rF1, eqF1, rXY, bY, reduceCtorEq,
      EqPred.MA.e.injEq] at h'
  exact ⟨rfl, rfl, h'⟩

theorem yS_eq (v : Bool) : EqPred.Closed (EqGlobal.trk efr) ylr (yS v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨-, -, rfl, rfl⟩ := yS_pos_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    obtain ⟨-, -, -, rfl⟩ := yS_pos_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    exact absurd rfl hne
  · intro c₀ h₀ c h s t u hM₀ hM
    rcases yS_neg h ((EqPred.mem_mlits.1 hM.1).resolve_left (by simp)).2 with h' | h' | h' | h' | h' <;>
      cases h'
  · intro c h s t t' hM ht' hne
    obtain ⟨-, -, -, rfl⟩ := yS_pos_e h ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    obtain ⟨-, -, -, rfl⟩ := yS_pos_e h ht'
    exact absurd rfl hne
  · intro c₀ h₀ c h s t q hM₀ hM
    obtain ⟨rfl, rfl, rfl, rfl⟩ := yS_pos_e h₀ ((EqPred.mem_mlits.1 hM₀.1).resolve_right (by simp)).2
    have hp := ((EqPred.mem_mlits.1 hM.1).resolve_right (by simp)).2
    rcases yS_pos h hp with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, rfl, h'⟩ | ⟨-, -, h'⟩ |
      ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
    subst h'
    left
    refine ⟨EqGlobal.hypC rY, by simp [yS], ?_, ?_⟩ <;>
      simp [EqGlobal.hypC, EqPred.supR, cE, cR, rY, bX, rF1, eqF1]

theorem yO_guarded : ∀ oc ∈ yO, EqGlobal.GuardedE oc := by
  intro oc hoc
  simp only [yO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [OA.term?, OA.hasF, OA.guards]

theorem yO_ineq : EqGlobal.IneqOK yO := by
  intro oc hoc p hp
  simp only [yO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl <;> simp at hp

/-- A clause with a given head atom over `x`'s role neighbour `f₁` or `y`. -/
theorem pos_inn {v : Bool} {c : LCY} (hc : c ∈ yS v) {n : NT EF}
    (h : EqPred.MA.p (.i 0) (some n) ∈ c.pos) :
    v = false ∧ ((n = .y ∧ c = EqGlobal.hypC rY) ∨ (n = .f 1 ∧ c = cR)) := by
  rcases yS_pos hc h with ⟨rfl, rfl, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨-, -, h'⟩ |
    ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
  · exact ⟨rfl, Or.inl ⟨h', rfl⟩⟩
  · exact ⟨rfl, Or.inr ⟨h', rfl⟩⟩

theorem yS_closed : EqGlobal.ClosedE yO stY efr (fun _ => ylr) := by
  refine ⟨fun v a ha => by simp [stY] at ha, ?_, fun v => yS_eq v, ?_, ?_, ?_,
    fun u i v hs a ha => by simp [stY] at ha⟩
  · intro v oc hoc σ prem hprem hinj htriv
    simp only [yO, List.mem_cons, List.not_mem_nil, or_false] at hoc
    rcases hoc with rfl | rfl | rfl | rfl
    · have h1 := hprem (.p (.c 0) none) (by simp [EqGlobal.bodyA, EqGlobal.instA])
      rcases yS_pos h1.1 h1.2.1 with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
        ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
    · have h1 := hprem (.p (.c 0) none) (by simp [EqGlobal.bodyA, EqGlobal.instA])
      rcases yS_pos h1.1 h1.2.1 with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
        ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
    · have h1 := hprem bX (by simp [EqGlobal.bodyA, EqGlobal.instA, bX])
      have hp : v = false ∧ prem bX = EqGlobal.hypC bX := by
        rcases yS_pos h1.1 h1.2.1 with ⟨-, -, h'⟩ | ⟨hv, hc, -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
          ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
        all_goals first
          | exact ⟨hv, hc⟩
          | simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
      obtain ⟨rfl, hp⟩ := hp
      have hp' : prem (.p (.c 1) none) = EqGlobal.hypC bX := hp
      refine ⟨cR, by simp [stY, yS], ?_, ?_⟩
      · intro a ha
        simp only [cR, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.hyperG, EqGlobal.bodyA, EqGlobal.instA, bX, hp', EqGlobal.hypC]
      · intro a ha
        simp only [cR, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.hyperG, EqGlobal.bodyA, EqGlobal.instA, rF1, instT]
    · have hb0 : EqPred.MA.p (.i 0) (some (σ 0)) ∈ EqGlobal.bodyA σ
          (⟨[.inn 0 (.z 0), .inn 0 (.z 1)], [], [(.z 0, .z 1)], []⟩ : OClauseE EF (Fin 2) (Fin 1)) := by
        simp [EqGlobal.bodyA, EqGlobal.instA, instT]
      have hb1 : EqPred.MA.p (.i 0) (some (σ 1)) ∈ EqGlobal.bodyA σ
          (⟨[.inn 0 (.z 0), .inn 0 (.z 1)], [], [(.z 0, .z 1)], []⟩ : OClauseE EF (Fin 2) (Fin 1)) := by
        simp [EqGlobal.bodyA, EqGlobal.instA, instT]
      have ht : σ 0 ≠ σ 1 := fun he => htriv ((OT.z 0 : OT EF), OT.z 1) (by simp) (by simp [EqGlobal.Triv, instT, he])
      have h0 := hprem _ hb0
      have h1 := hprem _ hb1
      obtain ⟨rfl, h0'⟩ := pos_inn h0.1 h0.2.1
      obtain ⟨-, h1'⟩ := pos_inn h1.1 h1.2.1
      refine ⟨cE, by simp [stY, yS], ?_, ?_⟩
      · rcases h0' with ⟨e0, p0⟩ | ⟨e0, p0⟩ <;> rcases h1' with ⟨e1, p1⟩ | ⟨e1, p1⟩
        · exact absurd (e0.trans e1.symm) ht
        · intro a ha
          simp only [cE, Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [EqGlobal.hyperG, EqGlobal.bodyA, EqGlobal.instA, instT, List.map_cons,
            List.map_nil, Finset.mem_union, Finset.mem_biUnion]
          rcases ha with rfl | rfl
          · exact Or.inl ⟨.p (.i 0) (some (σ 0)), by simp, by rw [p0]; simp [EqGlobal.hypC, rY]⟩
          · exact Or.inl ⟨.p (.i 0) (some (σ 1)), by simp, by rw [p1]; simp [cR, bX]⟩
        · intro a ha
          simp only [cE, Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [EqGlobal.hyperG, EqGlobal.bodyA, EqGlobal.instA, instT, List.map_cons,
            List.map_nil, Finset.mem_union, Finset.mem_biUnion]
          rcases ha with rfl | rfl
          · exact Or.inl ⟨.p (.i 0) (some (σ 1)), by simp, by rw [p1]; simp [EqGlobal.hypC, rY]⟩
          · exact Or.inl ⟨.p (.i 0) (some (σ 0)), by simp, by rw [p0]; simp [cR, bX]⟩
        · exact absurd (e0.trans e1.symm) ht
      · intro a ha
        simp only [cE, Finset.mem_singleton] at ha; subst ha
        have hq : EqGlobal.instQ efr σ ((OT.z 0 : OT EF), (OT.z 1 : OT EF)) =
            (eqF1 : LAY) := by
          rcases h0' with ⟨e0, -⟩ | ⟨e0, -⟩ <;> rcases h1' with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact absurd (e0.trans e1.symm) ht
          · simp [EqGlobal.instQ, instT, e0, e1, EqFlat.ori, EqGlobal.trk, efr, eqF1]
          · simp [EqGlobal.instQ, instT, e0, e1, EqFlat.ori, EqGlobal.trk, efr, eqF1]
          · exact absurd (e0.trans e1.symm) ht
        simp only [EqGlobal.hyperG, Finset.mem_union]
        right
        simp [hq]
  · intro u c hc i q hpm
    rcases yS_pos hc hpm.1 with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨rfl, rfl, h'⟩ |
      ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨true, by simp [stY, ysucc], Or.inl ⟨EqGlobal.hypC rXY, by simp [stY, yS],
      by simp [EqGlobal.hypC, EqGlobal.downA, rXY], by simp [EqGlobal.hypC, EqGlobal.downA, rXY]⟩⟩
  · intro u c hc B hpm i v hs
    rcases yS_pos hc hpm.1 with ⟨-, -, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
      ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
    subst h'
    have hv : v = true := by
      simp only [stY, ysucc] at hs; split_ifs at hs; simpa using hs.symm
    subst hv
    exact ⟨EqGlobal.hypC bY, by simp [stY, yS], by simp [EqGlobal.hypC, bY],
      by simp [EqGlobal.hypC, bY]⟩
  · intro u i v hs c hc hI prem hprem hinj
    have hu : u = false ∧ i = 1 ∧ v = true := by
      simp only [stY, ysucc] at hs; split_ifs at hs with h
      · exact ⟨h.1, h.2, by simpa using hs.symm⟩
    obtain ⟨rfl, rfl, rfl⟩ := hu
    have hcore : stY.core true = ∅ := rfl
    rcases yS_cases hc with ⟨h, -⟩ | ⟨-, rfl | rfl⟩
    · cases h
    · have h1 := hprem rXY (by simp [EqGlobal.hypC])
      have hp : prem rXY = cR := by
        have := h1.2.1
        simp only [EqGlobal.upA, rXY] at this
        obtain ⟨-, ⟨hn, -⟩ | ⟨-, h'⟩⟩ := pos_inn h1.1 this
        · cases hn
        · exact h'
      refine ⟨cR, by simp [stY, yS], ?_, ?_⟩
      · intro a ha
        simp only [cR, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.predG, hcore, EqGlobal.hypC, hp, cR]
      · intro a ha
        simp only [cR, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.predG, hcore, EqGlobal.hypC, EqGlobal.upA, rXY, rF1]
    · have h1 := hprem bY (by simp [EqGlobal.hypC])
      have hp : prem bY = EqGlobal.hypC bX := by
        have := h1.2.1
        simp only [EqGlobal.upA, bY] at this
        rcases yS_pos h1.1 this with ⟨-, -, h'⟩ | ⟨-, hc', -⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩ |
          ⟨-, -, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
        all_goals first
          | exact hc'
          | simp [rY, bX, aY, rF1, eqF1, rXY, bY] at h'
      refine ⟨EqGlobal.hypC bX, by simp [stY, yS], ?_, ?_⟩
      · intro a ha
        simp only [EqGlobal.hypC, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.predG, hcore, EqGlobal.hypC, hp]
      · intro a ha
        simp only [EqGlobal.hypC, Finset.mem_singleton] at ha; subst ha
        simp [EqGlobal.predG, hcore, EqGlobal.hypC, EqGlobal.upA, bY, bX]

/-! ## KM's ground state -/

abbrev TY := GT EF (Fin 1)
abbrev QY := GP (Fin 2) (Fin 1) (Fin 1)

instance : Fintype QY :=
  Fintype.ofEquiv (Fin 2 ⊕ (Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1) ⊕ Unit)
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

def codeY : QY → ℕ
  | .c B => B.val
  | .out _ _ => 2
  | .inn _ _ => 3
  | .junk => 4

def glrY : Bool × MA TY QY → ℕ
  | (b, .e a c) => 20 * gtr3 a + (if b then 0 else 5) + gtr3 c
  | (_, .p q u) => 20 * gtr3 u + 10 + codeY q

theorem gY_ord : EqPred.OrdOK gtr3 glrY := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals (try unfold glrY)
  all_goals decide +kernel

abbrev KAY := KA EF (Fin 2) (Fin 1) (Fin 1)

/-- `A(o)`, `r(o, f₀(o))`, `B(f₀(o))`. -/
def xsY : List KAY := [.a (.c 0 (.i 0)), .a (.r 0 (.i 0) f0), .a (.c 1 f0)]

def KSY : Finset (KC EF (Fin 2) (Fin 1) (Fin 1)) :=
  (xsY.map (fun x => (⟨∅, {x}⟩ : KC _ _ _ _))).toFinset

theorem KSY_mem {c : KC EF (Fin 2) (Fin 1) (Fin 1)} : c ∈ KSY ↔ ∃ x ∈ xsY, c = ⟨∅, {x}⟩ := by
  simp only [KSY, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem kY_shape : KShape gtr3 KSY := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc x hx
    obtain ⟨y, hy, rfl⟩ := KSY_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h <;> cases h <;> trivial
  · intro c hc x hx
    obtain ⟨y, -, rfl⟩ := KSY_mem.1 hc; simp at hx
  · intro c hc s t hx
    obtain ⟨y, hy, rfl⟩ := KSY_mem.1 hc
    simp only [Finset.empty_union, Finset.mem_singleton] at hx
    subst hx
    simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h <;> cases h
  · intro c hc o t hx
    obtain ⟨y, hy, rfl⟩ := KSY_mem.1 hc
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h <;> cases h
  · intro h
    obtain ⟨y, -, hy⟩ := KSY_mem.1 h
    have := congrArg PClause.pos hy
    simp [PClause.bot] at this

theorem unit_maxY {x y : KAY} {b : Bool}
    (h : IsMaxKC gtr3 glrY (⟨∅, {x}⟩ : KC _ _ _ _) (b, y)) : b = true ∧ y = x := by
  have := h.1
  simp [mlitsK] at this
  exact ⟨this.1, this.2⟩

/-- A unit of the state with a maximal atom `y`: `y` is one of the three units. -/
theorem unit_ofY {c : KC EF (Fin 2) (Fin 1) (Fin 1)} (hc : c ∈ KSY) {y : KAY} {b : Bool}
    (h : IsMaxKC gtr3 glrY c (b, y)) : b = true ∧ c = ⟨∅, {y}⟩ ∧ y ∈ xsY := by
  obtain ⟨x, hx, rfl⟩ := KSY_mem.1 hc
  obtain ⟨hb, rfl⟩ := unit_maxY h
  exact ⟨hb, rfl, hx⟩

theorem kY_closed : KClosedC gtr3 glrY KSY := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₀ h₀ c h s t u hM₀ hM hne
    obtain ⟨-, -, hx⟩ := unit_ofY h₀ hM₀
    simp [xsY] at hx
  · intro c₀ h₀ c h s t u hM₀ hM
    obtain ⟨-, -, hx⟩ := unit_ofY h₀ hM₀
    simp [xsY] at hx
  · intro c h s t t' hM ht' hne
    obtain ⟨-, -, hx⟩ := unit_ofY h hM
    simp [xsY] at hx
  · intro c₀ h₀ c h s t x hM₀ hM hon
    obtain ⟨-, -, hx⟩ := unit_ofY h₀ hM₀
    simp [xsY] at hx

theorem kY_hyp : KHypClosed gtr3 glrY yO KSY := by
  intro o oc hoc σ prem hprem _
  have ho : o = 0 := Subsingleton.elim _ _
  subst ho
  simp only [yO, List.mem_cons, List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | rfl | rfl | rfl
  · refine ⟨⟨∅, {.a (.r 0 (.i 0) f0)}⟩, KSY_mem.2 ⟨_, by simp [xsY], rfl⟩, by simp, ?_⟩
    intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
    simp [hypResK, instG, f0]
  · refine ⟨⟨∅, {.a (.c 1 f0)}⟩, KSY_mem.2 ⟨_, by simp [xsY], rfl⟩, by simp, ?_⟩
    intro z hz; simp only [Finset.mem_singleton] at hz; subst hz
    simp [hypResK, instG, f0]
  · obtain ⟨h1, h2⟩ := hprem (.cx 1) (by simp)
    obtain ⟨x, hx, hc⟩ := KSY_mem.1 h1
    have := h2.1
    rw [hc] at this
    simp only [Finset.mem_singleton] at this
    subst this
    simp [xsY, instG, f0] at hx
  · obtain ⟨h1, h2⟩ := hprem (.inn 0 (.z 0)) (by simp)
    obtain ⟨x, hx, hc⟩ := KSY_mem.1 h1
    have := h2.1
    rw [hc] at this
    simp only [Finset.mem_singleton] at this
    subst this
    simp [xsY, instG, f0] at hx

theorem kY_local : KLocal KSY := by
  intro c hc x hx
  obtain ⟨y, hy, rfl⟩ := KSY_mem.1 hc
  simp only [Finset.empty_union, Finset.mem_singleton] at hx
  simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h <;> rw [h] at hx <;> cases hx <;> simp [LocalAtom, f0]

/-- The successor of `(o, 0)` is `v = false`; nothing at `f₁(o)`. -/
def gsuccY : Fin 1 → EF → Option Bool := fun _ k => if k = 0 then some false else none

theorem predK_hypY {o : Fin 1} {k : EF} {a : LAY}
    {prem : LAY → KC EF (Fin 2) (Fin 1) (Fin 1)} (h : prem a ∈ KSY) :
    SubsumedK (predK o k (EqGlobal.hypC a) (stY.core false) prem) KSY := by
  refine ⟨prem a, h, fun b hb => ?_, fun b hb => ?_⟩
  · exact Finset.mem_biUnion.2 ⟨a, by simp [EqGlobal.hypC], hb⟩
  · by_cases hba : b = upE o k a
    · subst hba
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, by simp [EqGlobal.hypC], rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, by simp [EqGlobal.hypC],
        Finset.mem_erase.2 ⟨hba, hb⟩⟩)

theorem kY_forest : KForestClosed gtr3 glrY stY gsuccY KSY := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc o k x hM hO
    obtain ⟨-, rfl, hx⟩ := unit_ofY hc hM
    have ho : o = 0 := Subsingleton.elim _ _
    subst ho
    simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h <;> cases h
    · exact hO.elim
    · obtain ⟨-, rfl, -⟩ := hO
      exact ⟨false, rfl, EqGlobal.hypC rY, by simp [stY, yS], by simp [EqGlobal.hypC, downE, rY, f0],
        by simp [EqGlobal.hypC, downE, rY, f0]⟩
    · obtain ⟨rfl, -⟩ := hO
      exact ⟨false, rfl, EqGlobal.hypC bX, by simp [stY, yS], by simp [EqGlobal.hypC, downE, bX, f0],
        by simp [EqGlobal.hypC, downE, bX, f0]⟩
  · intro c hc o B hM k v hv
    obtain ⟨-, rfl, hx⟩ := unit_ofY hc hM
    simp [xsY, f0] at hx
    obtain ⟨rfl, -⟩ := hx
    have hv' : v = false := by
      simp only [gsuccY] at hv; split_ifs at hv; simpa using hv.symm
    subst hv'
    exact ⟨EqGlobal.hypC aY, by simp [stY, yS], by simp [EqGlobal.hypC, aY],
      by simp [EqGlobal.hypC, aY]⟩
  · intro o k v hv c hc hI prem hprem _
    have hv' : v = false := by
      simp only [gsuccY] at hv; split_ifs at hv; simpa using hv.symm
    subst hv'
    rcases yS_cases hc with ⟨-, rfl | rfl | rfl | rfl | rfl⟩ | ⟨h, -⟩
    · exact predK_hypY (hprem rY (by simp [EqGlobal.hypC])).1
    · exact predK_hypY (hprem bX (by simp [EqGlobal.hypC])).1
    · exact predK_hypY (hprem aY (by simp [EqGlobal.hypC])).1
    · exact absurd (hI rF1 (by simp [cR])) (by simp [rF1, EqGlobal.IsI])
    · exact absurd (hI eqF1 (by simp [cE])) (by simp [eqF1, EqGlobal.IsI])
    · cases h
  · intro o k v hv a ha
    simp [stY] at ha

/-! ## The joined model with the merge -/

/-- **A successor merged into its predecessor individual.**  `km_eq_model`'s
construction applies to the state above (`JOK`), the joined interpretation is
a model of `yO` in which `A(o)` holds, `f₀(o)` is an element, and `f₁` at
`f₀(o)` denotes the individual `o` (the start node's local model sends `f₁`
to `y`, forced by `r(y, x) ∧ B(x) → f₁(x) ≈ y`). -/
theorem nv_y_merge : ∃ g : GD EF (Fin 2) (Fin 1) (Fin 1) Bool, JOK g yO KSY ∧ ModelE (jI g) yO ∧
    holdsG (jI g) (dI g) (.c 0 (.i 0)) ∧ SkAlive g 0 0 ∧
    ∃ d : DJ g, d.1 = (0, some (0, [])) ∧ ((jI g).fn 1 d).1 = (0, none) := by
  obtain ⟨nf, J, hid, -, hfix, hsat, hsupp, hred⟩ :=
    km_ground_eq_modelC gY_ord glow3 kY_closed kY_shape
  have unit : ∀ x ∈ xsY, VK gtr3 nf J x := by
    intro x hx
    obtain ⟨y, hy, hyt⟩ := satK hsat (KSY_mem.2 ⟨x, hx, rfl⟩) (by simp)
    simp only [Finset.mem_singleton] at hy; subst hy; exact hyt
  have hf0 : nf f0 = f0 := by
    by_contra h
    obtain ⟨c, hc, t, ht⟩ := hred _ h
    obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨x, hx, hxe⟩ := mem_encCl_pos.1 ht
    obtain ⟨y, hy, rfl⟩ := KSY_mem.1 hk
    simp only [Finset.mem_singleton] at hx; subst hx
    simp only [xsY, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp [canonC, encC, encA, f0, cnG] at hxe
  let g : GD EF (Fin 2) (Fin 1) (Fin 1) Bool := ⟨stY, efr, fun _ => ylr, gsuccY, gtr3, glrY, nf, J⟩
  have h : JOK g yO KSY :=
    ⟨gY_ord, glow3, kY_shape, kY_forest, yS_shapeF, yS_closed, hfix, hid, hsat, hsupp⟩
  have hSk : SkAlive g 0 0 := by
    refine ⟨hf0, .c 1, ?_⟩
    have := unit (.a (.c 1 f0)) (by simp [xsY])
    simp only [VK, canonC, encC, encA, valC, cnG] at this
    rw [hf0] at this
    exact this
  have hv : g.gsucc 0 0 = some false := rfl
  have hn : treeNode g 0 0 [] = some (false, (start g 0 0 false).2.1, (start g 0 0 false).2.2) := by
    simp only [treeNode, hv]; rfl
  obtain ⟨v, hv', hF⟩ := facts_at h hSk hn
  rw [hv] at hv'; cases hv'
  have hif : ∀ q t, (q = EqGlobal.PS.i 0 ∧ t = some NT.y) ∨ (q = EqGlobal.PS.c 1 ∧ t = none) →
      IfaceA (.p q t : LAY) := by
    rintro q t (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨trivial, fun q' t' he => by
        simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩
  have hrY : (start g 0 0 false).2.2 (.i 0) (some .y) :=
    (root_jint h hSk hv (.i 0) (some .y) (by show 0 < 2; omega)).2
      ⟨hif _ _ (Or.inl ⟨rfl, rfl⟩), unit (.a (.r 0 (.i 0) f0)) (by simp [xsY])⟩
  have hbX : (start g 0 0 false).2.2 (.c 1) none :=
    (root_jint h hSk hv (.c 1) none (by show 1 < 2; omega)).2
      ⟨hif _ _ (Or.inr ⟨rfl, rfl⟩), unit (.a (.c 1 f0)) (by simp [xsY])⟩
  have hmerge : (start g 0 0 false).2.1 (some (.f 1)) = some .y := by
    obtain ⟨a, ha, hat⟩ := hF.sat cE (by simp [g, stY, yS]) (by
      intro a ha
      simp only [cE, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · show (start g 0 0 false).2.2 (.i 0) ((start g 0 0 false).2.1 (some .y))
        rw [hF.nfy]; exact hrY
      · show (start g 0 0 false).2.2 (.c 1) ((start g 0 0 false).2.1 none)
        rw [hF.nfx]; exact hbX)
    simp only [cE, Finset.mem_singleton] at ha
    subst ha
    have : (start g 0 0 false).2.1 (some (.f 1)) = (start g 0 0 false).2.1 (some .y) := hat
    rw [this, hF.nfy]
  have hnf : nodeNF g 0 0 [] = (start g 0 0 false).2.1 := by
    simp only [nodeNF, hn]
  refine ⟨g, h, jI_model h kY_local kY_hyp yO_guarded yO_ineq,
    jI_fact h trivial ⟨⟨∅, {.a (.c 0 (.i 0))}⟩, KSY_mem.2 ⟨_, by simp [xsY], rfl⟩, by simp, by simp⟩,
    hSk, ⟨(0, some (0, [])), alive_root h kY_local hSk⟩, rfl, ?_⟩
  show (toD g (tden 0 0 [] (nodeNF g 0 0 [] (some (.f 1)))) _).1 = _
  rw [hnf, hmerge]
  exact toD_val trivial

end ContextCalculus.CBAlg.GroundEqModel.NVY
