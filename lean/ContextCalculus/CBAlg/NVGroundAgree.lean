import ContextCalculus.CBAlg.GroundAgree

/-!
# Non-vacuity of `ground_step` and `ground_forest`

One individual `o`, one concept `B`, one successor.  The root (the query
context's element) holds `→ B(o)` and `B(o) → B(x)` (the Pred image of the
child's clause); its valuation `Vp` makes `B(o)` and `B(x)` true.  The child
holds the r-Pred copy `B(o) → B(y)`, whose body is a ground atom.  Every
hypothesis of `ground_step` holds (Pred closure with the ground body atom
copied verbatim, the rank with the interface lowest, the supports of the
child's interface atoms), and the child's candidate model reads `B(o)` as the
root does and makes `B(y)` true.  `nv_ground_forest`: the same two elements
as a forest.
-/

namespace ContextCalculus.CBAlg.NVGroundAgree

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree

abbrev XAu := XA Unit Unit Unit Unit

def gB : XAu := .g () ()

/-- Child: `B(o) → B(y)`. -/
def SEc : Finset (PClause XAu) := {⟨{gB}, {.l (.cn () .y)}⟩}

/-- Root: `→ B(o)` and `B(o) → B(x)`. -/
def SEp : Finset (PClause XAu) := {⟨∅, {gB}⟩, ⟨{gB}, {.l (.cx ())}⟩}

def Vp : XAu → Prop
  | .g _ _ => True
  | .l (.cx _) => True
  | _ => False

def rk : XAu → ℕ
  | .l (.cx _) => 0
  | .l (.cn _ .y) => 1
  | .l (.out _ .y) => 2
  | .l (.inn _ .y) => 3
  | .g _ _ => 4
  | .l (.cn _ (.f _)) => 5
  | .l (.out _ (.f _)) => 6
  | .l (.inn _ (.f _)) => 7
  | .ro _ _ => 8
  | .ri _ _ => 9
  | .e _ _ => 10

def ltN : XAu → XAu → Prop := fun _ _ => False

theorem rk_inj : Function.Injective rk := by
  intro a b h
  rcases a with (_ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) | _ | _ | _ | _ <;>
  rcases b with (_ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) | _ | _ | _ | _ <;>
  first | rfl | (simp [rk] at h)

theorem rk_ifc : ∀ a : XAu, IfcX a ↔ rk a ≤ 4 := by
  intro a
  rcases a with (_ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) | _ | _ | _ | _ <;>
    simp [IfcX, rk, LA.isV]

theorem lower : LowerSet rk (IfcX : XAu → Prop) := by
  intro a b ha hlt
  rw [rk_ifc] at ha ⊢
  omega

theorem good_p : GoodX ltN SEp Vp := by
  refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
  · simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · intro _; exact ⟨gB, by simp, trivial⟩
    · intro _; exact ⟨.l (.cx ()), by simp, trivial⟩
  · rcases a with (_ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) | _ | _ | _ | _
    all_goals simp only [Vp] at ha
    · exact ⟨⟨{gB}, {.l (.cx ())}⟩, by simp [SEp], ⟨by simp, fun _ _ h => h⟩,
        fun b hb => by simp only [Finset.mem_singleton] at hb; subst hb; trivial,
        fun b hb hne => absurd (by simpa using hb) hne⟩
    · exact absurd trivial hg

theorem predCl : PredGCl ltN () ∅ SEc SEp := by
  intro c hc _ prem _
  simp only [SEc, Finset.mem_singleton] at hc
  subst hc
  refine ⟨⟨{gB}, {.l (.cx ())}⟩, by simp [SEp], ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp [resA, IsG, upX, gB]
  · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp [resA, upX, up]

theorem ifcSupp : ∀ a, IfcX a → ¬ IsG a → childVal () Vp a →
    SuppA ltN SEc (ItrueOver rk SEc IfcX (childVal () Vp)) a := by
  intro a hI hg ha
  rcases a with (_ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩) | _ | _ | _ | _
  all_goals simp only [childVal, upX, up, Vp, IfcX, IsG, LA.isV] at ha hI hg
  all_goals try exact absurd trivial hg
  refine ⟨⟨{gB}, {.l (.cn () .y)}⟩, by simp [SEc], ⟨by simp, fun _ _ h => h⟩, fun b hb => ?_,
    fun b hb hne => absurd (by simpa using hb) hne⟩
  simp only [Finset.mem_singleton] at hb; subst hb
  exact (ItrueOver_of_V rk SEc IfcX (childVal () Vp) (a := gB) trivial).2 trivial

/-- **Non-vacuity of `ground_step`.** -/
theorem nv_ground_step :
    GoodX ltN SEc (ItrueOver rk SEc IfcX (childVal () Vp)) ∧
      ItrueOver rk SEc IfcX (childVal () Vp) gB ∧
      ItrueOver rk SEc IfcX (childVal () Vp) (.l (.cn () .y)) := by
  have h := ground_step (fun _ => id) rk_inj lower (fun _ _ _ _ _ _ h => h.elim)
    (by intro c hc a ha; simp only [SEc, Finset.mem_singleton] at hc; subst hc
        simp only [Finset.mem_singleton] at ha; subst ha; trivial)
    predCl good_p (fun _ h => by simp at h) ifcSupp
  refine ⟨h.1, (h.2.2 () ()).2 trivial, (h.2.1 _ (by simp [IfcX, LA.isV])).2 trivial⟩

/-- The two elements as a forest: `true` the root, `false` its child. -/
def parN : Bool → Option (Bool × Unit)
  | true => none
  | false => some (true, ())

def SEN : Bool → Finset (PClause XAu)
  | true => SEp
  | false => SEc

def VN : Bool → XAu → Prop
  | true => Vp
  | false => ItrueOver rk SEc IfcX (childVal () Vp)

/-- **Non-vacuity of `ground_forest`.**  Both elements read `B(o)` as the
ground model `G = {B(o)}` does. -/
theorem nv_ground_forest :
    ∀ e, GoodX ltN (SEN e) (VN e) ∧ ∀ B o, VN e (.g B o) ↔ (fun _ _ => True : Unit → Unit → Prop) B o := by
  refine ground_forest (fun b => if b then 0 else 1) parN ?_ SEN (fun _ => ∅) (fun _ => ltN)
    (fun _ => rk) VN _ (fun _ _ => id) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e p i h; cases e <;> simp [parN] at h; obtain ⟨rfl, -⟩ := h; simp
  · intro e h; cases e <;> simp [parN] at h
    exact ⟨good_p, fun _ _ => by simp [VN, Vp]⟩
  · intro e p i h; cases e <;> simp [parN] at h; obtain ⟨rfl, -⟩ := h; rfl
  · intro _ _ _ _; exact rk_inj
  · intro _ _ _ _; exact lower
  · intro _ _ _ _ _ _ _ h; exact h.elim
  · intro e p i h; cases e <;> simp [parN] at h
    intro c hc a ha; simp only [SEN, SEc, Finset.mem_singleton] at hc; subst hc
    simp only [Finset.mem_singleton] at ha; subst ha; trivial
  · intro e p i h; cases e <;> simp [parN] at h; obtain ⟨rfl, rfl⟩ := h; exact predCl
  · intro _ _ _ _ _ h; simp at h
  · intro e p i h; cases e <;> simp [parN] at h; obtain ⟨rfl, rfl⟩ := h
    intro a hI hg ha
    exact ifcSupp a hI hg ((ItrueOver_of_V rk SEc IfcX (childVal () Vp) hI).1 ha)

end ContextCalculus.CBAlg.NVGroundAgree
