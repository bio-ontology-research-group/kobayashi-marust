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

/-! ## Non-vacuity of `locOG_of_closed`

`∃r.F ⊑ E` as `r(x, z) ∧ F(z) → E(x)` at an element with `r(x, o)` and
`F(o)` in the ground model.  The context holds `→ r(x, o)`, the offered
hypothesis `F(o) → F(o)` (no support of `F(o)`), and the Hyper conclusion
`F(o) → E(x)`; `locOG_of_closed` gives `E(x)`. -/

abbrev XA2 := XA Unit (Fin 2) Unit Unit

def oc2 : OClause Unit (Fin 2) Unit := ⟨[.out () (.z 0), .cn 0 (.z 0)], [.cx 1]⟩

def SE2 : Finset (PClause XA2) :=
  {⟨∅, {.ro () ()}⟩, hypX (.g 0 ()), ⟨{.g 0 ()}, {.l (.cx 1)}⟩}

def V2 : XA2 → Prop := fun a => a = .ro () () ∨ a = .g 0 () ∨ a = .l (.cx 1)

def lt2 : XA2 → XA2 → Prop := fun _ _ => False

theorem locOCl2 : LocOCl [oc2] lt2 (fun _ => none) SE2 := by
  intro oc hoc o _ prem hp
  simp only [List.mem_singleton] at hoc; subst hoc; cases o
  have h1 := hp (.ro () ()) (by simp [oc2, instX])
  have h2 := hp (.g 0 ()) (by simp [oc2, instX])
  have e1 : prem (.ro () ()) = ⟨∅, {.ro () ()}⟩ := by
    have hm := h1.2.1; generalize prem (.ro () ()) = d at h1 hm
    have hd := h1.1
    simp only [SE2, hypX, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp at hm ⊢
  have e2 : (prem (.g 0 ())).neg ⊆ {.g 0 ()} ∧ (prem (.g 0 ())).pos ⊆ {.g 0 ()} := by
    have hm := h2.2.1; generalize prem (.g 0 ()) = d at h2 hm
    have hd := h2.1
    simp only [SE2, hypX, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp at hm ⊢
  refine ⟨⟨{.g 0 ()}, {.l (.cx 1)}⟩, by simp [SE2], ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp only [resA, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    refine Or.inr ⟨.g 0 (), ⟨by simp [oc2, instX], by simp⟩, ?_⟩
    have hm := h2.2.1; generalize prem (.g 0 ()) = d at h2 hm
    have hd := h2.1
    simp only [SE2, hypX, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp at hm ⊢
  · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
    simp [resA, oc2, instX]

theorem good2 : GoodX lt2 SE2 V2 := by
  refine ⟨fun c hc => ?_, fun a ha hg => ?_⟩
  · simp only [SE2, hypX, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> intro _ <;> simp [V2]
  · simp only [V2] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨⟨∅, {.ro () ()}⟩, by simp [SE2], ⟨by simp, fun _ _ h => h⟩, by simp,
        fun b hb hne => absurd (by simpa using hb) hne⟩
    · exact absurd trivial hg
    · exact ⟨⟨{.g 0 ()}, {.l (.cx 1)}⟩, by simp [SE2], ⟨by simp, fun _ _ h => h⟩,
        by simp [V2], fun b hb hne => absurd (by simpa using hb) hne⟩

/-- **Non-vacuity of `locOG_of_closed`.** -/
theorem nv_locOG : ∀ o : Unit, (∀ a ∈ oc2.body, V2 (instX (fun _ => none) (fun _ => .o o) a)) →
    ∃ a ∈ oc2.head, V2 (instX (fun _ => none) (fun _ => .o o) a) :=
  fun o => locOG_of_closed (fun _ => id) locOCl2 good2
    (fun oc hoc o _ _ a ha hG => by
      simp only [List.mem_singleton] at hoc; subst hoc; cases o
      simp only [oc2, instX, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | ha
      · exact absurd hG (by simp [IsG])
      · exact Or.inl (by simp [SE2])
      · simp at ha)
    oc2 (by simp) o ⟨.out () (.z 0), by simp [oc2], by simp [OA.guards]⟩

theorem nv_locOG_body : ∀ a ∈ oc2.body, V2 (instX (fun _ => none) (fun _ => .o ()) a) := by
  intro a ha; simp only [oc2, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl <;> simp [V2, instX]

end ContextCalculus.CBAlg.NVGroundAgree
