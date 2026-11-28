import ContextCalculus.CBAlg.GroundSk

/-!
# Non-vacuity of `GroundSk`: the clause `→ r(x, o) ∨ B(o')`

Two individuals `o = 0 < o' = 1`, one concept `B`, one role `r`.  A
successor (child) holds `→ r(x, o) ∨ B(o')` (with `B(o')` maximal in KM's
term-major order) and `→ r(x, o)` (what Join with the ground context's
`B(o') → ⊥` derives from it); the parent holds their Pred images
`→ r(f(x), o) ∨ B(o')`, `→ r(f(x), o)` and the ground clause `B(o') → ⊥`.
The rank is term-major (atoms over `f(x)` above all others), so

* `nv_old_not_lower`: the old interface `IfcX` is not a lower set (`r(x, o)`
  lies below `B(o')`), so `GroundAgree.ground_forest` does not apply;
* `nv_root_forestB`: every hypothesis of `root_forestB` holds, and the child
  reads `r(x, o)` true (from the parent's `r(f(x), o)`) and `B(o')` false;
* `nv_no_supp_c1`: the first child clause does not support `r(x, o)` (its
  maximal atom is `B(o')`): the support has to come from the second clause,
  which is the `deliver` obligation for `R(x, o)` interface atoms.
-/

namespace ContextCalculus.CBAlg.NVGroundSk

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.SyncEq ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundAgree
  ContextCalculus.CBAlg.GroundRoot ContextCalculus.CBAlg.GroundSk

abbrev XBn := XB Unit Unit Unit (Fin 2)

/-- An injective code, ordered by term level within the non-Skolem atoms
(`g o`, `ro o`, `ri o` grouped by `o`). -/
def code : XBn → ℕ
  | .a (.l (.cx _)) => 0
  | .a (.l (.cn _ .y)) => 1
  | .a (.l (.cn _ (.f _))) => 2
  | .a (.l (.out _ .y)) => 3
  | .a (.l (.out _ (.f _))) => 4
  | .a (.l (.inn _ .y)) => 5
  | .a (.l (.inn _ (.f _))) => 6
  | .a (.g _ o) => 7 + 3 * o.val
  | .a (.ro _ o) => 8 + 3 * o.val
  | .a (.ri _ o) => 9 + 3 * o.val
  | .a (.e _ o) => 13 + o.val
  | .so _ _ o => 15 + o.val
  | .si _ _ o => 17 + o.val

theorem code_inj : Function.Injective code := by
  intro a b h
  rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ |
      ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;>
    rcases b with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ |
      ⟨_, b⟩) | ⟨_, _, b⟩ | ⟨_, _, b⟩ <;>
    simp only [code] at h <;> (try omega) <;> (try (congr; omega)) <;> rfl

open Classical in
/-- Term-major rank: Skolem atoms above everything else. -/
noncomputable def rk : XBn → ℕ := fun a => (if SkB a then 100 else 0) + code a

theorem code_lt (a : XBn) : code a < 100 := by
  rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ |
      ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;> simp only [code] <;> omega

theorem rk_inj : Function.Injective rk := by
  intro a b h
  have ha := code_lt a; have hb := code_lt b
  simp only [rk] at h
  split_ifs at h <;> first | omega | exact code_inj (by omega)

theorem rk_tm : TermMajor rk := by
  intro a b ha hb
  have := code_lt a
  simp only [rk, if_pos hb, if_neg ha]; omega

def lt : XBn → XBn → Prop := fun a b => rk a < rk b

abbrev ro0 : XBn := .a (.ro () 0)
abbrev g1 : XBn := .a (.g () 1)
abbrev so0 : XBn := .so () () 0

abbrev c1 : PClause XBn := ⟨∅, {ro0, g1}⟩
abbrev c2 : PClause XBn := ⟨∅, {ro0}⟩
abbrev p1 : PClause XBn := ⟨∅, {so0, g1}⟩
abbrev p2 : PClause XBn := ⟨∅, {so0}⟩
abbrev p3 : PClause XBn := ⟨{g1}, ∅⟩

def SEc : Finset (PClause XBn) := {c1, c2}
def SEp : Finset (PClause XBn) := {p1, p2, p3}

/-- The tree: `false` is the root (the query element), `true` its child. -/
def par : Bool → Option (Bool × Unit) := fun e => if e then some (false, ()) else none
def dep : Bool → ℕ := fun e => if e then 1 else 0
def SE : Bool → Finset (PClause XBn) := fun e => if e then SEc else SEp

def J : XBn → Prop := fun a => a = so0
def G : Unit → Fin 2 → Prop := fun _ _ => False

noncomputable def V : Bool → XBn → Prop := fun e =>
  if e then ItrueOver rk SEc IfcB (childValB () (rootVB G J)) else rootVB G J

theorem rk_ro0_g1 : rk ro0 < rk g1 := by simp [rk, SkB, code]

/-- The old interface is not a lower set of this term-major rank. -/
theorem nv_old_not_lower : ¬ LowerSet rk (IfcXB : XBn → Prop) :=
  fun hl => hl g1 ro0 trivial rk_ro0_g1

theorem nv_no_supp_c1 : ¬ MaxA lt c1 ro0 :=
  fun h => h.2 g1 (by simp) rk_ro0_g1

theorem goodJ : GoodG IsGB lt SEp J := by
  refine ⟨fun c hc => ?_, fun a ha _ => ?_⟩
  · simp only [SEp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact fun _ => ⟨so0, by simp, rfl⟩
    · exact fun _ => ⟨so0, by simp, rfl⟩
    · intro h; exact absurd (h g1 (by simp)) (by simp [J])
  · have : a = so0 := ha
    subst this
    exact ⟨p2, by simp [SEp], ⟨by simp, fun b hb => by
      simp at hb; subst hb; exact lt_irrefl _⟩, by simp, by simp⟩

theorem upB_so0 (a : XBn) (hI : IfcB a) (h : upB () a = so0) : a = ro0 := by
  rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ |
      ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;> simp_all [upB, up, IfcB]

theorem nv_root_forestB :
    (∀ e, GoodG IsGB lt (SE e) (V e) ∧ (∀ B o, V e (.a (.g B o)) ↔ G B o) ∧
      ∀ p i, par e = some (p, i) → ∀ a, IfcB a → (V e a ↔ V p (upB i a))) ∧
    V true ro0 ∧ ¬ V true g1 := by
  classical
  have hcV : ∀ a, IfcB a → (V true a ↔ rootVB G J (upB () a)) := fun a ha => by
    simp only [V, if_true]; exact ItrueOver_of_V rk SEc IfcB _ ha
  have hmain := root_forestB false dep par (by
      intro e p i h; cases e <;> simp [par] at h; obtain ⟨rfl, -⟩ := h; simp [dep])
    (fun e h => by cases e <;> simp_all [par])
    SE (fun _ => ∅) (fun _ => lt) (fun _ => rk) V J G (A := fun _ => True)
    goodJ (fun _ _ _ _ _ => trivial) (fun B o _ => by simp [G, J])
    (by simp [V]) (fun _ a => lt_irrefl (rk a))
    (fun e p i h => by
      cases e <;> simp [par] at h; obtain ⟨rfl, -⟩ := h; cases i; simp [V, SE])
    (fun _ _ _ _ => rk_inj) (fun _ _ _ _ => rk_tm) (fun _ _ _ _ _ _ _ h => h)
    (fun e p i h => by
      cases e <;> simp [par] at h
      intro c hc a ha
      simp only [SE, if_true, SEc, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp at ha)
    (fun e p i h => by
      cases e <;> simp [par] at h; obtain ⟨rfl, -⟩ := h
      intro c hc _ prem _
      simp only [SE, if_true, SEc, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨p1, by simp [SE, SEp], by simp [resA], by simp [resA, upB]⟩
      · exact ⟨p2, by simp [SE, SEp], by simp [resA], by simp [resA, upB]⟩)
    (fun _ _ _ _ a ha => by simp at ha)
    (fun e p i h a hI hg hVa => by
      cases e <;> simp [par] at h; obtain ⟨rfl, -⟩ := h
      have h1 := (hcV a hI).1 hVa
      have hng : ¬ IsGB (upB () a) := by
        intro hg'; exact hg (by
          rcases a with ((_ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩) | ⟨_, a⟩ | ⟨_, a⟩ |
            ⟨_, a⟩ | ⟨_, a⟩) | ⟨_, _, a⟩ | ⟨_, _, a⟩ <;> simp_all [upB, up, IsGB])
      simp only [rootVB, if_neg hng, J] at h1
      obtain rfl := upB_so0 a hI h1
      refine ⟨c2, by simp [SE, SEc], ⟨by simp, fun b hb => by
        simp at hb; subst hb; exact lt_irrefl _⟩, by simp, by simp⟩)
  refine ⟨hmain, ?_, ?_⟩
  · rw [hcV ro0 trivial]; simp [rootVB, IsGB, upB, J]
  · rw [hcV g1 trivial]; simp [rootVB, IsGB, upB, G]

end ContextCalculus.CBAlg.NVGroundSk
