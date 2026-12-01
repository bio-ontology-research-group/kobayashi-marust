import ContextCalculus.CBAlg.GroundPush
import ContextCalculus.CBAlg.NVGroundRoot

/-!
# Non-vacuity of the root side from KM's r-Succ rule (`GroundPush`)

Atoms `0 = B(o)`, `1 = C(o)`, ordered `B(o) < C(o)`; one individual `o`,
announced; the receiver pushed nothing.  Ground clauses `e = → B(o)`,
`c = B(o) → C(o)` and their Join resolvent `r = → C(o)`.  The receiver holds
`→ B(o)` and `→ C(o)`, i.e. the clauses it got verbatim, so the exchange
cut covers both of its maximal ground atoms and KM pushes neither.

* `nv_root_ground_rsucc`: every hypothesis of `root_ground_rsucc` holds,
  `PushOK` does not (`B(o)` is true, in the body of `c`, and not pushed), and
  the conclusion gives a model of the ground clauses agreeing with the
  receiver.  So `root_ground_rsucc` applies to a state `root_ground` does not
  cover.
* `nv_rsucc_needed`: on the instance of `NVGroundRoot.nv_push_needed` (where no
  model of the ground clauses agrees with the receiver) the r-Succ closure
  fails: the receiver's `→ C(o)` is neither pushed nor covered.
-/

namespace ContextCalculus.CBAlg.NVGroundPush

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRoot ContextCalculus.CBAlg.GroundPush ContextCalculus.CBAlg.Redirect

def e : PClause (Fin 2) := ⟨∅, {0}⟩
def c : PClause (Fin 2) := ⟨{0}, {1}⟩
def r : PClause (Fin 2) := ⟨∅, {1}⟩

def SG : Finset (PClause (Fin 2)) := {e, c, r}
def SQ : Finset (PClause (Fin 2)) := {e, r}

def inds : Fin 2 → Finset Unit := fun _ => {()}
def A : Unit → Prop := fun _ => True
def P : Fin 2 → Prop := fun _ => False
def ltN : Fin 2 → Fin 2 → Prop := fun a b => a < b
def eqL : Fin 2 → Prop := fun _ => False
def J : Fin 2 → Prop := fun _ => True

instance : DecidableRel ltN := fun a b => inferInstanceAs (Decidable (a < b))

theorem ann_all (a : Fin 2) : Ann A inds a := fun _ _ => trivial

theorem join_SG : JoinCl ltN SG := by
  unfold JoinCl MaxA ltN Tautological Strengthens PropRes.resolvent
  decide

theorem deliver_SG : KMDeliver A inds P id SG SQ := by
  intro d hd _ hneg
  simp only [SG, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨e, by decide, by simp [Strengthens, mapC, e]⟩
  · exact (hneg 0 (by decide)).elim
  · exact ⟨r, by decide, by simp [Strengthens, mapC, r]⟩

theorem rsucc_SQ : RSuccPushCl ltN ltN eqL A inds P id SG SQ := by
  intro d hd a _ hmax
  right; right
  simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · have ha : a = 0 := by simpa [e] using hmax.1
    subst ha
    refine ⟨e, by decide, ⟨by decide, by decide⟩, by simp [e], by simp [e], by simp [e],
      fun b _ => ann_all b⟩
  · have ha : a = 1 := by simpa [r] using hmax.1
    subst ha
    refine ⟨r, by decide, ⟨by decide, by decide⟩, by simp [r], by simp [r], by simp [r],
      fun b _ => ann_all b⟩

theorem nv_root_ground_rsucc :
    JoinCl ltN SG ∧ KMDeliver A inds P id SG SQ ∧ RSuccPushCl ltN ltN eqL A inds P id SG SQ ∧
      (∀ d ∈ SQ, d.sat J) ∧
      (∀ d ∈ SG, ∀ a ∈ d.neg, Ann A inds a → J (id a) → SuppA ltN SQ J (id a)) ∧
      ¬ PushOK A inds P id SG J ∧
      ∃ G : Fin 2 → Prop, (∀ d ∈ SG, d.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ J (id a)) := by
  have hJ : ∀ d ∈ SQ, d.sat J := by
    intro d hd _
    simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨0, by simp [e], trivial⟩
    · exact ⟨1, by simp [r], trivial⟩
  have hsupp : ∀ d ∈ SG, ∀ a ∈ d.neg, Ann A inds a → J (id a) → SuppA ltN SQ J (id a) := by
    intro d hd a ha _ _
    simp only [SG, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · simp [e] at ha
    · have : a = 0 := by simpa [c] using ha
      subst this
      exact ⟨e, by decide, ⟨by decide, by decide⟩, by simp [e], by simp [e]⟩
    · simp [r] at ha
  refine ⟨join_SG, deliver_SG, rsucc_SQ, hJ, hsupp, fun h => h c (by decide) 0 (by decide)
    (ann_all 0) trivial, ?_⟩
  exact root_ground_rsucc ltN (fun a h => lt_irrefl a h) (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (inds := inds) (fun _ _ _ => subset_refl _) (eqL := eqL) Function.injective_id join_SG
    deliver_SG rsucc_SQ hJ hsupp (fun _ h _ => h)

/-- On the instance where no model of the ground clauses agrees with the
receiver (`NVGroundRoot.nv_push_needed`), KM's r-Succ closure fails: the
receiver's maximal `C(o)` is neither pushed, nor blocked, nor covered. -/
theorem nv_rsucc_needed (ltq : Fin 3 → Fin 3 → Prop) (hirr : ∀ a, ¬ ltq a a) :
    ¬ RSuccPushCl NVGroundRoot.ltN ltq (fun _ => False) NVGroundRoot.A NVGroundRoot.inds
      NVGroundRoot.P id NVGroundRoot.SG NVGroundRoot.SQ' := by
  intro h
  have hmax : MaxA ltq (⟨∅, {1}⟩ : PClause (Fin 3)) 1 :=
    ⟨by simp, fun b hb => by simp at hb; subst hb; exact hirr _⟩
  rcases h ⟨∅, {1}⟩ (by decide) 1
      (fun o ho => by simp [NVGroundRoot.inds] at ho; exact ho) (by simpa using hmax) with
    hP | ⟨b, hb, hbn, hbp⟩ | ⟨e', he, hme, hep, -, -, -⟩
  · exact hP
  · simp only [NVGroundRoot.SQ', Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · have := hbp 0 (by simp [NVGroundRoot.c4]); simp at this
    · have := hbp 1 (by simp); simp at this
  · simp only [NVGroundRoot.SG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · have := hep (Finset.mem_image_of_mem id (show (0 : Fin 3) ∈ NVGroundRoot.c1.pos by
        simp [NVGroundRoot.c1])); simp at this
    · simp [NVGroundRoot.c2, MaxA] at hme
    · simp [NVGroundRoot.c3, MaxA] at hme
    · simp [NVGroundRoot.c4, MaxA] at hme

end ContextCalculus.CBAlg.NVGroundPush
