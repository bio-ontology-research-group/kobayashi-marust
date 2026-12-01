import ContextCalculus.CBAlg.GroundRoot

/-!
# Non-vacuity of the root side (`GroundRoot`)

Atoms `0 = B(o)`, `1 = C(o)`, `2 = D(p)`; individuals `0 = o`, `1 = p`; the
receiver (the query context) announced `o` only and pushed nothing.  The
ground clauses are `→ B(o) ∨ D(p)`, `D(p) → ⊥`, `C(o) → ⊥` and their Join
resolvent `→ B(o)`.  KM delivers `→ B(o)` (inside the interface, empty body),
not `→ B(o) ∨ D(p)` (it mentions `p`) and not `C(o) → ⊥` (its body atom was
not pushed).

* `nv_root_ground`: the query clause set `{→ B(o)}` with its model meets
  every hypothesis of `root_ground`, and the ground clauses have a model that
  agrees with it on `o`.
* `nv_push_needed`: a receiver that also holds `→ C(o)` meets `KMDeliver`
  but not `PushOK`, and no model of the ground clauses agrees with it on `o`:
  the push condition cannot be dropped.
-/

namespace ContextCalculus.CBAlg.NVGroundRoot

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.Exchange
  ContextCalculus.CBAlg.GroundRoot ContextCalculus.CBAlg.Redirect

def c1 : PClause (Fin 3) := ⟨∅, {0, 2}⟩
def c2 : PClause (Fin 3) := ⟨{2}, ∅⟩
def c3 : PClause (Fin 3) := ⟨{1}, ∅⟩
def c4 : PClause (Fin 3) := ⟨∅, {0}⟩

def SG : Finset (PClause (Fin 3)) := {c1, c2, c3, c4}
def SQ : Finset (PClause (Fin 3)) := {c4}
def SQ' : Finset (PClause (Fin 3)) := {c4, ⟨∅, {1}⟩}

def inds : Fin 3 → Finset (Fin 2) := fun a => if a = 2 then {1} else {0}
def A : Fin 2 → Prop := fun o => o = 0
def P : Fin 3 → Prop := fun _ => False
def ltN : Fin 3 → Fin 3 → Prop := fun _ _ => False

instance : DecidableRel ltN := fun _ _ => isFalse id

theorem join_SG : JoinCl ltN SG := by
  unfold JoinCl MaxA ltN Tautological Strengthens PropRes.resolvent
  decide

theorem deliver_SG {S : Finset (PClause (Fin 3))} (h : c4 ∈ S) :
    KMDeliver A inds P id SG S := by
  intro c hc hall hneg
  simp only [SG, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact absurd (hall 2 (by decide) 1 (by decide)) (by simp [A])
  · exact absurd (hall 2 (by decide) 1 (by decide)) (by simp [A])
  · exact (hneg 1 (by decide)).elim
  · exact ⟨c4, h, by simp [Strengthens, mapC, c4]⟩

theorem nv_root_ground :
    KMDeliver A inds P id SG SQ ∧ PushOK A inds P id SG (fun a => a = 0) ∧
      (∀ d ∈ SQ, d.sat (fun a => a = 0)) ∧
      ∃ G : Fin 3 → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ a = 0) := by
  have hdel := deliver_SG (S := SQ) (by decide)
  have hpush : PushOK A inds P id SG (fun a => a = 0) := by
    intro c hc a ha _ hJ
    simp only [SG, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [c1, c2, c3, c4] at ha <;> subst ha <;>
      simp_all
  have hJ : ∀ d ∈ SQ, d.sat (fun a : Fin 3 => a = 0) := by
    intro d hd
    simp only [SQ, Finset.mem_singleton] at hd
    subst hd
    exact fun _ => ⟨0, by simp [c4], rfl⟩
  exact ⟨hdel, hpush, hJ, root_ground ltN (fun _ h => h) (fun _ _ _ h _ => h)
    (inds := inds) (fun _ _ h => h.elim) join_SG hdel hpush hJ⟩

theorem nv_push_needed :
    KMDeliver A inds P id SG SQ' ∧ (∀ d ∈ SQ', d.sat (fun a : Fin 3 => a ≠ 2)) ∧
      ¬ PushOK A inds P id SG (fun a => a ≠ 2) ∧
      ¬ ∃ G : Fin 3 → Prop, (∀ c ∈ SG, c.sat G) ∧ ∀ a, Ann A inds a → (G a ↔ a ≠ 2) := by
  refine ⟨deliver_SG (by decide), ?_, ?_, ?_⟩
  · intro d hd
    simp only [SQ', Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact fun _ => ⟨0, by simp [c4], by decide⟩
    · exact fun _ => ⟨1, by simp, by decide⟩
  · intro h
    exact h c3 (by decide) 1 (by decide) (fun o ho => by simp [inds] at ho; exact ho)
      (by decide)
  · rintro ⟨G, hG, hagree⟩
    have h1 : G 1 := (hagree 1 (fun o ho => by simp [inds] at ho; exact ho)).2 (by decide)
    obtain ⟨b, hb, _⟩ := hG c3 (by decide) (fun b hb => by
      simp [c3] at hb; subst hb; exact h1)
    simp [c3] at hb

end ContextCalculus.CBAlg.NVGroundRoot
