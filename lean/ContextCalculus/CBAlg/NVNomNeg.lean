import ContextCalculus.CBAlg.NomNeg

/-!
# Non-vacuity of the theorems for negative nominals

Individuals `a = false`, `o = true`; class names `none` and the nominal
names `some i`; one role `r`.

* `nv_nom_bot`: `∃r.{o} ⊑ ⊥` with `r(a, o)` is inconsistent, so by
  `km_nom_run_consistent` the ground context of the engine's run on KM's
  clauses (without DL8, with DL7 `→ __nom__o(o)`) holds the empty clause;
* `nv_nom_free`: the same axiom with `r(a, a)` is consistent, so the ground
  context does not hold the empty clause;
* `nv_neg_bot`: `r(a, o)` with the negative assertion `¬r(a, o)`: the
  ground context holds the empty clause (KM's guard clause).
-/

namespace ContextCalculus.CBAlg.NVNomNeg

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontABox Ground GroundSRI NomNeg

attribute [local irreducible] Ground.gsaturate Ground.grun

abbrev nom : Bool → Option Bool := some
abbrev S : List Bool := [true]
abbrev S2 : List Bool := [false, true]
abbrev O1 : List (Axiom (Option Bool) Unit) := [.sub (.ex (.name ()) (.atom (some true))) .bot]
abbrev Ab1 : ABox (Option Bool) Unit Bool := ⟨[], [(.name (), false, true)]⟩
abbrev Ab2 : ABox (Option Bool) Unit Bool := ⟨[], [(.name (), false, false)]⟩
abbrev intro0 : Concept (Option Bool) Unit → Bool := fun _ => false

theorem inj : Function.Injective nom := Option.some_injective _

theorem cov : Covers O1 [] := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem ncov : NegCover intro0 O1 := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; trivial

theorem abok (Ab : ABox (Option Bool) Unit Bool) (h : Ab.cas = [])
    (hr : ∀ p ∈ Ab.ras, p.1 = .name ()) : ABoxOK [] Ab :=
  ⟨by simp [h], fun p hp => by rw [hr p hp]; trivial⟩

theorem src (Ab : ABox (Option Bool) Unit Bool) (h : Ab.cas = []) (T : List Bool)
    (negs : List (Unit × Bool × Bool)) (hn : ∀ p ∈ negs, p.2.1 ∈ T ∧ p.2.2 ∈ T) :
    SrcNeg nom T O1 Ab negs := by
  refine ⟨fun ax hax => ?_, by simp [h], hn⟩
  simp only [List.mem_singleton] at hax; subst hax
  exact ⟨trivial, trivial⟩

theorem incons1 : ¬ DConsistentN nom S O1 Ab1 [] := by
  rintro ⟨D, I, ind, ⟨hM, -, hr⟩, hN, -⟩
  have h1 : I.role () (ind false) (ind true) := hr _ (List.mem_singleton_self _)
  exact hM _ (List.mem_singleton_self _) (ind false)
    ⟨ind true, h1, (hN true (List.mem_singleton_self _) _).2 rfl⟩

theorem cons2 : DConsistentN nom S O1 Ab2 [] := by
  refine ⟨Bool, ⟨fun A d => match A with | some o => d = o | none => False,
    fun _ d e => d = false ∧ e = false⟩, id, ⟨?_, fun p hp => by simp at hp, ?_⟩, ?_, ?_⟩
  · intro ax hax; simp only [List.mem_singleton] at hax; subst hax
    rintro d ⟨e, ⟨-, rfl⟩, h⟩; exact Bool.false_ne_true h
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
  · intro o ho d; simp only [List.mem_singleton] at ho; subst ho; exact Iff.rfl
  · intro p hp; simp at hp

theorem incons3 : ¬ DConsistentN nom S2 [] Ab1 [((), false, true)] := by
  rintro ⟨D, I, ind, ⟨-, -, hr⟩, -, hn⟩
  exact hn _ (List.mem_singleton_self _) (hr _ (List.mem_singleton_self _))

theorem cov0 : Covers ([] : List (Axiom (Option Bool) Unit)) [] := fun _ h => by simp at h
theorem ncov0 : NegCover intro0 [] := fun _ h => by simp at h

variable {L : List (OClause (FSym (Option Bool) Unit) (CSym (Option Bool) Unit) (RSym Unit))}
  {Af : List (GA (FSym (Option Bool) Unit) (CSym (Option Bool) Unit) (RSym Unit) Bool)}
  (fr : FinOf (symsF L) → ℕ) (rr : FinOf (symsRG L Af) → ℕ)
  (bwd fwd : FinOf (symsRG L Af) → Bool)

/-- **The run on `∃r.{o} ⊑ ⊥`, `r(a, o)` holds the empty clause in its ground
context.** -/
theorem nv_nom_bot (hL : L = trTN nom intro0 O1 [] Ab1 []) (hAf : Af = trAN nom S Ab1) :
    PClause.bot ∈ (kmGRun L Af (namesN (Option Bool) Unit) fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  exact incons1 ((km_nom_run_consistent hL hAf inj cov ncov (abok Ab1 rfl (by simp))
    (src Ab1 rfl S [] (by simp)) (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- **With `r(a, a)` instead the ground context stays free of the empty
clause.** -/
theorem nv_nom_free (hL : L = trTN nom intro0 O1 [] Ab2 []) (hAf : Af = trAN nom S Ab2) :
    PClause.bot ∉ (kmGRun L Af (namesN (Option Bool) Unit) fr rr bwd fwd (fun _ _ => False)).1 :=
  (km_nom_run_consistent hL hAf inj cov ncov (abok Ab2 rfl (by simp)) (src Ab2 rfl S [] (by simp))
    (fun _ h => h) (fun _ _ _ h _ => h)).1 cons2

/-- **A negative role assertion against its role assertion: the empty
clause.** -/
theorem nv_neg_bot (hL : L = trTN nom intro0 [] [] Ab1 [((), false, true)])
    (hAf : Af = trAN nom S2 Ab1) :
    PClause.bot ∈ (kmGRun L Af (namesN (Option Bool) Unit) fr rr bwd fwd (fun _ _ => False)).1 := by
  by_contra h
  exact incons3 ((km_nom_run_consistent hL hAf inj cov0 ncov0 (abok Ab1 rfl (by simp))
    ⟨fun _ h => by simp at h, by simp, by simp⟩ (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- **`DifferentIndividuals(a, o)` next to the consistent example: still
consistent, read off the same run.** -/
theorem nv_diff_free (hL : L = trTN nom intro0 O1 [] Ab2 []) (hAf : Af = trAN nom S Ab2) :
    PClause.bot ∉ (kmGRun L Af (namesN (Option Bool) Unit) fr rr bwd fwd (fun _ _ => False)).1 :=
  (km_nomD_run_consistent hL hAf inj cov ncov (abok Ab2 rfl (by simp)) (src Ab2 rfl S [] (by simp))
    (diffs := [(false, true)]) (by simp) (fun _ h => h) (fun _ _ _ h _ => h)).1
    ((diff_consistent_iff inj (src Ab2 rfl S [] (by simp)) (by simp)).2 cons2)

end ContextCalculus.CBAlg.NVNomNeg
