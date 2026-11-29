import ContextCalculus.CBAlg.AtLeastNomNeg
import ContextCalculus.CBAlg.NVAtLeastGround

/-!
# Non-vacuity of the at-least theorems with nominals of negative polarity

`A ⊑ ¬{o}`, `A ⊑ ≥ 2 r.B`, ABox `A(o)` (`A = 0`, `B = 1`, `__nom__o = 3`):

* `nv_atlN_src`: every source hypothesis of `km_atlN_run_consistent` holds;
* `nv_atlN_inconsistent`: with the nominal semantics the ontology is
  inconsistent, so (`nv_atlN_bot`) the ground context of the engine's run on
  KM's clauses without DL8 and without the inequation clause, with DL7, holds
  the empty clause;
* `nv_dl7_needed`: without the DL7 assertion the ontology is consistent, so
  `abN` is needed.
-/

namespace ContextCalculus.CBAlg.AtLeastNomNeg.NV

open ContextCalculus.PropRes ContextCalculus.CBAlg Front FrontQ FrontCard EqGlobal FrontSRIQ FrontQG
  FrontABox AboxSep Ground GroundSRI NomNeg AtLeastGround AtLeastNomNeg AtLeastGround.NV

attribute [local irreducible] Ground.gsaturate Ground.grun

abbrev mX : List (CAxG (Fin 4) Unit) := [.atLeast 2 (.atom 0) (.name ()) (.atom 1)]
abbrev mAb : ABox (Fin 4) Unit Unit := ⟨[(.atom 0, ())], []⟩
abbrev mO : List (Axiom (Fin 4) Unit) := [.sub (.atom 0) (.not (.atom 3))]
abbrev mNom : Unit → Fin 4 := fun _ => 3
abbrev mIntro : Concept (Fin 4) Unit → Bool := fun _ => false

theorem m_inj : Function.Injective mNom := fun _ _ _ => rfl

theorem m_src : SrcAtlNeg mNom [()] mO mX mAb := by
  refine ⟨fun ax hax => ?_, fun ax hax => ?_, fun p hp => ?_⟩
  · simp only [List.mem_singleton] at hax; subst hax
    exact ⟨trivial, trivial⟩
  · simp only [List.mem_singleton] at hax; subst hax
    refine ⟨trivial, ?_⟩
    show ¬ NomName mNom [()] 1
    rintro ⟨_, _, h⟩; exact absurd h (by simp [mNom])
  · simp only [List.mem_singleton] at hp; subst hp
    show ¬ NomName mNom [()] 0
    rintro ⟨_, _, h⟩; exact absurd h (by simp [mNom])

theorem m_atl : AtLeastOnly mX := by
  intro ax hax; simp only [List.mem_singleton] at hax; exact ⟨_, _, _, _, hax⟩

theorem m_cov : Covers mO [] := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩

theorem m_neg : NegCover mIntro mO := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; trivial

theorem m_cg : ∀ ax ∈ mX, CovG [] ax := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial, trivial⟩

theorem m_ng : ∀ ax ∈ mX, NegG mIntro ax := by
  intro ax hax; simp only [List.mem_singleton] at hax; subst hax; exact ⟨trivial, trivial⟩

theorem m_ab : ABoxOK ([] : List Unit) mAb := by
  refine ⟨fun p hp => ?_, fun p hp => by simp at hp⟩
  simp only [List.mem_singleton] at hp; subst hp; trivial

theorem nv_atlN_src : Function.Injective mNom ∧ SrcAtlNeg mNom [()] mO mX mAb ∧ AtLeastOnly mX ∧
    Covers mO [] ∧ NegCover mIntro mO ∧ (∀ ax ∈ mX, CovG [] ax) ∧ (∀ ax ∈ mX, NegG mIntro ax) ∧
    ABoxOK ([] : List Unit) mAb :=
  ⟨m_inj, m_src, m_atl, m_cov, m_neg, m_cg, m_ng, m_ab⟩

/-- With the nominal semantics the example is inconsistent. -/
theorem nv_atlN_inconsistent :
    ¬ ∃ (D : Type) (I : DInterp (Fin 4) Unit D) (ind : Unit → D), SModelN mNom [()] I ind mO mX mAb := by
  rintro ⟨D, I, ind, hI, hN⟩
  have hA : I.conc 0 (ind ()) := hI.2.1 _ (List.mem_singleton_self _)
  have hO := hI.1.1.1 _ (List.mem_singleton_self _) (ind ()) hA
  exact hO ((hN () (List.mem_singleton_self _) (ind ())).2 rfl)

/-- **The run holds the empty clause in its ground context.** -/
theorem nv_atlN_bot :
    PClause.bot ∈ (kmGRun (dropNe (trQA mIntro mO [] mX (abN mNom [()] mAb))) (trAQ (abN mNom [()] mAb))
      (namesE (Fin 4) Unit) (fun _ => 0) (fun _ => 0) (fun _ => false) (fun _ => false)
      (fun _ _ => False)).1 := by
  by_contra h
  exact nv_atlN_inconsistent ((km_atlN_run_consistent rfl rfl m_inj m_src m_atl m_cov m_neg m_cg m_ng
    m_ab (fun _ h => h) (fun _ _ _ h _ => h)).2 h)

/-- Without DL7 the example is consistent: `__nom__o` empty, `o` with two
`r`-successors in `B`. -/
theorem nv_dl7_needed : SGConsistentA mO mX ⟨[], []⟩ mAb [] := by
  refine ⟨Fin 3, ⟨fun A d => (A = 0 ∧ d = 0) ∨ (A = 1 ∧ d ≠ 0), fun _ d e => d = 0 ∧ e ≠ 0⟩,
    fun _ => 0, ⟨⟨⟨fun ax hax => ?_, fun ax hax => ?_⟩, rmodel_nil _⟩, fun p hp => ?_,
    fun p hp => by simp at hp, fun t ht => by cases ht⟩⟩
  · simp only [List.mem_singleton] at hax; subst hax
    intro d _; simp [gext]
  · simp only [List.mem_singleton] at hax; subst hax
    intro d hd
    simp only [ext] at hd
    rcases hd with ⟨-, rfl⟩ | ⟨h, _⟩
    · refine ⟨fun i => if i.val = 0 then 1 else 2, ?_, fun i => ?_⟩
      · intro i j h
        apply Fin.ext
        have := i.isLt; have := j.isLt
        by_cases a : i.val = 0 <;> by_cases b : j.val = 0 <;> simp [a, b] at h ⊢ <;> omega
      · by_cases a : i.val = 0 <;> simp [a, evalR, ext]
    · exact absurd h (by decide)
  · simp only [List.mem_singleton] at hp; subst hp
    simp [gext]

end ContextCalculus.CBAlg.AtLeastNomNeg.NV
