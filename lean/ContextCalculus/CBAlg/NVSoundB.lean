import ContextCalculus.CBAlg.SoundB
import ContextCalculus.CBAlg.NVEngineLoop

/-!
# Non-vacuity of `SoundB`

* `nv_chain`: a derivation through every new kind of atom.  Ontology
  `A ⊑ ∃R.{o}` (clauses `A(x) → R(x, f(x))`, `A(x) → {o}(f(x))`),
  `{o} ⊑ B`, `∃R.B ⊑ C`; in the context with core `A(x)`: Hyper gives
  `→ {o}(f(x))` and `→ R(x, f(x))`, the Nom rule `→ f(x) ≈ o`, the Eq rewrite
  `→ R(x, o)`; the ground context derives `→ B(o)` from `{o}(o)` and the
  ground instance of `{o} ⊑ B`; Hyper with `z ↦ o` and the delivered `→ B(o)`
  gives `→ C(x)`.  Every clause is valid by the side-clause lemmas, so
  `entailsNom_of_validB` gives `A ⊑ C`.
* `nv_entails_iff`, `nv_not_entails_iff`, `nv_consistent_iff`: the two-way
  readouts on the instance of `NVGroundReal` (every hypothesis holds): `A ⊑ D`
  is read off the clause `→ D(x)` and entailed, `A ⊑ {o}` is neither, and the
  ground context without the empty clause is consistent.
-/

namespace ContextCalculus.CBAlg.NVSoundB

open ContextCalculus.CBAlg ContextCalculus.PropRes ContextCalculus.CBAlg.SyncEq
  ContextCalculus.CBAlg.Redirect ContextCalculus.CBAlg.GroundRules ContextCalculus.CBAlg.GroundSk
  ContextCalculus.CBAlg.EngineLoop ContextCalculus.CBAlg.SoundB

/-! ## A derivation through individual atoms, equality and the ground context -/

abbrev X4 := XB Unit (Fin 4) Unit Unit

abbrev oc1 : OClause Unit (Fin 4) Unit := ⟨[.cx 0], [.out () (.f ())]⟩
abbrev oc2 : OClause Unit (Fin 4) Unit := ⟨[.cx 0], [.cn 3 (.f ())]⟩
abbrev oc3 : OClause Unit (Fin 4) Unit := ⟨[.cx 3], [.cx 1]⟩
abbrev oc4 : OClause Unit (Fin 4) Unit := ⟨[.out () (.z 0), .cn 1 (.z 0)], [.cx 2]⟩
abbrev O4 : List (OClause Unit (Fin 4) Unit) := [oc1, oc2, oc3, oc4]
abbrev nom4 : Unit → Fin 4 := fun _ => 3

abbrev xA : X4 := .a (.l (.cx 0))
abbrev xC : X4 := .a (.l (.cx 2))
abbrev nf : X4 := .a (.l (.cn 3 (.f ())))
abbrev rf : X4 := .a (.l (.out () (.f ())))
abbrev eqf : X4 := .a (.e () ())
abbrev ro : X4 := .a (.ro () ())
abbrev gB : X4 := .a (.g 1 ())
abbrev gN : X4 := .a (.g 3 ())

abbrev KA : Finset X4 := {xA}

theorem v_A : ValidB O4 nom4 KA ⟨∅, {xA}⟩ := validB_unit (Finset.mem_singleton_self _)

theorem v_nf : ValidB O4 nom4 KA ⟨∅, {nf}⟩ :=
  validB_cut xA v_A (inst_validB (oc := oc2) (by simp) (fun _ => .y)) (by decide) (by decide)

theorem v_eq : ValidB O4 nom4 KA ⟨∅, {eqf}⟩ :=
  validB_cut nf v_nf (nomEq_validB O4 (nom := nom4) () ()).1 (by decide) (by decide)

theorem v_rf : ValidB O4 nom4 KA ⟨∅, {rf}⟩ :=
  validB_cut xA v_A (inst_validB (oc := oc1) (by simp) (fun _ => .y)) (by decide) (by decide)

theorem v_ro : ValidB O4 nom4 KA ⟨∅, {ro}⟩ :=
  validB_cut rf v_rf (validB_cut eqf v_eq (eq_out_validB O4 nom4 () () ()).1
    (c := ⟨{rf}, {ro}⟩) (by decide) (by decide)) (by decide) (by decide)

/-- The ground context (core `∅`) derives `→ B(o)`. -/
theorem v_gB : ValidB O4 nom4 ∅ ⟨∅, {gB}⟩ :=
  validB_cut gN (nomSelf_validB O4 ()) (inv_validB (oc := oc3) (by simp) (by decide) ())
    (by decide) (by decide)

theorem v_C : ValidB O4 nom4 KA ⟨∅, {xC}⟩ :=
  validB_cut ro v_ro (validB_cut gB (validB_mono (Finset.empty_subset _) v_gB)
    (inst_validB (oc := oc4) (by simp) (fun _ => .o ())) (c := ⟨{ro}, {xC}⟩) (by decide)
    (by decide)) (by decide) (by decide)

/-- **Non-vacuity of the soundness side**: `A ⊑ C` over the models with
singleton nominals, read off a derivation that uses `f(x) ≈ o`, `R(x, o)` and
a ground atom delivered from the ground context. -/
theorem nv_chain : EntailsNom O4 nom4 0 2 :=
  entailsNom_of_validB v_C (by decide) (by decide)

/-! ## The two-way readouts on the instance of `NVGroundReal` -/

open NVGroundReal in
theorem sound_false : ∀ c ∈ SE false, ValidB O (fun _ => (0 : Fin 3)) {x1} c := by
  have hA : ValidB O (fun _ => (0 : Fin 3)) {x1} ⟨∅, {x1}⟩ :=
    validB_unit (Finset.mem_singleton_self _)
  have hAD : ValidB O (fun _ => (0 : Fin 3)) {x1} ⟨{x1}, {x2}⟩ :=
    validB_weaken (inst_validB (oc := oc) (by simp) (fun _ => .y)) (by decide) (by decide)
  intro c hc
  simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact hA
  · exact hAD
  · exact validB_cut x1 hA hAD (by decide) (by decide)
  · exact validB_weaken (inv_validB (oc := oc) (by simp) (by decide) ()) (by decide) (by decide)

open NVGroundReal in
/-- `A ⊑ D` is read off `→ D(x)` and holds. -/
theorem nv_entails_iff :
    ((∃ c ∈ SE false, c.neg ⊆ {x1} ∧ c.pos ⊆ {x2}) ↔
      EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 2) ∧
      EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 2 := by
  have h := posnom_entails_iff (r := r) (VB := VB) (fun _ _ => Iff.rfl) (e0 := false)
    (Q := 1) (B := 2) (lt := lt false) sound_false nv_posnom_model (good false) (by
      intro c hc hm
      simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp_all [MaxA])
  exact ⟨h, h.1 ⟨⟨∅, {x2}⟩, by simp [SE], by simp, by simp⟩⟩

open NVGroundReal in
/-- `A ⊑ {o}`: no clause, and not entailed. -/
theorem nv_not_entails_iff :
    ((∃ c ∈ SE false, c.neg ⊆ {x1} ∧ c.pos ⊆ {x0}) ↔
      EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 0) ∧
      ¬ EntailsNom O (fun _ : Unit => (0 : Fin 3)) 1 0 := by
  have h := posnom_entails_iff (r := r) (VB := VB) (fun _ _ => Iff.rfl) (e0 := false)
    (Q := 1) (B := 0) (lt := lt false) sound_false nv_posnom_model (good false) (by
      intro c hc hm
      simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp_all [MaxA])
  refine ⟨h, fun hE => ?_⟩
  obtain ⟨c, hc, -, hp⟩ := h.2 hE
  simp only [SE, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp at hp

open NVGroundReal in
/-- The ground context without the empty clause: consistent. -/
theorem nv_consistent_iff :
    (PClause.bot ∉ Sr false ↔ ConsistentNom O (fun _ : Unit => (0 : Fin 3))) ∧
      ConsistentNom O (fun _ : Unit => (0 : Fin 3)) := by
  have h := posnom_consistent_iff () (r := r) (SG := Sr false) (by
      intro c hc
      simp only [Sr, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact validB_hyp _
      · exact validB_hyp _
      · exact validB_hyp _
      · exact validB_weaken (inv_validB (oc := oc) (by simp) (by decide) ()) (by decide)
          (by decide))
    (fun _ => ⟨nv_posnom_model.1, nv_posnom_model.2.1⟩)
  exact ⟨h, h.1 (by decide)⟩

end ContextCalculus.CBAlg.NVSoundB
