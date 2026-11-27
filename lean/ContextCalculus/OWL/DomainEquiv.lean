import ContextCalculus.OWL.Semantics
import Mathlib.Data.Fintype.EquivFin

/-!
# Changing the object domain by a bijection

All OWL class expressions and axioms retain their meaning under an isomorphism
of object domains. The datatype map and data domain stay fixed. In particular,
cardinality restrictions count distinct objects, and no unique-name assumption
is introduced for individuals.
-/

namespace ContextCalculus.OWL

variable {D : DatatypeMap} {α β : Type}

/-- Pull an interpretation back along an object-domain equivalence. -/
def Interp.reindex (I : Interp D α) (e : β ≃ α) : Interp D β where
  cls a x := I.cls a (e x)
  role r x y := I.role r (e x) (e y)
  ind a := e.symm (I.ind a)
  dprop p x v := I.dprop p (e x) v
  dtype := I.dtype

theorem atLeast_reindex (e : β ≃ α) (n : Nat) (P : α → Prop) :
    AtLeast n (fun x => P (e x)) ↔ AtLeast n P := by
  constructor
  · rintro ⟨l, hnd, hlen, h⟩
    refine ⟨l.map e, hnd.map e.injective, by simpa using hlen, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx
  · rintro ⟨l, hnd, hlen, h⟩
    refine ⟨l.map e.symm, hnd.map e.symm.injective, by simpa using hlen, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simpa using h x hx

theorem atMost_reindex (e : β ≃ α) (n : Nat) (P : α → Prop) :
    AtMost n (fun x => P (e x)) ↔ AtMost n P := by
  constructor
  · intro h l hnd hp
    have hm := h (l.map e.symm) (hnd.map e.symm.injective) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      simpa using hp x hx)
    simpa using hm
  · intro h l hnd hp
    have hm := h (l.map e) (hnd.map e.injective) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hp x hx)
    simpa using hm

namespace Interp

variable (I : Interp D α) (e : β ≃ α)

@[simp] theorem reindex_prop (r : ObjProp) (x y : β) :
    (I.reindex e).prop r x y ↔ I.prop r (e x) (e y) := by
  cases r <;> rfl

@[simp] theorem reindex_dp (p : DataProp) (x : β) (v : D.Val) :
    (I.reindex e).dp p x v ↔ I.dp p (e x) v := by
  cases p <;> rfl

@[simp] theorem reindex_drExt (r : DataRange) (v : D.Val) :
    (I.reindex e).drExt r v ↔ I.drExt r v := Iff.rfl

@[simp] theorem reindex_ext : ∀ (c : ClassExpr) (x : β),
    (I.reindex e).ext c x ↔ I.ext c (e x)
  | .cls _, _ | .thing, _ | .nothing, _ => by simp only [ext, reindex]
  | .and cs, x => by
      simp only [ext]
      exact forall_congr' fun c => forall_congr' fun _ => reindex_ext c x
  | .or cs, x => by
      simp only [ext]
      exact exists_congr fun c => exists_congr fun _ => reindex_ext c x
  | .not c, x => by simp only [ext, reindex_ext c x]
  | .some r c, x => by
      simp only [ext, reindex_prop, reindex_ext c]
      exact (e.surjective.exists (p := fun y => I.prop r (e x) y ∧ I.ext c y)).symm
  | .all r c, x => by
      simp only [ext, reindex_prop, reindex_ext c]
      exact (e.surjective.forall (p := fun y => I.prop r (e x) y → I.ext c y)).symm
  | .oneOf inds, x => by
      simp only [ext, reindex]
      exact exists_congr fun a => and_congr_right fun _ =>
        ⟨fun h => by rw [h, e.apply_symm_apply], fun h => e.injective (by simpa using h)⟩
  | .hasValue r a, x => by
      simp only [ext, reindex_prop]
      change I.prop r (e x) (e (e.symm (I.ind a))) ↔ _
      rw [e.apply_symm_apply]
  | .hasSelf r, x => by simp only [ext, reindex_prop]
  | .min n r c, x => by
      simp only [ext, reindex_prop, reindex_ext c]
      exact atLeast_reindex e n (fun y => I.prop r (e x) y ∧ I.ext c y)
  | .max n r c, x => by
      simp only [ext, reindex_prop, reindex_ext c]
      exact atMost_reindex e n (fun y => I.prop r (e x) y ∧ I.ext c y)
  | .exact n r c, x => by
      simp only [ext, reindex_prop, reindex_ext c]
      exact and_congr (atLeast_reindex e n (fun y => I.prop r (e x) y ∧ I.ext c y))
        (atMost_reindex e n (fun y => I.prop r (e x) y ∧ I.ext c y))
  | .dataSome p r, x | .dataAll p r, x | .dataHasValue p l, x
  | .dataMin n p r, x | .dataMax n p r, x | .dataExact n p r, x => by
      simp only [ext, reindex_dp, reindex_drExt]
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ cs›; omega)
    | omega

@[simp] theorem reindex_chain (rs : List ObjProp) (x y : β) :
    (I.reindex e).chain rs x y ↔ I.chain rs (e x) (e y) := by
  induction rs generalizing x with
  | nil => exact e.injective.eq_iff.symm
  | cons r rs ih =>
    simp only [chain, reindex_prop, ih]
    exact (e.surjective.exists (p := fun z => I.prop r (e x) z ∧ I.chain rs z (e y))).symm

@[simp] theorem reindex_isNamed (N : List IRI) (x : β) :
    (I.reindex e).IsNamed N x ↔ I.IsNamed N (e x) := by
  simp only [IsNamed, reindex]
  exact exists_congr fun a => and_congr_right fun _ =>
    ⟨fun h => by rw [h, e.apply_symm_apply], fun h => e.injective (by simpa using h)⟩

@[simp] theorem reindex_cls (a : IRI) (x : β) :
    (I.reindex e).cls a x = I.cls a (e x) := rfl

@[simp] theorem reindex_ind (a : Individual) :
    (I.reindex e).ind a = e.symm (I.ind a) := rfl

@[simp] theorem reindex_dt (a : IRI) (v : D.Val) :
    (I.reindex e).dt a v ↔ I.dt a v := Iff.rfl

/-- Every OWL axiom, including keys, data axioms and negative assertions,
retains its meaning after changing the object domain. -/
@[simp] theorem reindex_sat (N : List IRI) (ax : Axiom) :
    (I.reindex e).sat N ax ↔ I.sat N ax := by
  cases ax <;>
    simp only [sat, reindex_ext, reindex_prop, reindex_chain, reindex_dp,
      reindex_drExt, reindex_isNamed, reindex_cls, reindex_ind, reindex_dt,
      ← e.injective.eq_iff, e.apply_symm_apply,
      e.surjective.forall, e.surjective.exists]
  exact ⟨fun h => h.imp (fun hne heq => hne (congrArg e.symm heq)),
    fun h => h.imp (fun hne heq => hne (e.symm.injective heq))⟩

end Interp

/-- Model transport needs no fragment restriction. -/
theorem model_reindex (I : Interp D α) (e : β ≃ α) (O : Ontology) :
    Model O (I.reindex e) ↔ Model O I := by
  simp only [Model, Interp.reindex_sat]

#print axioms Interp.reindex_ext
#print axioms Interp.reindex_sat
#print axioms model_reindex

end ContextCalculus.OWL
