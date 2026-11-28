import ContextCalculus.CBAlg.PosNomShallow
import ContextCalculus.CBAlg.NVPosNom

/-!
# Non-vacuity of `PosNomShallow`

* `nv_nom1_shallow`: the `nom1` witness (`NVPosNom`) is in KM's shallow
  normal form, so `posnomS_entails_iff` applies to it, and `A ⊑ G` holds in
  every **name**-uniform model of the clauses without DL8 (`nv_nom1_8A`);
* `nv_nom1_not_aUniform`: the countermodel `NVPosNom.I8` is not even
  name-uniform, so the weaker hypothesis still excludes it;
* `nv_aUniform_strict`: name-uniformity is strictly weaker than
  uniformity (two elements of `{o}` with the same names, one with an
  `r`-successor in `B`, one without).
-/

namespace ContextCalculus.CBAlg.NVPosNomS

open ContextCalculus.CBAlg Front FrontABox NomNeg PosNomMerge PosNomShallow NVPosNom

theorem nv_nom1_shallow : ∀ ax ∈ NVPosNom.O, ShallowAx ax := by
  intro ax hax
  simp only [NVPosNom.O, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl
  · exact .inl ⟨trivial, .inl ⟨trivial, trivial⟩⟩
  · exact .inl ⟨trivial, .inl ⟨trivial, trivial⟩⟩
  · exact .inl ⟨⟨trivial, trivial⟩, .inl trivial⟩
  · exact .inr ⟨_, _, rfl, trivial, trivial⟩

theorem nv_nom1_8A : Entails8A (nom := nom) (S := S) NVPosNom.O Ab [] 0 4 :=
  (posnomS_entails_iff nv_nom1_shallow (by simp) (by simp) 0 4).1 nv_nom1_entails

theorem nv_nom1_not_aUniform : ¬ AUniform nom S I8 := by
  intro h
  have := (h 0 (by simp) 1 2 (by simp [I8]) (by simp [I8]) 1).1 (by simp [I8])
  simp [I8] at this

/-- Elements `1`, `2` both in `{o}` (name `5`); `1 r 0` and `0 ∈ B` (name `1`). -/
def J : DInterp C6 R1 (Fin 3) :=
  ⟨fun A x => (A.val, x.val) ∈ [(5, 1), (5, 2), (1, 0)], fun _ d e => d.val = 1 ∧ e.val = 0⟩

theorem nv_aUniform_strict : AUniform nom S J ∧ ¬ Uniform nom S J := by
  refine ⟨fun o _ d e hd he A => ?_, fun h => ?_⟩
  · fin_cases d <;> fin_cases e <;> simp_all [J]
  · have := (h 0 (by simp) 1 2 (by simp [J]) (by simp [J]) (.ex r (.atom 1))).1
      ⟨0, by simp [J, evalR, r], by simp [J, gext]⟩
    obtain ⟨e, he, -⟩ := this
    simp [J, evalR, r] at he

end ContextCalculus.CBAlg.NVPosNomS
