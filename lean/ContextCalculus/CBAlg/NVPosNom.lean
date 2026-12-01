import ContextCalculus.CBAlg.PosNomMerge

/-!
# Non-vacuity of `PosNomMerge`

The positive-nominal witness of docs/NOMINALS-CB.md section 1 (`nom1`,
HermiT-verified): `A ⊑ ∃r.({o} ⊓ B)`, `A ⊑ ∃r.({o} ⊓ C)`, `B ⊓ C ⊑ E`,
`∃r.E ⊑ G`.  Classes `A B C E G` = `0 1 2 3 4`, the nominal name `{o}` = `5`.

* `nv_nom1_entails`: `A ⊑ G` holds with the nominal semantics;
* `nv_nom1_8`: so, by `posnom_entails_iff`, it holds in every uniform model of
  the clauses without DL8;
* `nv_nom1_nonuniform`: a model of the clauses without DL8 in which `{o}`
  has two elements of different concepts refutes `A ⊑ G`, so the uniformity
  hypothesis is what makes the theorem work (this is the proxy reading that
  missed `A ⊑ G` before the nominal calculus was ported).
-/

namespace ContextCalculus.CBAlg.NVPosNom

open ContextCalculus.CBAlg Front FrontABox NomNeg PosNomMerge

abbrev C6 := Fin 6
abbrev R1 := Fin 1
abbrev I1 := Fin 1

abbrev nom : I1 → C6 := fun _ => 5
abbrev S : List I1 := [0]
abbrev r : Role R1 := .name 0

abbrev O : List (Axiom C6 R1) :=
  [.sub (.atom 0) (.ex r (.and (.atom 5) (.atom 1))),
   .sub (.atom 0) (.ex r (.and (.atom 5) (.atom 2))),
   .sub (.and (.atom 1) (.atom 2)) (.atom 3),
   .sub (.ex r (.atom 3)) (.atom 4)]

abbrev Ab : ABox C6 R1 I1 := ⟨[], []⟩

theorem nv_nom1_entails : DEntailsN nom S O Ab [] 0 4 := by
  intro D I ind hm d hA
  have hO := hm.1.1
  have hN := hm.2.1 0 (by simp)
  obtain ⟨e1, hr1, hn1, hb⟩ := hO (.sub (.atom 0) (.ex r (.and (.atom 5) (.atom 1)))) (by simp) d hA
  obtain ⟨e2, hr2, hn2, hc⟩ := hO (.sub (.atom 0) (.ex r (.and (.atom 5) (.atom 2)))) (by simp) d hA
  have h1 : e1 = ind 0 := (hN e1).1 hn1
  have h2 : e2 = ind 0 := (hN e2).1 hn2
  subst h1
  rw [h2] at hc
  have hE := hO (.sub (.and (.atom 1) (.atom 2)) (.atom 3)) (by simp) _ ⟨hb, hc⟩
  exact hO (.sub (.ex r (.atom 3)) (.atom 4)) (by simp) d ⟨_, hr1, hE⟩

theorem nv_nom1_8 : Entails8 (nom := nom) (S := S) O Ab [] 0 4 :=
  (posnom_entails_iff (by simp) 0 4).1 nv_nom1_entails

/-- Elements `0` (`A`), `1` (`{o}`, `B`), `2` (`{o}`, `C`); `o` is `1`. -/
def I8 : DInterp C6 R1 (Fin 3) :=
  ⟨fun A x => (A.val, x.val) ∈ [(0, 0), (5, 1), (1, 1), (5, 2), (2, 2)],
    fun _ d e => d.val = 0 ∧ e.val ≠ 0⟩

theorem nv_nom1_nonuniform :
    Model8 nom S I8 (fun _ => 1) O Ab [] ∧ I8.conc 0 0 ∧ ¬ I8.conc 4 0 := by
  refine ⟨⟨⟨fun ax hax => ?_, fun _ h => by simp at h, fun _ h => by simp at h⟩,
    fun o _ => by fin_cases o; simp [I8], fun _ h => by simp at h⟩, by simp [I8], by simp [I8]⟩
  simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl
  · intro x hx; fin_cases x <;> simp_all [I8, gext, evalR]
    exact ⟨1, by decide, by decide⟩
  · intro x hx; fin_cases x <;> simp_all [I8, gext, evalR]
    exact ⟨2, by decide, by decide⟩
  · intro x hx; fin_cases x <;> simp_all [I8, gext]
  · intro x hx; fin_cases x <;> simp_all [I8, gext, evalR]

end ContextCalculus.CBAlg.NVPosNom
