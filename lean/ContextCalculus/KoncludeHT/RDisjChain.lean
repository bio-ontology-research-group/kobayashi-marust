import ContextCalculus.KoncludeHT.RDisj
import ContextCalculus.KoncludeHT.RChain

/-!
# Role disjointness together with regular role chains

The chain translation `chElim` keeps the roles of a model (soundness, `chJ`)
and interprets a role no chain reaches by the model's own relation
(completeness, `chI_free`).  Disjoint roles are simple in OWL, so no chain
reaches them (`ChainFree`) and the disjointness axioms transfer in both
directions: `owl_rchain_disj_exact`, `owl_rchain_disj_subsumption` (SROIQ +
Self with regular chains, ABox and role disjointness, against OWL).
-/

namespace ContextCalculus.KoncludeHT

open NS

variable {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat} {inds : List Nat}
  {dj : List (Role × Role)}

theorem chElim_inc_disj (h : ChFrag O A aut base inds)
    (hfree : ∀ p ∈ dj, ChainFree O p.1 ∧ ChainFree O p.2) :
    (¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox (chElim aut base O A) ∧
        I.modelsABox (chElimA aut base O A) ∧ I.modelsDisj dj) ↔
      ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ I.modelsDisj dj := by
  constructor
  · rintro hc ⟨D, I, hI, hA, hdj⟩
    obtain ⟨h1, h2, -⟩ := chElim_sound h.reg (fun g hg => ⟨(h.gcis g hg).1.1, (h.gcis g hg).2.1⟩)
      (fun p hp => (h.types p hp).1) I hI hA
    exact hc ⟨D, _, h1, h2, fun p hp x y hxy => hdj p hp x y hxy⟩
  · rintro hc ⟨D, J, hJ, hJA, hdj⟩
    obtain ⟨h1, h2, -⟩ := chElim_complete h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1.2, (h.gcis g hg).2.1.2⟩) (fun p hp => (h.types p hp).1.2)
      J hJ hJA
    refine hc ⟨D, _, h1, h2, fun p hp x y ⟨hx, hy⟩ => hdj p hp x y ⟨?_, ?_⟩⟩
    · exact (chI_free h.reg.inv hJ.2.1 hJ.2.2.1 (hfree p hp).1 x y).1 hx
    · exact (chI_free h.reg.inv hJ.2.1 hJ.2.2.1 (hfree p hp).2 x y).1 hy

theorem chElim_sub_disj (h : ChFrag O A aut base inds)
    (hfree : ∀ p ∈ dj, ChainFree O p.1 ∧ ChainFree O p.2) {a b : Nat} (ha : a < base)
    (hb : b < base) :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox (chElim aut base O A) →
        I.modelsABox (chElimA aut base O A) → I.modelsDisj dj → ∀ x, I.atom a x → I.atom b x) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A → I.modelsDisj dj →
        ∀ x, I.atom a x → I.atom b x := by
  constructor
  · intro hc D I hI hA hdj x hx
    obtain ⟨h1, h2, h3⟩ := chElim_sound h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1, (h.gcis g hg).2.1⟩) (fun p hp => (h.types p hp).1) I hI hA
    exact (h3 b hb x).1 (hc D _ h1 h2 (fun p hp x y hxy => hdj p hp x y hxy) x ((h3 a ha x).2 hx))
  · intro hc D J hJ hJA hdj x hx
    obtain ⟨h1, h2, h3⟩ := chElim_complete h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1.2, (h.gcis g hg).2.1.2⟩) (fun p hp => (h.types p hp).1.2)
      J hJ hJA
    have hdj' : (chI O J).modelsDisj dj := fun p hp x y ⟨hx, hy⟩ => hdj p hp x y
      ⟨(chI_free h.reg.inv hJ.2.1 hJ.2.2.1 (hfree p hp).1 x y).1 hx,
       (chI_free h.reg.inv hJ.2.1 hJ.2.2.1 (hfree p hp).2 x y).1 hy⟩
    exact (h3 b x).1 (hc D _ h1 h2 hdj' x ((h3 a x).2 hx))

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exact OWL consistency for SROIQ + Self with regular role chains,
ABox and role disjointness (and asymmetry), under the restricted search.** -/
theorem owl_rchain_disj_exact (h : ChFrag O A aut base inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2)
    (hfree : ∀ p ∈ dj, ChainFree O p.1 ∧ ChainFree O p.2) :
    Acc (fun S' S => RNextD (xtop (chElim aut base O A))
      (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) dj S S')
      (NS.init (chElimA aut base O A) inds) ∧
    (RClosesD (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) dj
        (NS.init (chElimA aut base O A) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextD (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) dj)
          (NS.init (chElimA aut base O A) inds) S ∧
        RComplete (xtop (chElim aut base O A))
          (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) S ∧
        ¬ S.Clash (xtop (chElim aut base O A)).rias ∧
        ¬ S.DClash (xtop (chElim aut base O A)).rias dj) ∧
    (RClosesD (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (chElimA aut base O A) inds []) dj
        (NS.init (chElimA aut base O A) inds) ↔
      OWL.Inconsistent (O.toOWLRD cn rn inm A dj)) := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  obtain ⟨hacc, hdec, hiff⟩ := owl_rdisj_exact (cn := cn) (rn := rn) (inm := inm) hcn hrn hinm
    (chFrag_shoiq h) (chFrag_types h) htypes' hroles hdiff hi₀
    (fun p hp => ⟨simple_chElim _ (hsimp p hp).1, simple_chElim _ (hsimp p hp).2⟩)
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← rd_inconsistent_iff_owl hcn hrn hinm, ← rd_inconsistent_iff_owl hcn hrn hinm]
  exact chElim_inc_disj h hfree

include hcn hrn hinm in
/-- **Exact OWL subsumption (and so classification) for SROIQ + Self with
regular role chains, ABox and role disjointness.** -/
theorem owl_rchain_disj_subsumption {j a b : Nat} (h : ChFrag O A aut base inds)
    (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (ha : a < base) (hb : b < base)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hsimp : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2)
    (hfree : ∀ p ∈ dj, ChainFree O p.1 ∧ ChainFree O p.2) :
    Acc (fun S' S => RNextD (xtop (chElim aut base O A))
      (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) dj S S')
      (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ∧
    (RClosesD (xtop (chElim aut base O A))
        (nclFrag (chElim aut base O A) (aAdd (chElimA aut base O A) j (subT a b)) inds []) dj
        (NS.init (aAdd (chElimA aut base O A) j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWLRD cn rn inm A dj) (cn a) (cn b)) := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  obtain ⟨hacc, -, hiff⟩ := owl_rdisj_subsumption (cn := cn) (rn := rn) (inm := inm)
    (a := a) (b := b) (E := []) hcn hrn hinm
    (chFrag_shoiq h) hjn (chFrag_noNom h hfresh hAj) (chElimA_fresh hAj) (chFrag_types h)
    htypes' hroles hdiff
    (fun p hp => ⟨simple_chElim _ (hsimp p hp).1, simple_chElim _ (hsimp p hp).2⟩)
  refine ⟨hacc, hiff.trans ?_⟩
  rw [← rd_sub_iff_owl hcn hrn hinm, ← rd_sub_iff_owl hcn hrn hinm]
  exact chElim_sub_disj h hfree ha hb

end ToOWL

end ContextCalculus.KoncludeHT
