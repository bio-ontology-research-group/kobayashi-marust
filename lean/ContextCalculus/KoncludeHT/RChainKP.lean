import ContextCalculus.KoncludeHT.RChain
import ContextCalculus.KoncludeHT.NReuse
import ContextCalculus.KoncludeHT.RChainNV

/-!
# The KP-set answer for SROIQ + Self with regular role chains

The answer with told subsumers and model reuse (`RKAnswer`), computed on
the translated input (`chElim`, `chElimA`), is exact against the OWL
translation of the input *with its role chains*, and every subject has one.
-/

namespace ContextCalculus.KoncludeHT

open NS

variable {cn rn inm : Nat → OWL.IRI}

section

variable {O : XTBox} {A : XABox} {aut : Role → Option Aut} {base : Nat} {inds : List Nat}

/-- Unsatisfiability of an input atom is preserved and reflected. -/
theorem chElim_unsat (h : ChFrag O A aut base inds) {a : Nat} (ha : a < base) :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox (chElim aut base O A) →
        I.modelsABox (chElimA aut base O A) → ∀ x, ¬ I.atom a x) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A → ∀ x, ¬ I.atom a x := by
  constructor
  · intro hc D I hI hA x hx
    obtain ⟨h1, h2, h3⟩ := chElim_sound h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1, (h.gcis g hg).2.1⟩) (fun p hp => (h.types p hp).1) I hI hA
    exact hc D _ h1 h2 x ((h3 a ha x).2 hx)
  · intro hc D J hJ hJA x hx
    obtain ⟨h1, h2, h3⟩ := chElim_complete h.reg
      (fun g hg => ⟨(h.gcis g hg).1.1.2, (h.gcis g hg).2.1.2⟩) (fun p hp => (h.types p hp).1.2)
      J hJ hJA
    exact hc D _ h1 h2 x ((h3 a x).2 hx)

variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exact KP-set answer for SROIQ + Self with regular role chains**: told
subsumers and the models of every subject test of the translated input are
used, and the answer is exact against the input with its chains. -/
theorem rchain_kanswer_exact {j a : Nat} (h : ChFrag O A aut base inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (ha : a < base)
    {Q : List Nat} (hQ : ∀ b ∈ Q, b < base) {u : Bool} {subs : Nat → Prop}
    (hans : RKAnswer (chElim aut base O A) inds (chElimA aut base O A) [] j Q
      (Refuted (chElim aut base O A) inds (chElimA aut base O A) [] j) a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  obtain ⟨h1, h2⟩ := rkanswer_reuse_exact (cn := cn) (rn := rn) (inm := inm) hcn hrn hinm
    (chFrag_shoiq h) hjn (chFrag_noNom h hfresh hAj) (chElimA_fresh hAj) (chFrag_types h)
    htypes' hroles hdiff hans
  refine ⟨h1.trans ?_, fun hu b hb => (h2 hu b hb).trans ?_⟩
  · rw [← xunsat_iff_owl hcn hrn hinm, ← xunsat_iff_owl hcn hrn hinm]
    exact chElim_unsat h ha
  · rw [← xsub_iff_owl hcn hrn hinm, ← xsub_iff_owl hcn hrn hinm]
    exact chElim_sub h ha (hQ b hb)

/-- **Totality** for every subject. -/
theorem rchain_kanswer_exists {j a : Nat} (h : ChFrag O A aut base inds) (hjn : j ∈ inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (Q : List Nat) :
    ∃ u subs, RKAnswer (chElim aut base O A) inds (chElimA aut base O A) [] j Q
      (Refuted (chElim aut base O A) inds (chElimA aut base O A) [] j) a u subs := by
  have htypes' : ∀ p ∈ (chElimA aut base O A).types, p.1 ∈ inds := by
    intro p hp
    simp only [chElimA, List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact htypes p0 hp0
  exact rkanswer_exists (chFrag_shoiq h) hjn (chFrag_types h) htypes' hroles hdiff Q _

end

open RChainNV in
/-- **Non-vacuity of `rchain_kanswer_exact`** on the recursive-chain input
of `RChainNV` (test individual `3`). -/
theorem rchain_kanswer_nonvacuous :
    ∃ u subs, RKAnswer (chElim autC 2 oC aC) [0, 1, 2, 3] (chElimA autC 2 oC aC) [] 3 [0, 1]
      (Refuted (chElim autC 2 oC aC) [0, 1, 2, 3] (chElimA autC 2 oC aC) [] 3) 0 u subs ∧
      (u = true ↔ OWL.Unsatisfiable (oC.toOWL nmS nmS nmS aC) (nmS 0)) ∧
      (u = false → ∀ b ∈ [0, 1], subs b ↔
        OWL.EntailsSub (oC.toOWL nmS nmS nmS aC) (nmS 0) (nmS b)) := by
  have hfresh : ∀ g ∈ oC.gcis, g.lhs.NoNom 3 ∧ g.rhs.NoNom 3 := by
    intro g hg; simp [oC] at hg; subst hg; simp [XC.NoNom]
  have hAj : aC.FreshInd 3 := ⟨by simp [aC, XC.NoNom], by simp [aC], by simp [aC]⟩
  obtain ⟨u, subs, h⟩ := rchain_kanswer_exists (a := 0) (fragC [0, 1, 2, 3]) (j := 3) (by simp)
    (by simp [aC]) (by simp [aC]) (by simp [aC]) [0, 1]
  exact ⟨u, subs, h, rchain_kanswer_exact nmS_inj nmS_inj nmS_inj (fragC [0, 1, 2, 3]) (by simp) hfresh hAj
    (by simp [aC]) (by simp [aC]) (by simp [aC]) (by decide) (by simp) h⟩

end ContextCalculus.KoncludeHT
