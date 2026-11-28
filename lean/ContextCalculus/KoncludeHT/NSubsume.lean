import ContextCalculus.KoncludeHT.NExact

/-!
# Concept satisfiability and subsumption through a fresh individual

A test concept `C` is checked by the SHOIQ + Self search on the ABox
`C(j)` for an individual `j` that no GCI mentions: the search closes
exactly when `C` is unsatisfiable w.r.t. the TBox (`n_unsat_exact`), given
termination of the clash-free search from the initial state.  Subsumption
`A ⊑ B` is the instance `C = A ⊓ ¬B` (`n_subsumption_exact`).
-/

namespace ContextCalculus.KoncludeHT

/-- The concept does not mention the nominal `j`. -/
def XC.NoNom (j : Nat) : XC → Prop
  | .nom i => i ≠ j
  | .not c => c.NoNom j
  | .and c d => c.NoNom j ∧ d.NoNom j
  | .or c d => c.NoNom j ∧ d.NoNom j
  | .some _ c => c.NoNom j
  | .all _ c => c.NoNom j
  | .atLeast _ _ c => c.NoNom j
  | .atMost _ _ c => c.NoNom j
  | .allw _ c => c.NoNom j
  | _ => True

/-- `I` with the individual `j` sent to `x`. -/
def XInterp.setInd {D : Type} (I : XInterp D) (j : Nat) (x : D) : XInterp D :=
  { I with ind := Function.update I.ind j x }

theorem setInd_wordRel {D : Type} (I : XInterp D) (j : Nat) (x : D) :
    ∀ w : List Role, (I.setInd j x).wordRel w = I.wordRel w := by
  intro w
  induction w with
  | nil => rfl
  | cons r w ih => funext y z; simp only [XInterp.wordRel, ih]; rfl

theorem setInd_sat {D : Type} (I : XInterp D) (j : Nat) (x : D) :
    ∀ c : XC, c.NoNom j → (I.setInd j x).sat c = I.sat c := by
  intro c hc
  induction c with
  | nom i => funext y; simp [XInterp.sat, XInterp.setInd, Function.update_of_ne hc]
  | not c ih => funext y; simp [XInterp.sat, ih hc]
  | and c d ihc ihd => funext y; simp [XInterp.sat, ihc hc.1, ihd hc.2]
  | or c d ihc ihd => funext y; simp [XInterp.sat, ihc hc.1, ihd hc.2]
  | some r c ih => funext y; simp only [XInterp.sat, ih hc]; rfl
  | all r c ih => funext y; simp only [XInterp.sat, ih hc]; rfl
  | atLeast n r c ih => funext y; simp only [XInterp.sat, ih hc]; rfl
  | atMost n r c ih => funext y; simp only [XInterp.sat, ih hc]; rfl
  | allw w c ih => funext y; simp only [XInterp.sat, ih hc, setInd_wordRel]
  | top => rfl
  | bottom => rfl
  | atom => rfl
  | self => rfl

theorem setInd_models {D : Type} (I : XInterp D) {j : Nat} (x : D) {O : XTBox}
    (hj : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hI : I.modelsTBox O) :
    (I.setInd j x).modelsTBox O := by
  refine ⟨fun g hg y hy => ?_, hI.2.1, hI.2.2.1, fun ch hch y z hw => ?_⟩
  · rw [setInd_sat I j x _ (hj g hg).2]
    rw [setInd_sat I j x _ (hj g hg).1] at hy
    exact hI.1 g hg y hy
  · rw [setInd_wordRel] at hw; exact hI.2.2.2 ch hch y z hw

/-- The ABox `C(j)`. -/
def aTest (j : Nat) (C : XC) : XABox := ⟨[(j, C)], [], []⟩

/-- **Exact concept satisfiability through a fresh individual**, given
termination of the clash-free search from the initial state. -/
theorem n_unsat_exact {O : XTBox} {inds : List Nat} {j : Nat} {C : XC} {E : List XC}
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hC : C.NoNom j)
    (hCf : ∀ e ∈ C :: E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hacc : Acc (fun S' S => NNextC (xtop O) (nclFrag O (aTest j C) inds E) S S')
      (NS.init (aTest j C) inds)) :
    NCloses (xtop O) (nclFrag O (aTest j C) inds E) (NS.init (aTest j C) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, ¬ I.sat C x := by
  have hE : ∀ e ∈ (aTest j C).types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans,
      d.ShoiqOK (xtop O) inds := by
    intro e he; apply hCf; simpa [aTest] using he
  have hside := nside_frag hO hE (by simp [aTest, hjn]) (by simp [aTest]) (by simp [aTest])
  constructor
  · intro hcl D I hI x hx
    apply n_inconsistent_of_closes (xtop_sound O) hcl
    refine ⟨D, I.setInd j x, setInd_models I x hfresh hI, ?_, by simp [aTest], by simp [aTest]⟩
    intro p hp
    simp only [aTest, List.mem_singleton] at hp; subst hp
    show (I.setInd j x).sat C ((I.setInd j x).ind j)
    rw [setInd_sat I j x C hC]
    simpa [XInterp.setInd] using hx
  · intro hall
    rcases n_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exfalso
      obtain ⟨D, I, hOI, hA, -⟩ := n_consistent_of_complete hside.closed (nnextC_reach hr) hc
        hnc hjn hside.noW hside.selfS hside.simple hside.nom hside.nomCl hO.1 (xtop_complete O)
        hside.types hside.roles hside.diff
      exact hall D I hOI _ (hA.1 (j, C) (by simp [aTest]))

/-- **Exact subsumption through a fresh individual**: the search on
`(A ⊓ ¬B)(j)` closes exactly when every model of the TBox satisfies
`A ⊑ B`, given termination. -/
theorem n_subsumption_exact {O : XTBox} {inds : List Nat} {j a b : Nat} {E : List XC}
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hEf : ∀ e ∈ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hacc : Acc (fun S' S => NNextC (xtop O)
      (nclFrag O (aTest j (.and (.atom a) (.not (.atom b)))) inds E) S S')
      (NS.init (aTest j (.and (.atom a) (.not (.atom b)))) inds)) :
    NCloses (xtop O) (nclFrag O (aTest j (.and (.atom a) (.not (.atom b)))) inds E)
        (NS.init (aTest j (.and (.atom a) (.not (.atom b)))) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.atom a x → I.atom b x := by
  rw [n_unsat_exact hO hjn hfresh (by simp [XC.NoNom]) ?_ hacc]
  · constructor
    · intro h D I hI x ha
      by_contra hb; exact h D I hI x ⟨ha, hb⟩
    · intro h D I hI x ⟨ha, hb⟩; exact hb (h D I hI x ha)
  · intro e he d hd
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp only [XC.xsubs, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨trivial, by simp, by simp, by simp⟩
    · exact hEf e he d hd

end ContextCalculus.KoncludeHT
