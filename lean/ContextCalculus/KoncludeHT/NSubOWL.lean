import ContextCalculus.KoncludeHT.NTerm

/-!
# Subsumption with an ABox, against OWL

Subsumption `A ⊑ B` with respect to a TBox *and an ABox* is tested by adding
the assertion `(A ⊓ ¬B)(j)` for an individual `j` the TBox and the ABox do not
mention.  Adding it is conservative: a model of TBox and ABox with an
element `x` in `A ⊓ ¬B` stays a model of TBox and ABox when `j` is sent to `x`
(`setInd_modelsA`).  So the search on the extended ABox closes exactly when
every model of TBox and ABox satisfies `A ⊑ B` (`n_subsumption_exactA`, given
termination), which is exactly OWL entailment of `SubClassOf(A, B)` by the
OWL translation of TBox plus ABox (`owl_n_subsumption_exact`).  Without
number restrictions termination is proved (`NTerm`), so the OWL statement
holds unconditionally there (`owl_n_subsumption_exact_noCount`).
-/

namespace ContextCalculus.KoncludeHT

open NS

/-- The ABox `A` plus the assertion `C(j)`. -/
def aAdd (A : XABox) (j : Nat) (C : XC) : XABox := ⟨(j, C) :: A.types, A.roles, A.diff⟩

/-- The ABox does not mention the individual `j`. -/
def XABox.FreshInd (A : XABox) (j : Nat) : Prop :=
  (∀ p ∈ A.types, p.1 ≠ j ∧ p.2.NoNom j) ∧ (∀ p ∈ A.roles, p.2.1 ≠ j ∧ p.2.2 ≠ j) ∧
    (∀ p ∈ A.diff, p.1 ≠ j ∧ p.2 ≠ j)

theorem setInd_modelsA {D : Type} (I : XInterp D) {j : Nat} (x : D) {A : XABox}
    (hj : A.FreshInd j) (hA : I.modelsABox A) : (I.setInd j x).modelsABox A := by
  have hind : ∀ i, i ≠ j → (I.setInd j x).ind i = I.ind i := fun i hi => by
    simp [XInterp.setInd, Function.update_of_ne hi]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [setInd_sat I j x _ (hj.1 p hp).2, hind _ (hj.1 p hp).1]; exact hA.1 p hp
  · rw [hind _ (hj.2.1 p hp).1, hind _ (hj.2.1 p hp).2]; exact hA.2.1 p hp
  · rw [hind _ (hj.2.2 p hp).1, hind _ (hj.2.2 p hp).2]; exact hA.2.2 p hp

/-- The test concept `A ⊓ ¬B`. -/
abbrev subT (a b : Nat) : XC := .and (.atom a) (.not (.atom b))

theorem subT_ok (T : XTerm) (inds : List Nat) (tr : List Nat) (a b : Nat) :
    ∀ d ∈ (subT a b).xsubs tr, d.ShoiqOK T inds ∧ d.NoCount := by
  intro d hd
  simp only [XC.xsubs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩

/-- **Exact subsumption with respect to TBox and ABox**, given termination
of the clash-free search on the ABox extended by `(A ⊓ ¬B)(j)`. -/
theorem n_subsumption_exactA {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hacc : Acc (fun S' S => NNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S S')
      (NS.init (aAdd A j (subT a b)) inds)) :
    NCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) (NS.init (aAdd A j (subT a b)) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
        ∀ x, I.atom a x → I.atom b x := by
  have hE' : ∀ e ∈ (aAdd A j (subT a b)).types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans,
      d.ShoiqOK (xtop O) inds := by
    intro e he d hd
    simp only [aAdd, List.map_cons, List.cons_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact (subT_ok _ _ _ a b d hd).1
    · exact hE e he d hd
  have hside := nside_frag hO hE' (by
      intro p hp; simp only [aAdd, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hjn
      · exact htypes p hp) hroles hdiff
  constructor
  · intro hcl D I hI hA x hxa
    by_contra hxb
    apply n_inconsistent_of_closes (xtop_sound O) hcl
    refine ⟨D, I.setInd j x, setInd_models I x hfresh hI, ?_⟩
    have hA' := setInd_modelsA I x hAj hA
    refine ⟨fun p hp => ?_, hA'.2.1, hA'.2.2⟩
    simp only [aAdd, List.mem_cons] at hp
    rcases hp with rfl | hp
    · show (I.setInd j x).sat (subT a b) ((I.setInd j x).ind j)
      rw [setInd_sat I j x _ (by simp [XC.NoNom])]
      simp only [XInterp.setInd, Function.update_self]
      exact ⟨hxa, hxb⟩
    · exact hA'.1 p hp
  · intro hall
    rcases n_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exfalso
      obtain ⟨D, I, hOI, hA, -⟩ := n_consistent_of_complete hside.closed (nnextC_reach hr) hc
        hnc hjn hside.noW hside.selfS hside.simple hside.nom hside.nomCl hO.1 (xtop_complete O)
        hside.types hside.roles hside.diff
      have hsub : I.modelsABox A :=
        ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩
      have ht := hA.1 (j, subT a b) List.mem_cons_self
      exact ht.2 (hall D I hOI hsub _ ht.1)

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- Model-level subsumption with respect to TBox and ABox is OWL entailment
of `SubClassOf(A, B)` by the translation of TBox plus ABox. -/
theorem xsub_iff_owl {O : XTBox} {A : XABox} {a b : Nat} :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
        ∀ x, I.atom a x → I.atom b x) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) := by
  constructor
  · intro hX DM Domain _ J hJ x hxa
    obtain ⟨h1, h2⟩ := xofOWL_models J hJ
    have ha := (xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J (.atom a) x).2
      (by simpa [XC.toOWL, OWL.Interp.ext] using hxa)
    have hb := (xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J (.atom b) x).1
      (hX Domain _ h1 h2 x ha)
    simpa [XC.toOWL, OWL.Interp.ext] using hb
  · intro hent D I hI hA x hxa
    have hm := xtoOWL_modelA hcn hrn hinm I x hI hA
    obtain ⟨b', hb', hdb⟩ := @hent OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hxa⟩
    rw [hcn hb'] at hdb
    exact hdb

include hcn hrn hinm in
/-- **Exact OWL subsumption with respect to TBox and ABox**, given
termination. -/
theorem owl_n_subsumption_exact {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)
    (hacc : Acc (fun S' S => NNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S S')
      (NS.init (aAdd A j (subT a b)) inds)) :
    NCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b) :=
  (n_subsumption_exactA hO hjn hfresh hAj hE htypes hroles hdiff hacc).trans
    (xsub_iff_owl hcn hrn hinm)

include hcn hrn hinm in
/-- **Exact OWL subsumption with respect to TBox and ABox without number
restrictions, unconditionally**: the search on the ABox extended by
`(A ⊓ ¬B)(j)` terminates and closes exactly when TBox plus ABox entail
`SubClassOf(A, B)`. -/
theorem owl_n_subsumption_exact_noCount {O : XTBox} {inds : List Nat} {A : XABox}
    {j a b : Nat} {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.NoCount)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => NNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S S')
      (NS.init (aAdd A j (subT a b)) inds) ∧
    (NCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  have hE' : ∀ e ∈ (aAdd A j (subT a b)).types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans,
      d.ShoiqOK (xtop O) inds ∧ d.NoCount := by
    intro e he d hd
    simp only [aAdd, List.map_cons, List.cons_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact subT_ok _ _ _ a b d hd
    · exact ⟨hE e he d hd, hnoE e he d hd⟩
  have hside := nside_frag hO (fun e he d hd => (hE' e he d hd).1) (by
      intro p hp; simp only [aAdd, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hjn
      · exact htypes p hp) hroles hdiff
  have hacc := init_acc_noAtMost hside (nclFrag_noAtMost hnoO fun e he d hd => (hE' e he d hd).2)
  exact ⟨hacc, owl_n_subsumption_exact hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff hacc⟩

include hcn hrn hinm in
/-- **Classification without number restrictions.**  For every pair of
class names, the search on the ABox extended by `(A ⊓ ¬B)(j)` terminates,
ends in a closed search or a complete clash-free state, and closes exactly
when TBox plus ABox entail `SubClassOf(A, B)`: the taxonomy read off the
searches is the OWL taxonomy. -/
theorem owl_n_classify_noCount {O : XTBox} {inds : List Nat} {A : XABox} {j : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (hnoO : ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans, d.NoCount)
    (hnoE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.NoCount)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (a b : Nat) :
    (NCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ∨
      NOpens (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds)) ∧
    (NCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  obtain ⟨hacc, hiff⟩ := owl_n_subsumption_exact_noCount (a := a) (b := b) hcn hrn hinm hO hjn
    hfresh hAj hE hnoO hnoE htypes hroles hdiff
  exact ⟨n_decide hacc, hiff⟩

end ToOWL

end ContextCalculus.KoncludeHT
