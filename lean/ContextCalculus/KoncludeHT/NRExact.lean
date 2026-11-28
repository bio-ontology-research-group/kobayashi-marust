import ContextCalculus.KoncludeHT.NLevel
import ContextCalculus.KoncludeHT.NSubOWL

/-!
# Unconditional exactness of the restricted search (SHOIQ + Self, against OWL)

With termination of the restricted relation `RStep` proved (`NLevel`,
`rnextC_acc_init`), the restricted search decides consistency, subsumption
and classification for SHOIQ + Self inputs of the fragment, against the OWL
semantics, with number restrictions and without any termination hypothesis:

* `owl_rport_exact_full`: the clash-free search terminates, ends closed or in
  a complete clash-free state, and closes exactly when the OWL translation
  of TBox plus ABox is inconsistent;
* `owl_r_subsumption_exact`: the search on the ABox extended by `(A ⊓ ¬B)(j)`
  terminates and closes exactly when TBox plus ABox entail `SubClassOf(A, B)`;
* `owl_r_classify`: the same for every pair of class names, with the
  dichotomy, so the taxonomy read off the searches is the OWL taxonomy.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

/-- Termination of the restricted search on the initial state of a
fragment input. -/
theorem r_acc_side {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox}
    (hside : NSide T cl inds A) : Acc (fun S' S => RNextC T cl S S') (NS.init A inds) :=
  rnextC_acc_init hside.closed
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2))

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency for the restricted search,
unconditionally.** -/
theorem owl_rport_exact_full {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) :
    Acc (fun S' S => RNextC (xtop O) (nclFrag O A inds E) S S') (NS.init A inds) ∧
    (RCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O A inds E)) (NS.init A inds) S ∧
        RComplete (xtop O) (nclFrag O A inds E) S ∧ ¬ S.Clash (xtop O).rias) ∧
    (RCloses (xtop O) (nclFrag O A inds E) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have hacc := r_acc_side (nside_frag (E := E) hO hE htypes hroles hdiff)
  exact ⟨hacc, r_decide hacc, owl_rport_exact hcn hrn hinm hO hE htypes hroles hdiff hi₀ hacc⟩

/-- **Exact subsumption with respect to TBox and ABox for the restricted
search, unconditionally.** -/
theorem r_subsumption_exactA {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => RNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S S')
      (NS.init (aAdd A j (subT a b)) inds) ∧
    (RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
          (NS.init (aAdd A j (subT a b)) inds) S ∧
        RComplete (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S ∧
        ¬ S.Clash (xtop O).rias) ∧
    (RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
        ∀ x, I.atom a x → I.atom b x) := by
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
  have hacc := r_acc_side hside
  refine ⟨hacc, r_decide hacc, ?_⟩
  constructor
  · intro hcl D I hI hA x hxa
    by_contra hxb
    apply r_inconsistent_of_closes (xtop_sound O) hcl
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
    rcases r_decide hacc with h | ⟨S, hr, hc, hnc⟩
    · exact h
    · exfalso
      have hI := RReach.ninv (inds := inds) (A := aAdd A j (subT a b)) hside.closed hr
        (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl
          (fun p hp => (hside.roles p hp).2.2))
      obtain ⟨D, I, hOI, hA, -⟩ := nmodel_of_complete hI (rcomplete_ncomplete hI hc) hnc hjn
        hside.noW hside.selfS hside.simple hside.nom hO.1 (xtop_complete O)
        (fun p hp => (hside.types p hp).1)
        (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩) hside.diff
      have hsub : I.modelsABox A :=
        ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩
      have ht := hA.1 (j, subT a b) List.mem_cons_self
      exact ht.2 (hall D I hOI hsub _ ht.1)

include hcn hrn hinm in
/-- **Exact OWL subsumption with respect to TBox and ABox for the restricted
search, with number restrictions, unconditionally.** -/
theorem owl_r_subsumption_exact {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => RNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S S')
      (NS.init (aAdd A j (subT a b)) inds) ∧
    (RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  obtain ⟨hacc, -, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := E) hO hjn hfresh hAj hE
    htypes hroles hdiff
  exact ⟨hacc, hiff.trans (xsub_iff_owl hcn hrn hinm)⟩

include hcn hrn hinm in
/-- **Classification for the restricted search, with number restrictions.**
For every pair of class names, the search on the ABox extended by
`(A ⊓ ¬B)(j)` terminates, ends closed or in a complete clash-free state, and
closes exactly when TBox plus ABox entail `SubClassOf(A, B)`. -/
theorem owl_r_classify {O : XTBox} {inds : List Nat} {A : XABox} {j : Nat}
    {E : List XC} (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (a b : Nat) :
    (RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ∨
      ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
          (NS.init (aAdd A j (subT a b)) inds) S ∧
        RComplete (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) S ∧
        ¬ S.Clash (xtop O).rias) ∧
    (RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  obtain ⟨-, hdec, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := E) hO hjn hfresh hAj hE
    htypes hroles hdiff
  exact ⟨hdec, hiff.trans (xsub_iff_owl hcn hrn hinm)⟩

end ToOWL

end

end ContextCalculus.KoncludeHT
