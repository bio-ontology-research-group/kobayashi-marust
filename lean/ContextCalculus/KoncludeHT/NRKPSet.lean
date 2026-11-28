import ContextCalculus.KoncludeHT.NRExact

/-!
# KP-set classification over the restricted nominal search

The per-subject answer of the bridge, over the SHOIQ + Self search with an
ABox and the restricted strategy (as `QKPSet` has it for SHIQ without
ABox): the subject test, the search on the ABox extended by `A(j)` for a
fresh individual `j`, closes (`A` is unsatisfiable with respect to TBox and
ABox), or it reaches a complete clash-free state; then the label of the node
of `j` filters the candidates (a named class absent there is refuted by the
model of that state), and each remaining candidate `B` is verified by the
search on the ABox extended by `(A ⊓ ¬B)(j)`.

* `ranswer_exact`: every such answer is exact against OWL semantics;
* `ranswer_exists`: every subject has one (all searches terminate).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {cn rn inm : Nat → OWL.IRI}

theorem atom_ok (T : XTerm) (inds : List Nat) (tr : List Nat) (a : Nat) :
    ∀ d ∈ (XC.atom a).xsubs tr, d.ShoiqOK T inds := by
  intro d hd
  simp only [XC.xsubs, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd; exact ⟨trivial, by simp, by simp, by simp⟩

/-- The answer for the subject `a` over the candidates `Q`. -/
def RAnswer (O : XTBox) (inds : List Nat) (A : XABox) (E : List XC) (j : Nat) (Q : List Nat)
    (a : Nat) (u : Bool) (subs : Nat → Prop) : Prop :=
  (u = true ∧ RCloses (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E)
      (NS.init (aAdd A j (.atom a)) inds)) ∨
  (u = false ∧ ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S ∧
      RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S ∧ ¬ S.Clash (xtop O).rias ∧
      ∀ b ∈ Q, subs b ↔ ((⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧
        RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
          (NS.init (aAdd A j (subT a b)) inds)))

section

variable {O : XTBox} {inds : List Nat} {A : XABox} {j a : Nat} {E : List XC}
  (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
  (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
  (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
  (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
  (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
  (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)

include hO hjn hE htypes hroles hdiff in
theorem nside_subject :
    NSide (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) inds (aAdd A j (.atom a)) := by
  have hE' : ∀ e ∈ (aAdd A j (.atom a)).types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans,
      d.ShoiqOK (xtop O) inds := by
    intro e he d hd
    simp only [aAdd, List.map_cons, List.cons_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact atom_ok _ _ _ a d hd
    · exact hE e he d hd
  exact nside_frag hO hE' (by
      intro p hp; simp only [aAdd, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hjn
      · exact htypes p hp) hroles hdiff

include hfresh hAj in
/-- A closed subject test refutes every element of `A`. -/
theorem subject_closes_unsat
    (h : RCloses (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E)
      (NS.init (aAdd A j (.atom a)) inds)) :
    ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A → ∀ x, ¬ I.atom a x := by
  intro D I hI hA x hxa
  apply r_inconsistent_of_closes (xtop_sound O) h
  refine ⟨D, I.setInd j x, setInd_models I x hfresh hI, ?_⟩
  have hA' := setInd_modelsA I x hAj hA
  refine ⟨fun p hp => ?_, hA'.2.1, hA'.2.2⟩
  simp only [aAdd, List.mem_cons] at hp
  rcases hp with rfl | hp
  · show (I.setInd j x).sat (.atom a) ((I.setInd j x).ind j)
    rw [setInd_sat I j x _ (by simp [XC.NoNom])]
    simp only [XInterp.setInd, Function.update_self]
    exact hxa
  · exact hA'.1 p hp

include hO hjn hE htypes hroles hdiff in
/-- An open subject test gives a model of TBox and ABox with an element of
`A` whose named classes are exactly those in the label of the node of `j`. -/
theorem subject_open_model {S : NS}
    (hr : Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S)
    (hc : RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S)
    (hnc : ¬ S.Clash (xtop O).rias) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧ ∃ d, I.atom a d ∧
      ∀ b, I.atom b d ↔ (⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) := by
  have hside := nside_subject (a := a) hO hjn hE htypes hroles hdiff
  have hI := RReach.ninv (inds := inds) (A := aAdd A j (.atom a)) hside.closed hr
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl
      (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, hOI, hA, hx⟩ := nmodel_of_complete hI (rcomplete_ncomplete hI hc) hnc hjn
    hside.noW hside.selfS hside.simple hside.nom hO.1 (xtop_complete O)
    (fun p hp => (hside.types p hp).1)
    (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩) hside.diff
  have ha := hI.indA j hjn
  obtain ⟨d, hd, hat⟩ := hx _ ha.1 (NS.not_blk_short (by omega))
  have hla : (⟨.atom a, false⟩ : XS) ∈ S.label (S.ind j) :=
    hI.types (j, .atom a) List.mem_cons_self hjn
  refine ⟨D, I, hOI, ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩, d,
    (hat a).2 hla, fun b => hat b⟩

end

section ToOWL

variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
theorem xunsat_iff_owl {O : XTBox} {A : XABox} {a : Nat} :
    (∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A → ∀ x, ¬ I.atom a x) ↔
      OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a) := by
  constructor
  · intro hX DM Domain _ J hJ x hxa
    obtain ⟨h1, h2⟩ := xofOWL_models J hJ
    have ha := (xofOWL_sat (cn := cn) (rn := rn) (inm := inm) J (.atom a) x).2
      (by simpa [XC.toOWL, OWL.Interp.ext] using hxa)
    exact hX Domain _ h1 h2 x ha
  · intro hu D I hI hA x hxa
    have hm := xtoOWL_modelA hcn hrn hinm I x hI hA
    exact @hu OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hxa⟩

variable {O : XTBox} {inds : List Nat} {A : XABox} {j a : Nat} {E : List XC}
  (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
  (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
  (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
  (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
  (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
  (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)

include hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff in
/-- **Exactness of the KP-set answer over the restricted nominal search.** -/
theorem ranswer_exact {Q : List Nat} {u : Bool} {subs : Nat → Prop}
    (h : RAnswer O inds A E j Q a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, S, hr, hcomp, hnc, hsubs⟩
  · exact ⟨⟨fun _ => (xunsat_iff_owl hcn hrn hinm).1 (subject_closes_unsat hfresh hAj hc),
      fun _ => rfl⟩, by simp⟩
  · obtain ⟨D, I, hOI, hA, d, hda, hat⟩ :=
      subject_open_model hO hjn hE htypes hroles hdiff hr hcomp hnc
    refine ⟨?_, fun _ b hb => ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      intro hu
      exact (xunsat_iff_owl hcn hrn hinm).2 hu D I hOI hA d hda
    · have hiff := (r_subsumption_exactA (a := a) (b := b) (E := E) hO hjn hfresh hAj hE htypes
        hroles hdiff).2.2
      rw [hsubs b hb, ← xsub_iff_owl hcn hrn hinm, ← hiff]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        exact (hat b).1 (hiff.1 h D I hOI hA d hda)

include hO hjn hE htypes hroles hdiff in
/-- **Totality**: every subject has an answer (all searches terminate). -/
theorem ranswer_exists (Q : List Nat) : ∃ u subs, RAnswer O inds A E j Q a u subs := by
  have hside := nside_subject (a := a) hO hjn hE htypes hroles hdiff
  rcases r_decide (r_acc_side hside) with h | ⟨S, hr, hc, hnc⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, fun b => (⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧
      RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds),
      Or.inr ⟨rfl, S, hr, hc, hnc, fun _ _ => Iff.rfl⟩⟩

end ToOWL

end

end ContextCalculus.KoncludeHT
