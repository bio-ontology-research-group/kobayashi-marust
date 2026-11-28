import ContextCalculus.KoncludeHT.NRKPSet

/-!
# Model reuse across subjects and told subsumers (restricted nominal search)

Konclude does not test every candidate pair: a model found for one subject
refutes non-subsumptions for *every* named class it shows, and told
subsumers (read off the GCIs) are taken without a test.

* `state_model`: a complete clash-free state of any subject search gives
  one model of TBox and ABox in which *every* alive unblocked node has an
  element whose named classes are exactly the atoms of its label;
* `reuse_refutes`: so any node of such a state with `c` and without `b` in
  its label refutes `c ⊑ b`, whatever the subject of that search was
  (`Refuted`, `refuted_sound`, against OWL `owl_refuted`);
* `told_sound`: told subsumers (`Told`: reflexive–transitive closure of
  `a ⊑ … ⊓ b ⊓ …` GCIs with a named left-hand side) are entailed;
* `rkanswer_exact`, `rkanswer_exists`: the KP-set answer that accepts told
  subsumers without a test, and drops candidates refuted by any sound
  refutation set (such as `Refuted`, the models of other subjects) before
  the verification test, is exact against OWL and total.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {cn rn inm : Nat → OWL.IRI}

section

variable {O : XTBox} {inds : List Nat} {A : XABox} {j : Nat} {E : List XC}
  (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
  (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
  (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
  (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
  (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)

include hO hjn hE htypes hroles hdiff in
/-- **One model for all nodes of an open subject test.** -/
theorem state_model {a : Nat} {S : NS}
    (hr : Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S)
    (hc : RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S)
    (hnc : ¬ S.Clash (xtop O).rias) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∀ x ∈ S.alive, ¬ S.Blk x → ∃ d, ∀ b, I.atom b d ↔ (⟨.atom b, false⟩ : XS) ∈ S.label x := by
  have hside := nside_subject (a := a) hO hjn hE htypes hroles hdiff
  have hI := RReach.ninv (inds := inds) (A := aAdd A j (.atom a)) hside.closed hr
    (NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl
      (fun p hp => (hside.roles p hp).2.2))
  obtain ⟨D, I, hOI, hA, hx⟩ := nmodel_of_complete hI (rcomplete_ncomplete hI hc) hnc hjn
    hside.noW hside.selfS hside.simple hside.nom hO.1 (xtop_complete O)
    (fun p hp => (hside.types p hp).1)
    (fun p hp => ⟨(hside.roles p hp).1, (hside.roles p hp).2.1⟩) hside.diff
  refine ⟨D, I, hOI, ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩, ?_⟩
  intro x hxa hb
  obtain ⟨d, -, hat⟩ := hx x hxa hb
  exact ⟨d, hat⟩

end

/-- The pairs `(c, b)` refuted by the model of some complete clash-free
state of some subject test: a node with `c` and without `b`. -/
def Refuted (O : XTBox) (inds : List Nat) (A : XABox) (E : List XC) (j : Nat) (c b : Nat) : Prop :=
  ∃ a S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S ∧
    RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S ∧ ¬ S.Clash (xtop O).rias ∧
    ∃ x ∈ S.alive, ¬ S.Blk x ∧ (⟨.atom c, false⟩ : XS) ∈ S.label x ∧
      (⟨.atom b, false⟩ : XS) ∉ S.label x

section

variable {O : XTBox} {inds : List Nat} {A : XABox} {j : Nat} {E : List XC}
  (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
  (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
  (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
  (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
  (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)

include hO hjn hE htypes hroles hdiff in
/-- **Model reuse is sound**: a refuted pair is not a subsumption with
respect to TBox and ABox. -/
theorem refuted_sound {c b : Nat} (h : Refuted O inds A E j c b) :
    ¬ ∀ (D : Type) (I : XInterp D), I.modelsTBox O → I.modelsABox A →
      ∀ x, I.atom c x → I.atom b x := by
  obtain ⟨a, S, hr, hcomp, hnc, x, hx, hxb, hcx, hbx⟩ := h
  obtain ⟨D, I, hOI, hA, hm⟩ := state_model hO hjn hE htypes hroles hdiff hr hcomp hnc
  obtain ⟨d, hd⟩ := hm x hx hxb
  intro hall
  exact hbx ((hd b).1 (hall D I hOI hA d ((hd c).2 hcx)))

variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm hO hjn hE htypes hroles hdiff in
theorem owl_refuted {c b : Nat} (h : Refuted O inds A E j c b) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn c) (cn b) := by
  rw [← xsub_iff_owl hcn hrn hinm]
  exact refuted_sound hO hjn hE htypes hroles hdiff h

end

/-! ## Told subsumers -/

/-- The atoms of a conjunction. -/
def XC.conjAtoms : XC → List Nat
  | .atom a => [a]
  | .and c d => c.conjAtoms ++ d.conjAtoms
  | _ => []

theorem conjAtoms_sat {D : Type} (I : XInterp D) :
    ∀ (c : XC) (x : D), I.sat c x → ∀ b ∈ c.conjAtoms, I.atom b x := by
  intro c
  induction c with
  | atom a => intro x h b hb; simp [XC.conjAtoms] at hb; subst hb; exact h
  | and c d ihc ihd =>
      intro x h b hb
      simp only [XC.conjAtoms, List.mem_append] at hb
      rcases hb with hb | hb
      · exact ihc x h.1 b hb
      · exact ihd x h.2 b hb
  | _ => intro x _ b hb; simp [XC.conjAtoms] at hb

/-- Told subsumers: the reflexive–transitive closure of the GCIs
`a ⊑ … ⊓ b ⊓ …` with a named left-hand side. -/
inductive Told (O : XTBox) : Nat → Nat → Prop
  | refl (a : Nat) : Told O a a
  | step {a b c : Nat} : Told O a b → (∃ g ∈ O.gcis, g.lhs = .atom b ∧ c ∈ g.rhs.conjAtoms) →
      Told O a c

/-- **Told subsumers are sound.** -/
theorem told_sound {O : XTBox} {a b : Nat} (h : Told O a b) :
    ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.atom a x → I.atom b x := by
  intro D I hI x hx
  induction h with
  | refl => exact hx
  | step _ hg ih =>
      obtain ⟨g, hg, hl, hc⟩ := hg
      have := hI.1 g hg x (by rw [hl]; exact ih)
      exact conjAtoms_sat I _ x this _ hc

/-! ## The KP-set answer with told subsumers and model reuse -/

/-- The answer for the subject `a` over the candidates `Q`: told
subsumers are accepted without a test; the other candidates must be in the
label of the node of `j`, not refuted by `Ref`, and pass the verification
test. -/
def RKAnswer (O : XTBox) (inds : List Nat) (A : XABox) (E : List XC) (j : Nat) (Q : List Nat)
    (Ref : Nat → Nat → Prop) (a : Nat) (u : Bool) (subs : Nat → Prop) : Prop :=
  (u = true ∧ RCloses (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E)
      (NS.init (aAdd A j (.atom a)) inds)) ∨
  (u = false ∧ ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S ∧
      RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S ∧ ¬ S.Clash (xtop O).rias ∧
      ∀ b ∈ Q, subs b ↔ (Told O a b ∨ ((⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧ ¬ Ref a b ∧
        RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
          (NS.init (aAdd A j (subT a b)) inds))))

section ToOWL

variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

variable {O : XTBox} {inds : List Nat} {A : XABox} {j a : Nat} {E : List XC}
  (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
  (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
  (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
  (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
  (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
  (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds)

include hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff in
/-- **Exactness of the KP-set answer with told subsumers and any sound
refutation set** (for instance `Refuted`, the models of all subject tests:
`owl_refuted`). -/
theorem rkanswer_exact {Q : List Nat} {Ref : Nat → Nat → Prop}
    (hRef : ∀ c b, Ref c b → ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn c) (cn b))
    {u : Bool} {subs : Nat → Prop} (h : RKAnswer O inds A E j Q Ref a u subs) :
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
      rw [hsubs b hb]
      constructor
      · rintro (ht | ⟨-, -, hcl⟩)
        · rw [← xsub_iff_owl hcn hrn hinm]
          exact fun D I hI _ x hx => told_sound ht D I hI x hx
        · rw [← xsub_iff_owl hcn hrn hinm]; exact hiff.1 hcl
      · intro hent
        refine Or.inr ⟨?_, fun hR => hRef a b hR hent, ?_⟩
        · exact (hat b).1 (((xsub_iff_owl hcn hrn hinm).2 hent) D I hOI hA d hda)
        · exact hiff.2 ((xsub_iff_owl hcn hrn hinm).2 hent)

include hO hjn hE htypes hroles hdiff in
/-- **Totality** of the answer with told subsumers and model reuse. -/
theorem rkanswer_exists (Q : List Nat) (Ref : Nat → Nat → Prop) :
    ∃ u subs, RKAnswer O inds A E j Q Ref a u subs := by
  have hside := nside_subject (a := a) hO hjn hE htypes hroles hdiff
  rcases r_decide (r_acc_side hside) with h | ⟨S, hr, hc, hnc⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, fun b => Told O a b ∨ ((⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧
      ¬ Ref a b ∧ RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds)),
      Or.inr ⟨rfl, S, hr, hc, hnc, fun _ _ => Iff.rfl⟩⟩

include hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff in
/-- The answer with told subsumers and reuse of every subject's model
(`Ref = Refuted`) is exact. -/
theorem rkanswer_reuse_exact {Q : List Nat} {u : Bool} {subs : Nat → Prop}
    (h : RKAnswer O inds A E j Q (Refuted O inds A E j) a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) :=
  rkanswer_exact hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff
    (fun _ _ hR => owl_refuted hO hjn hE htypes hroles hdiff hcn hrn hinm hR) h

end ToOWL

end

end ContextCalculus.KoncludeHT
