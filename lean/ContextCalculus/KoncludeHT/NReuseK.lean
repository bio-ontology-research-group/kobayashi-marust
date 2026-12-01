import ContextCalculus.KoncludeHT.NReuseNV

/-!
# Known subsumers beyond told ones: the port's definition-containment closure

The port seeds the KP-set with more than the told subsumers of `NReuse`
(`source_named_subsumer_closure_seeded` in `bridge.rs`): besides TOLD
(`N ⊑ … ⊓ M ⊓ …`) it applies DEFINITION: whenever the input has `D ⊑ M` and
every top-level conjunct of `D` is already known for `N`, then `N ⊑ M`.
That is not in `Told` (e.g. `N ⊑ A ⊓ ∃r.B`, `A ⊓ ∃r.B ⊑ M`: `known_not_told`).

`Known O a c` is the closure under both rules over top-level conjuncts
(`XC.conjs`); `known_sound`: every known conjunct holds in every model;
`told_known`: `Told ⊆ Known`.  The answer `RKAnswerK` accepts known
subsumers without a test and is exact and total (`rkanswerK_exact`,
`rkanswerK_reuse_exact`, `rkanswerK_exists`); witness
`rkanswerK_nonvacuous`.
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {cn rn inm : Nat → OWL.IRI}

/-- Top-level conjuncts. -/
def XC.conjs : XC → List XC
  | .and c d => c.conjs ++ d.conjs
  | .top => []
  | c => [c]

theorem conjs_sat {D : Type} (I : XInterp D) : ∀ (c : XC) (x : D), I.sat c x ↔ ∀ d ∈ c.conjs, I.sat d x := by
  intro c
  induction c with
  | and c d ihc ihd =>
      intro x
      simp only [XInterp.sat, XC.conjs, List.mem_append, ihc x, ihd x]
      constructor
      · rintro ⟨h1, h2⟩ e (he | he)
        · exact h1 e he
        · exact h2 e he
      · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  | top => intro x; simp [XInterp.sat, XC.conjs]
  | _ => intro x; simp [XC.conjs]

theorem conjAtoms_conjs : ∀ (c : XC) (b : Nat), b ∈ c.conjAtoms → XC.atom b ∈ c.conjs := by
  intro c
  induction c with
  | atom a => intro b hb; simp [XC.conjAtoms] at hb; subst hb; simp [XC.conjs]
  | and c d ihc ihd =>
      intro b hb
      simp only [XC.conjAtoms, List.mem_append] at hb
      simp only [XC.conjs, List.mem_append]
      exact hb.imp (ihc b) (ihd b)
  | _ => intro b hb; simp [XC.conjAtoms] at hb

/-- Known conjuncts of the named class `a`: `a` itself, and every conjunct
of the right-hand side of a GCI whose left-hand side has only known
conjuncts (TOLD when the left-hand side is a name, DEFINITION otherwise). -/
inductive Known (O : XTBox) (a : Nat) : XC → Prop
  | self : Known O a (.atom a)
  | defn {g : XGCI} {d : XC} : g ∈ O.gcis → (∀ e ∈ g.lhs.conjs, Known O a e) → d ∈ g.rhs.conjs →
      Known O a d

/-- **Known conjuncts are sound.** -/
theorem known_sound {O : XTBox} {a : Nat} {c : XC} (h : Known O a c) :
    ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.atom a x → I.sat c x := by
  intro D I hI x hx
  induction h with
  | self => exact hx
  | defn hg _ hd ih =>
      have hl := (conjs_sat I _ x).2 ih
      exact (conjs_sat I _ x).1 (hI.1 _ hg x hl) _ hd

theorem told_known {O : XTBox} {a b : Nat} (h : Told O a b) : Known O a (.atom b) := by
  induction h with
  | refl => exact .self
  | step _ hg ih =>
      obtain ⟨g, hg, hl, hc⟩ := hg
      exact .defn hg (fun e he => by rw [hl] at he; simp [XC.conjs] at he; subst he; exact ih)
        (conjAtoms_conjs _ _ hc)

/-- The answer with known subsumers (told and definition closure) and any
refutation set. -/
def RKAnswerK (O : XTBox) (inds : List Nat) (A : XABox) (E : List XC) (j : Nat) (Q : List Nat)
    (Ref : Nat → Nat → Prop) (a : Nat) (u : Bool) (subs : Nat → Prop) : Prop :=
  (u = true ∧ RCloses (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E)
      (NS.init (aAdd A j (.atom a)) inds)) ∨
  (u = false ∧ ∃ S, Relation.ReflTransGen (RNextC (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E))
      (NS.init (aAdd A j (.atom a)) inds) S ∧
      RComplete (xtop O) (nclFrag O (aAdd A j (.atom a)) inds E) S ∧ ¬ S.Clash (xtop O).rias ∧
      ∀ b ∈ Q, subs b ↔ (Known O a (.atom b) ∨ ((⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧
        ¬ Ref a b ∧ RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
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
/-- **Exactness of the KP-set answer with known subsumers** (told and
definition closure) and any sound refutation set. -/
theorem rkanswerK_exact {Q : List Nat} {Ref : Nat → Nat → Prop}
    (hRef : ∀ c b, Ref c b → ¬ OWL.EntailsSub (O.toOWL cn rn inm A) (cn c) (cn b))
    {u : Bool} {subs : Nat → Prop} (h : RKAnswerK O inds A E j Q Ref a u subs) :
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
          exact fun D I hI _ x hx => known_sound ht D I hI x hx
        · rw [← xsub_iff_owl hcn hrn hinm]; exact hiff.1 hcl
      · intro hent
        refine Or.inr ⟨?_, fun hR => hRef a b hR hent, ?_⟩
        · exact (hat b).1 (((xsub_iff_owl hcn hrn hinm).2 hent) D I hOI hA d hda)
        · exact hiff.2 ((xsub_iff_owl hcn hrn hinm).2 hent)

include hO hjn hE htypes hroles hdiff in
/-- **Totality** of the answer with known subsumers. -/
theorem rkanswerK_exists (Q : List Nat) (Ref : Nat → Nat → Prop) :
    ∃ u subs, RKAnswerK O inds A E j Q Ref a u subs := by
  have hside := nside_subject (a := a) hO hjn hE htypes hroles hdiff
  rcases r_decide (r_acc_side hside) with h | ⟨S, hr, hc, hnc⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, fun b => Known O a (.atom b) ∨ ((⟨.atom b, false⟩ : XS) ∈ S.label (S.ind j) ∧
      ¬ Ref a b ∧ RCloses (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E)
        (NS.init (aAdd A j (subT a b)) inds)),
      Or.inr ⟨rfl, S, hr, hc, hnc, fun _ _ => Iff.rfl⟩⟩

include hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff in
/-- Known subsumers with reuse of every subject's model. -/
theorem rkanswerK_reuse_exact {Q : List Nat} {u : Bool} {subs : Nat → Prop}
    (h : RKAnswerK O inds A E j Q (Refuted O inds A E j) a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm A) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) :=
  rkanswerK_exact hcn hrn hinm hO hjn hfresh hAj hE htypes hroles hdiff
    (fun _ _ hR => owl_refuted hO hjn hE htypes hroles hdiff hcn hrn hinm hR) h

end ToOWL

/-! ## Non-vacuity -/

theorem rkanswerK_nonvacuous (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) :
    ∃ u subs, RKAnswerK oCnt [0, 1] aEx [] 1 [0, 1] (Refuted oCnt [0, 1] aEx [] 1) 0 u subs ∧
      (u = true ↔ OWL.Unsatisfiable (oCnt.toOWL cn rn inm aEx) (cn 0)) ∧
      (u = false → ∀ b ∈ [0, 1], subs b ↔ OWL.EntailsSub (oCnt.toOWL cn rn inm aEx) (cn 0) (cn b)) := by
  have hfresh : ∀ g ∈ oCnt.gcis, g.lhs.NoNom 1 ∧ g.rhs.NoNom 1 := by
    intro g hg; simp [oCnt] at hg; subst hg; simp [XC.NoNom]
  have hAj : aEx.FreshInd 1 := ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
  obtain ⟨u, subs, h⟩ := rkanswerK_exists (a := 0) (E := []) (oCnt_frag [0, 1]) (j := 1) (by simp)
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) [0, 1]
    (Refuted oCnt [0, 1] aEx [] 1)
  exact ⟨u, subs, h, rkanswerK_reuse_exact hcn hrn hinm (oCnt_frag [0, 1]) (by simp) hfresh hAj
    (aEx_ok [0, 1]) (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) h⟩

/-- The DEFINITION rule goes beyond `Told`: `N ⊑ A ⊓ ∃r.B`,
`A ⊓ ∃r.B ⊑ M` give `M` as a known subsumer of `N` (`N, A, B, M` = 0, 1, 2,
3), which no told chain reaches. -/
def oDef : XTBox := ⟨[⟨.atom 0, .and (.atom 1) (.some ⟨0, false⟩ (.atom 2))⟩,
  ⟨.and (.atom 1) (.some ⟨0, false⟩ (.atom 2)), .atom 3⟩], [], [], []⟩

theorem known_not_told : Known oDef 0 (.atom 3) ∧ ¬ Told oDef 0 3 := by
  have h1 : Known oDef 0 (.atom 1) := .defn (g := oDef.gcis[0]) (by simp [oDef])
    (fun e he => by simp [oDef, XC.conjs] at he; subst he; exact .self) (by simp [oDef, XC.conjs])
  have h2 : Known oDef 0 (.some ⟨0, false⟩ (.atom 2)) := .defn (g := oDef.gcis[0]) (by simp [oDef])
    (fun e he => by simp [oDef, XC.conjs] at he; subst he; exact .self) (by simp [oDef, XC.conjs])
  refine ⟨.defn (g := oDef.gcis[1]) (by simp [oDef]) (fun e he => ?_) (by simp [oDef, XC.conjs]), ?_⟩
  · simp [oDef, XC.conjs] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  · have key : ∀ c, Told oDef 0 c → c = 0 ∨ c = 1 := by
      intro c h
      induction h with
      | refl => exact Or.inl rfl
      | step _ hg _ =>
          obtain ⟨g, hg, hl, hc⟩ := hg
          simp only [oDef, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · simp [XC.conjAtoms] at hc; exact Or.inr hc
          · simp at hl
    intro h
    rcases key 3 h with h | h <;> simp at h

end

end ContextCalculus.KoncludeHT
