import ContextCalculus.KoncludeHT.DCountDisj

/-!
# A fresh data super-role is conservative

`ddataC_disj_exact` needs a data role `u` above every data role (`SupD`), so
that the count axioms on `u` bound the values of a finite type over all data
roles together.  User input need not have one.  Here the super-role is added
by the translation: `supS S u` adds a fresh name `u` to the data roles,
`supO S O u` adds the inclusions `n ⊑ u` for every data role `n` of `S`.

* `sat_withRole`: changing the interpretation of the role `u` does not change
  the meaning of a concept that does not mention `u` (`XC.NoR`); every
  concept of the fragment avoids a fresh `u` (`noR_of_objC`).
* `isD_up`: a two-sorted model of the input gives one of the extended input,
  with `u` interpreted as the union of the data roles; `isD_down`: a model of
  the extended input gives one of the input (with `u` empty).  Hence
  `supD_conservative`: the input has a two-sorted model with the
  disjointness exactly when the extended input has.
* The extended input meets every hypothesis of `ddataC_disj_exact` whenever
  the input meets them without `SupD` (`dFrag_sup`, `simple_sup`,
  `simple_sup_u`, `sok_sup`, `dMax_sup`), so `ddataC_disj_exact_fresh`: the
  restricted search with the disjointness clash on the translation of the
  extended input terminates and closes exactly when the *original* input has
  no two-sorted model with the disjointness.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

/-- The data signature with the extra data role `u`. -/
def supS (S : DSig) (u : Nat) : DSig := { S with dr := S.dr ++ [u] }

/-- The inclusions `n ⊑ u` for every data role `n`. -/
def supR (S : DSig) (u : Nat) : List RIA := S.dr.map fun n => ⟨⟨n, false⟩, ⟨u, false⟩⟩

/-- The TBox with the inclusions into `u`. -/
def supO (S : DSig) (O : XTBox) (u : Nat) : XTBox := { O with rias := O.rias ++ supR S u }

/-- `u` is a fresh role name. -/
structure FreshD (S : DSig) (O : XTBox) (u : Nat) : Prop where
  ndr : u ∉ S.dr
  norl : u ∉ S.orl
  ntrans : u ∉ O.trans

/-- Concepts that do not mention the role name `u`. -/
def XC.NoR (u : Nat) : XC → Prop
  | .not c => c.NoR u
  | .and c d => c.NoR u ∧ d.NoR u
  | .or c d => c.NoR u ∧ d.NoR u
  | .some r c => r.name ≠ u ∧ c.NoR u
  | .all r c => r.name ≠ u ∧ c.NoR u
  | .atLeast _ r c => r.name ≠ u ∧ c.NoR u
  | .atMost _ r c => r.name ≠ u ∧ c.NoR u
  | .self r => r.name ≠ u
  | .allw w c => (∀ r ∈ w, r.name ≠ u) ∧ c.NoR u
  | _ => True

theorem noR_of_dataC {da : List Nat} {u : Nat} : ∀ c : XC, c.DataC da → c.NoR u := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | top => intro; trivial
  | bottom => intro; trivial
  | atom _ => intro; trivial
  | _ => intro h; exact absurd h id

theorem name_ne_of_oRole {S : DSig} {u : Nat} (hu : u ∉ S.orl) {r : Role} (h : ORole S r) :
    r.name ≠ u := fun e => hu (e ▸ h.1)

theorem name_ne_of_dRole {S : DSig} {u : Nat} (hu : u ∉ S.dr) {r : Role} (h : DRole S r) :
    r.name ≠ u := fun e => hu (e ▸ h.2)

theorem noR_of_objC {S : DSig} {u : Nat} (h1 : u ∉ S.dr) (h2 : u ∉ S.orl) :
    ∀ c : XC, c.ObjC S → c.NoR u := by
  have q : ∀ (r : Role) (c : XC), (c.ObjC S → c.NoR u) →
      ((ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)) → r.name ≠ u ∧ c.NoR u := by
    rintro r c ih (⟨hr, hc⟩ | ⟨hr, hc⟩)
    · exact ⟨name_ne_of_oRole h2 hr, ih hc⟩
    · exact ⟨name_ne_of_dRole h1 hr, noR_of_dataC c hc⟩
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | some r c ih => exact q r c ih
  | all r c ih => exact q r c ih
  | atLeast _ r c ih => exact q r c ih
  | atMost _ r c ih => exact q r c ih
  | self r => exact fun h => name_ne_of_oRole h2 h
  | allw _ _ _ => intro h; exact absurd h id
  | top => intro; trivial
  | bottom => intro; trivial
  | atom _ => intro; trivial
  | nom _ => intro; trivial

/-! ## Reinterpreting one role -/

/-- `I` with the role `u` reinterpreted as `R`. -/
def XInterp.withRole {D : Type} (I : XInterp D) (u : Nat) (R : D → D → Prop) : XInterp D :=
  ⟨I.atom, fun n => if n = u then R else I.role n, I.ind⟩

section WithRole

variable {D : Type} (I : XInterp D) {u : Nat} {R : D → D → Prop}

theorem withRole_role_ne {n : Nat} (h : n ≠ u) {x y : D} :
    (I.withRole u R).role n x y ↔ I.role n x y := by
  simp [XInterp.withRole, h]

theorem withRole_role_eq {x y : D} : (I.withRole u R).role u x y ↔ R x y := by
  simp [XInterp.withRole]

theorem rel_withRole {r : Role} (h : r.name ≠ u) (x y : D) :
    (I.withRole u R).rel r x y ↔ I.rel r x y := by
  rcases r with ⟨n, b⟩
  have h' : n ≠ u := h
  cases b <;> simp [XInterp.rel, XInterp.toInterp, Interp.rel, XInterp.withRole, h']

theorem wordRel_withRole : ∀ (w : List Role), (∀ r ∈ w, r.name ≠ u) → ∀ x y : D,
    ((I.withRole u R).wordRel w x y ↔ I.wordRel w x y) := by
  intro w
  induction w with
  | nil => intro _ x y; exact Iff.rfl
  | cons r w ih =>
    intro hw x y
    simp only [XInterp.wordRel]
    have h1 := rel_withRole I (R := R) (hw r (by simp))
    have h2 := ih (fun r' hr' => hw r' (by simp [hr']))
    simp only [h1, h2]

/-- **Concepts not mentioning `u` keep their meaning** when `u` is
reinterpreted. -/
theorem sat_withRole : ∀ c : XC, c.NoR u → ∀ x : D, ((I.withRole u R).sat c x ↔ I.sat c x) := by
  intro c
  induction c with
  | top => intros; exact Iff.rfl
  | bottom => intros; exact Iff.rfl
  | atom _ => intros; exact Iff.rfl
  | nom _ => intros; exact Iff.rfl
  | not c ih => intro hc x; simp only [XInterp.sat, ih hc]
  | and c d ihc ihd => intro hc x; simp only [XInterp.sat, ihc hc.1, ihd hc.2]
  | or c d ihc ihd => intro hc x; simp only [XInterp.sat, ihc hc.1, ihd hc.2]
  | some r c ih => intro hc x; simp only [XInterp.sat, ih hc.2, rel_withRole I hc.1]
  | all r c ih => intro hc x; simp only [XInterp.sat, ih hc.2, rel_withRole I hc.1]
  | atLeast n r c ih => intro hc x; simp only [XInterp.sat, ih hc.2, rel_withRole I hc.1]
  | atMost n r c ih => intro hc x; simp only [XInterp.sat, ih hc.2, rel_withRole I hc.1]
  | self r => intro hc x; simp only [XInterp.sat, rel_withRole I hc]
  | allw w c ih => intro hc x; simp only [XInterp.sat, ih hc.2, wordRel_withRole I w hc.1]

theorem disj_withRole {S : DSig} (h1 : u ∉ S.dr) (h2 : u ∉ S.orl) {dj : List (Role × Role)}
    (hs : DisjSorted S dj) : (I.withRole u R).modelsDisj dj ↔ I.modelsDisj dj := by
  have hn : ∀ p ∈ dj, p.1.name ≠ u ∧ p.2.name ≠ u := by
    intro p hp
    rcases hs p hp with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨name_ne_of_oRole h2 a, name_ne_of_oRole h2 b⟩
    · exact ⟨name_ne_of_dRole h1 a, name_ne_of_dRole h1 b⟩
  constructor
  · intro h p hp x y hxy
    exact h p hp x y ⟨(rel_withRole I (hn p hp).1 x y).2 hxy.1, (rel_withRole I (hn p hp).2 x y).2 hxy.2⟩
  · intro h p hp x y hxy
    exact h p hp x y ⟨(rel_withRole I (hn p hp).1 x y).1 hxy.1, (rel_withRole I (hn p hp).2 x y).1 hxy.2⟩

end WithRole

/-! ## Conservativity of the super-role -/

section Cons

variable {S : DSig} {axD : List XGCI} {O : XTBox} {A : XABox} {u : Nat}

theorem mem_supR {a : RIA} : a ∈ supR S u ↔ ∃ n ∈ S.dr, a = ⟨⟨n, false⟩, ⟨u, false⟩⟩ := by
  simp only [supR, List.mem_map]
  exact ⟨fun ⟨n, hn, e⟩ => ⟨n, hn, e.symm⟩, fun ⟨n, hn, e⟩ => ⟨n, hn, e.symm⟩⟩

theorem ria_ne (hF : DFrag S axD O A) (hf : FreshD S O u) :
    ∀ a ∈ O.rias, a.sub.name ≠ u ∧ a.sup.name ≠ u := by
  intro a ha
  rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨name_ne_of_oRole hf.norl h1, name_ne_of_oRole hf.norl h2⟩
  · exact ⟨name_ne_of_dRole hf.ndr h1, name_ne_of_dRole hf.ndr h2⟩

/-- The model of the extended input: `u` is the union of the data roles. -/
def upI {D : Type} (S : DSig) (u : Nat) (I : XInterp D) : XInterp D :=
  I.withRole u (fun x y => ∃ m ∈ S.dr, I.role m x y)

/-- **A model of the input gives a model of the extended input**, with `u`
interpreted as the union of the data roles. -/
theorem isD_up {V Ob : Type} {ext : Nat → V → Prop} {I : XInterp (Ob ⊕ V)}
    (hF : DFrag S axD O A) (hf : FreshD S O u) (hM : IsDModel S ext O A I) :
    IsDModel (supS S u) ext (supO S O u) A (upI S u I) where
  dsort n hn x y h := by
    have hn' : n ∈ S.dr ∨ n = u := by simpa [supS] using hn
    by_cases hnu : n = u
    · subst hnu
      obtain ⟨m, hm, h'⟩ := (withRole_role_eq I).1 h
      exact hM.dsort m hm x y h'
    · exact hM.dsort n (hn'.resolve_right hnu) x y ((withRole_role_ne I hnu).1 h)
  osort n hn x y h := by
    have hn' : n ∉ S.dr ∧ n ≠ u := by simpa [supS] using hn
    exact hM.osort n hn'.1 x y ((withRole_role_ne I hn'.2).1 h)
  datom a ha v := hM.datom a ha v
  ind i := hM.ind i
  gcis g hg o h := by
    have hc := hF.gcis g hg
    rw [upI, sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ hc.1)] at h
    rw [upI, sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ hc.2)]
    exact hM.gcis g hg o h
  rias a ha := by
    rcases List.mem_append.1 ha with ha | ha
    · intro x y h
      have hn := ria_ne hF hf a ha
      rw [upI, rel_withRole I hn.1] at h
      rw [upI, rel_withRole I hn.2]
      exact hM.rias a ha x y h
    · obtain ⟨n, hn, rfl⟩ := mem_supR.1 ha
      intro x y h
      have hnu : n ≠ u := fun e => hf.ndr (e ▸ hn)
      simp only [rel_pos] at h ⊢
      exact (withRole_role_eq I).2 ⟨n, hn, (withRole_role_ne I hnu).1 h⟩
  trans n hn x y z h1 h2 := by
    have hnu : n ≠ u := fun e => hf.ntrans (e ▸ hn)
    exact (withRole_role_ne I hnu).2 (hM.trans n hn x y z ((withRole_role_ne I hnu).1 h1)
      ((withRole_role_ne I hnu).1 h2))
  abox := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => hM.abox.2.2 p hp⟩
    · rw [upI, sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ (hF.types p hp).2)]
      exact hM.abox.1 p hp
    · rw [upI, rel_withRole I (name_ne_of_oRole hf.norl (hF.roles p hp).1)]
      exact hM.abox.2.1 p hp

/-- **A model of the extended input gives a model of the input** (`u`
empty). -/
theorem isD_down {V Ob : Type} {ext : Nat → V → Prop} {I : XInterp (Ob ⊕ V)}
    (hF : DFrag S axD O A) (hf : FreshD S O u) (hM : IsDModel (supS S u) ext (supO S O u) A I) :
    IsDModel S ext O A (I.withRole u fun _ _ => False) where
  dsort n hn x y h := by
    have hnu : n ≠ u := fun e => hf.ndr (e ▸ hn)
    exact hM.dsort n (by simp [supS, hn]) x y ((withRole_role_ne I hnu).1 h)
  osort n hn x y h := by
    by_cases hnu : n = u
    · subst hnu; exact ((withRole_role_eq I).1 h).elim
    · exact hM.osort n (by simp [supS, hn, hnu]) x y ((withRole_role_ne I hnu).1 h)
  datom a ha v := hM.datom a ha v
  ind i := hM.ind i
  gcis g hg o h := by
    have hc := hF.gcis g hg
    rw [sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ hc.1)] at h
    rw [sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ hc.2)]
    exact hM.gcis g hg o h
  rias a ha := by
    intro x y h
    have hn := ria_ne hF hf a ha
    rw [rel_withRole I hn.1] at h
    rw [rel_withRole I hn.2]
    exact hM.rias a (List.mem_append_left _ ha) x y h
  trans n hn x y z h1 h2 := by
    have hnu : n ≠ u := fun e => hf.ntrans (e ▸ hn)
    exact (withRole_role_ne I hnu).2 (hM.trans n hn x y z ((withRole_role_ne I hnu).1 h1)
      ((withRole_role_ne I hnu).1 h2))
  abox := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => hM.abox.2.2 p hp⟩
    · rw [sat_withRole I _ (noR_of_objC hf.ndr hf.norl _ (hF.types p hp).2)]
      exact hM.abox.1 p hp
    · rw [rel_withRole I (name_ne_of_oRole hf.norl (hF.roles p hp).1)]
      exact hM.abox.2.1 p hp

/-- **Adding a fresh data super-role is conservative**: the input has a
two-sorted model with the disjointness exactly when the extended input has
(concepts and axioms of the input do not mention `u`, and `u` is read as the
union of the data roles). -/
theorem supD_conservative {V : Type} {ext : Nat → V → Prop} {dj : List (Role × Role)}
    (hF : DFrag S axD O A) (hf : FreshD S O u) (hs : DisjSorted S dj) :
    (∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj) ↔
      ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel (supS S u) ext (supO S O u) A I ∧
        I.modelsDisj dj := by
  constructor
  · rintro ⟨Ob, I, hM, hd⟩
    exact ⟨Ob, upI S u I, isD_up hF hf hM, (disj_withRole I hf.ndr hf.norl hs).2 hd⟩
  · rintro ⟨Ob, I, hM, hd⟩
    exact ⟨Ob, _, isD_down hF hf hM, (disj_withRole I hf.ndr hf.norl hs).2 hd⟩

/-! ## The extended input meets the hypotheses of `ddataC_disj_exact` -/

theorem oRole_sup (hu : u ∉ S.orl) {r : Role} (h : ORole S r) : ORole (supS S u) r :=
  ⟨h.1, by simp [supS, h.2, name_ne_of_oRole hu h]⟩

theorem dRole_sup {r : Role} (h : DRole S r) : DRole (supS S u) r :=
  ⟨h.1, by simp [supS, h.2]⟩

theorem objC_sup (hu : u ∉ S.orl) : ∀ c : XC, c.ObjC S → c.ObjC (supS S u) := by
  have q : ∀ (r : Role) (c : XC), (c.ObjC S → c.ObjC (supS S u)) →
      ((ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)) →
      ((ORole (supS S u) r ∧ c.ObjC (supS S u)) ∨ (DRole (supS S u) r ∧ c.DataC (supS S u).da)) :=
    fun r c ih h => h.imp (fun h => ⟨oRole_sup hu h.1, ih h.2⟩) (fun h => ⟨dRole_sup h.1, h.2⟩)
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | some r c ih => exact q r c ih
  | all r c ih => exact q r c ih
  | atLeast _ r c ih => exact q r c ih
  | atMost _ r c ih => exact q r c ih
  | self r => exact oRole_sup hu
  | allw _ _ _ => exact id
  | top => exact id
  | bottom => exact id
  | atom _ => exact id
  | nom _ => exact id

theorem dFrag_sup (hF : DFrag S axD O A) (hf : FreshD S O u) :
    DFrag (supS S u) axD (supO S O u) A where
  datda := hF.datda
  orl n hn := by
    have : n ≠ u := fun e => hf.norl (e ▸ hn)
    simp [supS, hF.orl n hn, this]
  oa := hF.oa
  gcis g hg := ⟨objC_sup hf.norl _ (hF.gcis g hg).1, objC_sup hf.norl _ (hF.gcis g hg).2⟩
  axD := hF.axD
  rias a ha := by
    rcases List.mem_append.1 ha with ha | ha
    · exact (hF.rias a ha).imp (fun h => ⟨oRole_sup hf.norl h.1, oRole_sup hf.norl h.2⟩)
        (fun h => ⟨dRole_sup h.1, dRole_sup h.2⟩)
    · obtain ⟨n, hn, rfl⟩ := mem_supR.1 ha
      exact Or.inr ⟨⟨rfl, by simp [supS, hn]⟩, ⟨rfl, by simp [supS]⟩⟩
  trans n hn := by
    have : n ≠ u := fun e => hf.ntrans (e ▸ hn)
    simp [supS, hF.trans n hn, this]
  types p hp := ⟨(hF.types p hp).1, objC_sup hf.norl _ (hF.types p hp).2⟩
  roles p hp := ⟨oRole_sup hf.norl (hF.roles p hp).1, (hF.roles p hp).2⟩
  diff := hF.diff

theorem disjSorted_sup (hu : u ∉ S.orl) {dj : List (Role × Role)} (hs : DisjSorted S dj) :
    DisjSorted (supS S u) dj := fun p hp =>
  (hs p hp).imp (fun h => ⟨oRole_sup hu h.1, oRole_sup hu h.2⟩)
    (fun h => ⟨dRole_sup h.1, dRole_sup h.2⟩)

theorem supD_sup (hu : u ∉ S.dr) : SupD (supS S u) (supO S O u) u := by
  refine ⟨by simp [supS], fun n hn => ?_⟩
  have hn' : n ∈ S.dr ∨ n = u := by simpa [supS] using hn
  rcases hn' with hn' | rfl
  · exact Or.inr (List.mem_append_right _ (mem_supR.2 ⟨n, hn', rfl⟩))
  · exact Or.inl rfl

/-- Inclusions into a role other than `u` do not use the new inclusions. -/
theorem subRole_sup {H : List RIA} (hH : ∀ a ∈ H, a.sub.name ≠ u ∧ a.sup.name ≠ u) {R t : Role}
    (h : SubRole (H ++ supR S u) R t) : t.name ≠ u → SubRole H R t := by
  induction h with
  | refl => intro; exact .refl _
  | @step s t _ hm ih =>
    intro ht
    have hm' : (⟨s, t⟩ : RIA) ∈ H ∨ (⟨s.inverse, t.inverse⟩ : RIA) ∈ H := by
      rcases hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact Or.inl hm
        · obtain ⟨n, -, e⟩ := mem_supR.1 hm
          exact absurd (congrArg (fun a : RIA => a.sup.name) e) ht
      · rcases List.mem_append.1 hm with hm | hm
        · exact Or.inr hm
        · obtain ⟨n, -, e⟩ := mem_supR.1 hm
          exact absurd (congrArg (fun a : RIA => a.sup.name) e) ht
    have hs : s.name ≠ u := by
      rcases hm' with hm' | hm'
      · exact (hH _ hm').1
      · exact (hH _ hm').1
    exact .step (ih hs) hm'

/-- Inclusions into `u` go through a data role. -/
theorem subRole_sup_u (hu : u ∉ S.dr) {H : List RIA} (hH : ∀ a ∈ H, a.sub.name ≠ u ∧ a.sup.name ≠ u)
    {R t : Role} (h : SubRole (H ++ supR S u) R t) :
    t.name = u → t = R ∨ ∃ n ∈ S.dr, SubRole H R ⟨n, t.inv⟩ := by
  induction h with
  | refl => intro; exact Or.inl rfl
  | @step s t h hm _ =>
    intro ht
    right
    rcases hm with hm | hm
    · rcases List.mem_append.1 hm with hm | hm
      · exact absurd ht (hH _ hm).2
      · obtain ⟨n, hn, e⟩ := mem_supR.1 hm
        have hs : s = ⟨n, false⟩ := (congrArg RIA.sub e : _)
        have ht' : t = ⟨u, false⟩ := (congrArg RIA.sup e : _)
        subst hs; subst ht'
        exact ⟨n, hn, subRole_sup hH h (fun e => hu (e ▸ hn))⟩
    · rcases List.mem_append.1 hm with hm | hm
      · exact absurd ht (hH _ hm).2
      · obtain ⟨n, hn, e⟩ := mem_supR.1 hm
        have hs : s.inverse = ⟨n, false⟩ := (congrArg RIA.sub e : _)
        have ht' : t.inverse = ⟨u, false⟩ := (congrArg RIA.sup e : _)
        obtain ⟨sn, sb⟩ := s
        obtain ⟨tn, tb⟩ := t
        simp only [Role.inverse, Role.mk.injEq] at hs ht'
        obtain ⟨rfl, hsb⟩ := hs
        obtain ⟨rfl, htb⟩ := ht'
        have : sb = true := by simpa using hsb
        have : tb = true := by simpa using htb
        subst sb; subst tb
        exact ⟨sn, hn, subRole_sup hH h (fun e => hu (e ▸ hn))⟩

/-- Simplicity of a role other than `u` carries over. -/
theorem simple_sup {H : List RIA} (hH : ∀ a ∈ H, a.sub.name ≠ u ∧ a.sup.name ≠ u) {tr : List Nat}
    {r : Role} (hr : r.name ≠ u) (h : ∀ R : Role, R.name ∈ tr → ¬ SubRole H R r) :
    ∀ R : Role, R.name ∈ tr → ¬ SubRole (H ++ supR S u) R r :=
  fun R hR hs => h R hR (subRole_sup hH hs hr)

/-- `u` is simple when the data roles are and `u` is not transitive. -/
theorem simple_sup_u (hu : u ∉ S.dr) {H : List RIA} (hH : ∀ a ∈ H, a.sub.name ≠ u ∧ a.sup.name ≠ u)
    {tr : List Nat} (htr : u ∉ tr) (hsd : ∀ n ∈ S.dr, ∀ R : Role, R.name ∈ tr → ¬ SubRole H R ⟨n, false⟩) :
    ∀ R : Role, R.name ∈ tr → ¬ SubRole (H ++ supR S u) R ⟨u, false⟩ := by
  intro R hR hs
  rcases subRole_sup_u hu hH hs rfl with e | ⟨n, hn, hs'⟩
  · subst e; exact htr hR
  · exact hsd n hn R hR hs'

theorem sok_sup {T T' : XTerm} {inds : List Nat}
    (hT : ∀ r : Role, r.name ≠ u → Simple T r → Simple T' r) :
    ∀ c : XC, c.NoR u → c.SOK T inds → c.SOK T' inds := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun hc h => ⟨ihc hc.1 h.1, ihd hc.2 h.2⟩
  | or c d ihc ihd => exact fun hc h => ⟨ihc hc.1 h.1, ihd hc.2 h.2⟩
  | some r c ih => exact fun hc h => ih hc.2 h
  | all r c ih => exact fun hc h => ih hc.2 h
  | atLeast _ r c ih => exact fun hc h => ⟨hT r hc.1 h.1, ih hc.2 h.2⟩
  | atMost _ r c ih => exact fun hc h => ⟨hT r hc.1 h.1, ih hc.2 h.2⟩
  | self r => exact fun hc h => hT r hc h
  | allw _ _ _ => exact fun _ h => h
  | top => exact fun _ h => h
  | bottom => exact fun _ h => h
  | atom _ => exact fun _ h => h
  | nom _ => exact fun _ h => h

theorem dq_name_ne : ∀ c : XC, c.NoR u → ∀ q ∈ c.dq, qname q ≠ u := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd =>
    intro hc q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ihc hc.1 q hq
    · exact ihd hc.2 q hq
  | or c d ihc ihd =>
    intro hc q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ihc hc.1 q hq
    · exact ihd hc.2 q hq
  | some r c ih =>
    intro hc q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc.1
    · exact ih hc.2 q hq
  | all r c ih =>
    intro hc q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc.1
    · exact ih hc.2 q hq
  | atLeast _ r c ih =>
    intro hc q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc.1
    · exact ih hc.2 q hq
  | atMost _ r c ih =>
    intro hc q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc.1
    · exact ih hc.2 q hq
  | _ => intro _ q hq; simp [XC.dq] at hq

/-- The fresh role needs no values: `dMax` does not change. -/
theorem dMax_sup (hF : DFrag S axD O A) (hf : FreshD S O u) :
    dMax (supS S u) (supO S O u) A = dMax S O A := by
  have h0 : roleMax O A u = 0 := by
    have : (dqL O A).filter (fun q => Decidable.decide (qname q = u)) = [] := by
      apply List.filter_eq_nil_iff.2
      intro q hq
      simp only [decide_eq_true_eq]
      simp only [dqL, List.mem_append, List.mem_flatMap] at hq
      rcases hq with ⟨g, hg, hq⟩ | ⟨p, hp, hq⟩
      · rcases hq with hq | hq
        · exact dq_name_ne _ (noR_of_objC hf.ndr hf.norl _ (hF.gcis g hg).1) q hq
        · exact dq_name_ne _ (noR_of_objC hf.ndr hf.norl _ (hF.gcis g hg).2) q hq
      · exact dq_name_ne _ (noR_of_objC hf.ndr hf.norl _ (hF.types p hp).2) q hq
    simp only [roleMax, this, List.map_nil, List.foldr_nil]
  show ((S.dr ++ [u]).map (roleMax O A)).sum = dMax S O A
  simp [dMax, h0]

end Cons

section Search

variable {S : DSig} {axD : List XGCI} {cax : List (XC × Nat)} {O : XTBox} {A : XABox}
  {inds : List Nat} {dj : List (Role × Role)}

/-- **Exact consistency with disjoint data properties and value counts for
user input without a data super-role.**  The translation adds a fresh data
role `u` above every data role (`supS`, `supO`); the restricted search with
the disjointness clash on the translation of the extended input terminates
and closes exactly when the *original* input has no two-sorted model with
the disjointness.  The hypotheses are those of `ddataC_disj_exact` on the
input, without `SupD`, plus freshness of `u`. -/
theorem ddataC_disj_exact_fresh {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hcD : ∀ p ∈ cax, p.1.DataC S.da) (hsimp : ∀ n ∈ S.dr, Simple (xtop O) ⟨n, false⟩)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hs : DisjSorted S dj) (hsimpD : ∀ p ∈ dj, Simple (xtop O) p.1 ∧ Simple (xtop O) p.2)
    {u : Nat} (hf : FreshD S O u) (hD : DMapOK S ext axD cax (dMax S O A))
    {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextD (xtop (dElimC (supS S u) axD cax (supO S O u)))
      (nclFrag (dElimC (supS S u) axD cax (supO S O u)) (dElimA (supS S u) A) inds []) dj T T')
      (NS.init (dElimA (supS S u) A) inds) ∧
    (RClosesD (xtop (dElimC (supS S u) axD cax (supO S O u)))
        (nclFrag (dElimC (supS S u) axD cax (supO S O u)) (dElimA (supS S u) A) inds []) dj
        (NS.init (dElimA (supS S u) A) inds) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj) := by
  have hH := ria_ne hF hf
  have hdj : ∀ p ∈ dj, p.1.name ≠ u ∧ p.2.name ≠ u := by
    intro p hp
    rcases hs p hp with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨name_ne_of_oRole hf.norl a, name_ne_of_oRole hf.norl b⟩
    · exact ⟨name_ne_of_dRole hf.ndr a, name_ne_of_dRole hf.ndr b⟩
  have hT : ∀ r : Role, r.name ≠ u → Simple (xtop O) r → Simple (xtop (supO S O u)) r :=
    fun r hr h => simple_sup (S := S) hH hr h
  have hsimp' : ∀ n ∈ (supS S u).dr, Simple (xtop (supO S O u)) ⟨n, false⟩ := by
    intro n hn
    have hn' : n ∈ S.dr ∨ n = u := by simpa [supS] using hn
    rcases hn' with hn' | rfl
    · exact hT _ (fun e => hf.ndr (e ▸ hn')) (hsimp n hn')
    · exact simple_sup_u (S := S) hf.ndr hH hf.ntrans hsimp
  have hSO' : ∀ g ∈ (supO S O u).gcis, g.lhs.SOK (xtop (supO S O u)) inds ∧
      g.rhs.SOK (xtop (supO S O u)) inds := fun g hg =>
    ⟨sok_sup hT _ (noR_of_objC hf.ndr hf.norl _ (hF.gcis g hg).1) (hSO g hg).1,
      sok_sup hT _ (noR_of_objC hf.ndr hf.norl _ (hF.gcis g hg).2) (hSO g hg).2⟩
  have hSA' : ∀ p ∈ A.types, p.2.SOK (xtop (supO S O u)) inds := fun p hp =>
    sok_sup hT _ (noR_of_objC hf.ndr hf.norl _ (hF.types p hp).2) (hSA p hp)
  have hsimpD' : ∀ p ∈ dj, Simple (xtop (dElimC (supS S u) axD cax (supO S O u))) p.1 ∧
      Simple (xtop (dElimC (supS S u) axD cax (supO S O u))) p.2 := fun p hp =>
    ⟨hT _ (hdj p hp).1 (hsimpD p hp).1, hT _ (hdj p hp).2 (hsimpD p hp).2⟩
  have hD' : DMapOK (supS S u) ext axD cax (dMax (supS S u) (supO S O u) A) := by
    rw [dMax_sup hF hf]; exact ⟨hD.valid, hD.count, hD.real⟩
  obtain ⟨h1, h2⟩ := ddataC_disj_exact (dFrag_sup hF hf) hcD hsimp' hSO' hSA' hai
    (disjSorted_sup hf.norl hs) hsimpD' (supD_sup hf.ndr) hD' hi₀
  exact ⟨h1, h2.trans (not_congr (supD_conservative hF hf hs).symm)⟩

end Search

end

end ContextCalculus.KoncludeHT
