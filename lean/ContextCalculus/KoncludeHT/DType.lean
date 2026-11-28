import ContextCalculus.KoncludeHT.RChainNV

/-!
# Datatypes: the bridge's atomic data fragment, through a one-sorted translation

The bridge admits data properties and *atomic* data ranges: the frontend maps
each data range of the input to a `__dt__` concept from its exact atomic
map, puts data successors in the completion graph as blank data nodes, and
covers the datatype effects by unit and bottom clauses
(`exact_atomic_datatype_bridge_fragment`,
`datatype_effects_covered_by_unit_bottom`).  The Lean model:

* a *data signature* `DSig`: data role names `dr`, data atoms `da` (the
  `__dt__` concepts), the marker atom `dat` of data nodes, the object role
  names `orl` and the object atoms `oa` used, the individuals `ainds`;
* the *two-sorted semantics* (`IsDModel`): an interpretation on `Ob ⊕ V`
  (objects, values of a datatype map with atom extensions `ext`), object
  roles between objects, data roles from objects to values, data atoms
  fixed by `ext` on values, class axioms and ABox on objects;
* the *translation* (`dElim`, `dElimA`): GCIs guarded by `¬Dat`, data
  roles ranging into `Dat`, data nodes without successors and without
  object edges, object atoms off `Dat`, the datatype theory `axD` (unit and
  bottom clauses over data atoms) guarded by `Dat`, `¬Dat` on individuals.

`dElim_sound`: a two-sorted model gives a model of the translation.
`dElim_complete`: a model of the translation gives a two-sorted model,
provided every combination of data atoms allowed by `axD` has at least
`qBound O A` values (the sum of the numbers of the data quantifiers), so
that the kept data successors of each object (`K`, finitely many by
choice of witnesses) get pairwise different values of their own type.
Then the restricted search on the translated input decides consistency and
subsumption with respect to TBox and ABox under the two-sorted semantics
(`ddata_exact`, `ddata_subsumption`).  The link of `IsDModel` to
`OWL.Interp`'s `dprop`/`drExt` is not made here.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

structure DSig where
  dr : List Nat
  da : List Nat
  dat : Nat
  orl : List Nat
  oa : List Nat
  ainds : List Nat

def DRole (S : DSig) (r : Role) : Prop := r.inv = false ∧ r.name ∈ S.dr
def ORole (S : DSig) (r : Role) : Prop := r.name ∈ S.orl ∧ r.name ∉ S.dr

/-- Data concepts: Boolean combinations of data atoms. -/
def XC.DataC (da : List Nat) : XC → Prop
  | .top => True
  | .bottom => True
  | .atom a => a ∈ da
  | .not c => c.DataC da
  | .and c d => c.DataC da ∧ d.DataC da
  | .or c d => c.DataC da ∧ d.DataC da
  | _ => False

/-- A data concept evaluated on a type (the data atoms that hold). -/
def DSatT (P : Nat → Prop) : XC → Prop
  | .top => True
  | .bottom => False
  | .atom a => P a
  | .not c => ¬ DSatT P c
  | .and c d => DSatT P c ∧ DSatT P d
  | .or c d => DSatT P c ∨ DSatT P d
  | _ => False

/-- Object concepts of the fragment: object quantifiers over object roles,
data quantifiers over (non-inverted) data roles with data fillers. -/
def XC.ObjC (S : DSig) : XC → Prop
  | .top => True
  | .bottom => True
  | .atom a => a ∉ S.da ∧ a ≠ S.dat
  | .nom i => i ∈ S.ainds
  | .not c => c.ObjC S
  | .and c d => c.ObjC S ∧ d.ObjC S
  | .or c d => c.ObjC S ∧ d.ObjC S
  | .some r c => (ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)
  | .all r c => (ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)
  | .atLeast _ r c => (ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)
  | .atMost _ r c => (ORole S r ∧ c.ObjC S) ∨ (DRole S r ∧ c.DataC S.da)
  | .self r => ORole S r
  | .allw _ _ => False

/-! ## The two-sorted semantics -/

structure IsDModel (S : DSig) {V : Type} (ext : Nat → V → Prop) (O : XTBox) (A : XABox)
    {Ob : Type} (I : XInterp (Ob ⊕ V)) : Prop where
  dsort : ∀ n ∈ S.dr, ∀ x y, I.role n x y → ∃ o v, x = .inl o ∧ y = .inr v
  osort : ∀ n, n ∉ S.dr → ∀ x y, I.role n x y → ∃ o o', x = .inl o ∧ y = .inl o'
  datom : ∀ a ∈ S.da, ∀ v, I.atom a (.inr v) ↔ ext a v
  ind : ∀ i, ∃ o, I.ind i = .inl o
  gcis : ∀ g ∈ O.gcis, ∀ o, I.sat g.lhs (.inl o) → I.sat g.rhs (.inl o)
  rias : ∀ a ∈ O.rias, I.modelsRIA a
  trans : ∀ n ∈ O.trans, I.TransRole n
  abox : I.modelsABox A

/-- TBox and ABox have a two-sorted model. -/
def HasDModel (S : DSig) {V : Type} (ext : Nat → V → Prop) (O : XTBox) (A : XABox) : Prop :=
  ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I

/-- `a ⊑ b` on the objects of every two-sorted model. -/
def DEntails (S : DSig) {V : Type} (ext : Nat → V → Prop) (O : XTBox) (A : XABox) (a b : Nat) :
    Prop :=
  ∀ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I → ∀ o, I.atom a (.inl o) → I.atom b (.inl o)

/-! ## The translation -/

def dGuard (dat : Nat) (g : XGCI) : XGCI := ⟨.and (.not (.atom dat)) g.lhs, g.rhs⟩
def dGuardD (dat : Nat) (g : XGCI) : XGCI := ⟨.and (.atom dat) g.lhs, g.rhs⟩

def dAx (S : DSig) : List XGCI :=
  S.dr.flatMap (fun n => [⟨.top, .all ⟨n, false⟩ (.atom S.dat)⟩, ⟨.atom S.dat, .all ⟨n, false⟩ .bottom⟩]) ++
  S.orl.flatMap (fun n => [⟨.atom S.dat, .all ⟨n, false⟩ .bottom⟩, ⟨.atom S.dat, .all ⟨n, true⟩ .bottom⟩]) ++
  S.oa.map (fun a => ⟨.atom a, .not (.atom S.dat)⟩)

def dElim (S : DSig) (axD : List XGCI) (O : XTBox) : XTBox :=
  ⟨O.gcis.map (dGuard S.dat) ++ dAx S ++ axD.map (dGuardD S.dat), O.rias, O.trans, []⟩

def dElimA (S : DSig) (A : XABox) : XABox :=
  ⟨A.types ++ S.ainds.map (fun i => (i, .not (.atom S.dat))), A.roles, A.diff⟩

/-- Hypotheses on the signature and the input. -/
structure DFrag (S : DSig) (axD : List XGCI) (O : XTBox) (A : XABox) : Prop where
  datda : S.dat ∉ S.da
  orl : ∀ n ∈ S.orl, n ∉ S.dr
  oa : ∀ a ∈ S.oa, a ∉ S.da ∧ a ≠ S.dat
  gcis : ∀ g ∈ O.gcis, g.lhs.ObjC S ∧ g.rhs.ObjC S
  axD : ∀ g ∈ axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da
  rias : ∀ a ∈ O.rias, (ORole S a.sub ∧ ORole S a.sup) ∨ (DRole S a.sub ∧ DRole S a.sup)
  trans : ∀ n ∈ O.trans, n ∉ S.dr
  types : ∀ p ∈ A.types, p.1 ∈ S.ainds ∧ p.2.ObjC S
  roles : ∀ p ∈ A.roles, ORole S p.1 ∧ p.2.1 ∈ S.ainds ∧ p.2.2 ∈ S.ainds
  diff : ∀ p ∈ A.diff, p.1 ∈ S.ainds ∧ p.2 ∈ S.ainds

theorem dsatT_congr {da : List Nat} {P P' : Nat → Prop} (h : ∀ a ∈ da, P a ↔ P' a) :
    ∀ c : XC, c.DataC da → (DSatT P c ↔ DSatT P' c) := by
  intro c
  induction c with
  | top => intro; simp [DSatT]
  | bottom => intro; simp [DSatT]
  | atom a => intro hc; exact h a hc
  | not c ih => intro hc; simp only [DSatT, ih hc]
  | and c d ihc ihd => intro hc; simp only [DSatT, ihc hc.1, ihd hc.2]
  | or c d ihc ihd => intro hc; simp only [DSatT, ihc hc.1, ihd hc.2]
  | _ => intro hc; exact absurd hc id

theorem sat_dataC {D : Type} (I : XInterp D) {da : List Nat} :
    ∀ c : XC, c.DataC da → ∀ x, (I.sat c x ↔ DSatT (fun a => I.atom a x) c) := by
  intro c
  induction c with
  | top => intros; simp [DSatT, XInterp.sat]
  | bottom => intros; simp [DSatT, XInterp.sat]
  | atom a => intros; rfl
  | not c ih => intro hc x; simp only [DSatT, XInterp.sat, ih hc x]
  | and c d ihc ihd => intro hc x; simp only [DSatT, XInterp.sat, ihc hc.1 x, ihd hc.2 x]
  | or c d ihc ihd => intro hc x; simp only [DSatT, XInterp.sat, ihc hc.1 x, ihd hc.2 x]
  | _ => intro hc; exact absurd hc id

/-! ## Soundness of the translation -/

section Sound

variable (S : DSig) {V : Type} (ext : Nat → V → Prop) {Ob : Type} (I : XInterp (Ob ⊕ V))

/-- The one-sorted reading: values carry `Dat`, object atoms only on
objects. -/
def dJ : XInterp (Ob ⊕ V) where
  atom a x := match x with
    | .inl o => a ≠ S.dat ∧ I.atom a (.inl o)
    | .inr v => a = S.dat ∨ (a ∈ S.da ∧ I.atom a (.inr v))
  role := I.role
  ind := I.ind

variable {S ext I}

theorem dJ_rel (r : Role) (x y : Ob ⊕ V) : (dJ S I).rel r x y ↔ I.rel r x y := Iff.rfl

theorem dJ_data (hd : S.dat ∉ S.da) : ∀ c : XC, c.DataC S.da → ∀ v,
    ((dJ S I).sat c (.inr v) ↔ I.sat c (.inr v)) := by
  intro c hc v
  rw [sat_dataC _ c hc, sat_dataC _ c hc]
  refine dsatT_congr (fun a ha => ?_) c hc
  have : a ≠ S.dat := fun h => hd (h ▸ ha)
  simp [dJ, this, ha]

theorem dJ_obj (hM : IsDModel S ext O A I) (hd : S.dat ∉ S.da) :
    ∀ c : XC, c.ObjC S → ∀ o, ((dJ S I).sat c (.inl o) ↔ I.sat c (.inl o)) := by
  -- successors of an object over the roles of the fragment
  have hobj : ∀ r : Role, ORole S r → ∀ o y, I.rel r (.inl o) y → ∃ o', y = .inl o' := by
    rintro ⟨n, b⟩ ⟨-, hn⟩ o y h
    cases b
    · obtain ⟨_, o', -, rfl⟩ := hM.osort n hn _ _ h; exact ⟨o', rfl⟩
    · obtain ⟨o', _, rfl, -⟩ := hM.osort n hn _ _ h; exact ⟨o', rfl⟩
  have hdat : ∀ r : Role, DRole S r → ∀ o y, I.rel r (.inl o) y → ∃ v, y = .inr v := by
    rintro ⟨n, b⟩ ⟨hb, hn⟩ o y h
    simp at hb; subst hb
    obtain ⟨_, v, -, rfl⟩ := hM.dsort n hn _ _ h; exact ⟨v, rfl⟩
  intro c
  induction c with
  | top => intros; simp [XInterp.sat]
  | bottom => intros; simp [XInterp.sat]
  | atom a => intro hc o; simp [XInterp.sat, dJ, hc.2]
  | nom i => intros; rfl
  | not c ih => intro hc o; simp only [XInterp.sat, ih hc o]
  | and c d ihc ihd => intro hc o; simp only [XInterp.sat, ihc hc.1 o, ihd hc.2 o]
  | or c d ihc ihd => intro hc o; simp only [XInterp.sat, ihc hc.1 o, ihd hc.2 o]
  | self r => intros; rfl
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc o
      have hpt : ∀ y, I.rel r (.inl o) y → ((dJ S I).sat c y ↔ I.sat c y) := by
        intro y hy
        rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
        · obtain ⟨o', rfl⟩ := hobj r hr o y hy; exact ih hc o'
        · obtain ⟨v, rfl⟩ := hdat r hr o y hy; exact dJ_data hd c hc v
      simp only [XInterp.sat, dJ_rel]
      exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, (hpt y h1).1 h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, (hpt y h1).2 h2⟩⟩
  | all r c ih =>
      intro hc o
      have hpt : ∀ y, I.rel r (.inl o) y → ((dJ S I).sat c y ↔ I.sat c y) := by
        intro y hy
        rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
        · obtain ⟨o', rfl⟩ := hobj r hr o y hy; exact ih hc o'
        · obtain ⟨v, rfl⟩ := hdat r hr o y hy; exact dJ_data hd c hc v
      simp only [XInterp.sat, dJ_rel]
      exact ⟨fun h y h1 => (hpt y h1).1 (h y h1), fun h y h1 => (hpt y h1).2 (h y h1)⟩
  | atLeast n r c ih =>
      intro hc o
      have hpt : ∀ y, I.rel r (.inl o) y → ((dJ S I).sat c y ↔ I.sat c y) := by
        intro y hy
        rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
        · obtain ⟨o', rfl⟩ := hobj r hr o y hy; exact ih hc o'
        · obtain ⟨v, rfl⟩ := hdat r hr o y hy; exact dJ_data hd c hc v
      simp only [XInterp.sat, dJ_rel]
      exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun y hy => ⟨(h3 y hy).1, (hpt y (h3 y hy).1).1 (h3 y hy).2⟩⟩,
        fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, fun y hy => ⟨(h3 y hy).1, (hpt y (h3 y hy).1).2 (h3 y hy).2⟩⟩⟩
  | atMost n r c ih =>
      intro hc o
      have hpt : ∀ y, I.rel r (.inl o) y → ((dJ S I).sat c y ↔ I.sat c y) := by
        intro y hy
        rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
        · obtain ⟨o', rfl⟩ := hobj r hr o y hy; exact ih hc o'
        · obtain ⟨v, rfl⟩ := hdat r hr o y hy; exact dJ_data hd c hc v
      simp only [XInterp.sat, dJ_rel]
      exact ⟨fun h l h1 h3 => h l h1 fun y hy => ⟨(h3 y hy).1, (hpt y (h3 y hy).1).2 (h3 y hy).2⟩,
        fun h l h1 h3 => h l h1 fun y hy => ⟨(h3 y hy).1, (hpt y (h3 y hy).1).1 (h3 y hy).2⟩⟩

/-- **Soundness of the data translation.** -/
theorem dElim_sound {axD : List XGCI} (hF : DFrag S axD O A) (hM : IsDModel S ext O A I)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs) :
    (dJ S I).modelsTBox (dElim S axD O) ∧ (dJ S I).modelsABox (dElimA S A) ∧
      ∀ a, a ≠ S.dat → ∀ o, ((dJ S I).atom a (.inl o) ↔ I.atom a (.inl o)) := by
  have hd := hF.datda
  have hobj := dJ_obj hM hd
  have hdatI : ∀ c : XC, c.DataC S.da → ∀ v, (I.sat c (.inr v) ↔ DSatT (fun a => ext a v) c) := by
    intro c hc v
    rw [sat_dataC _ c hc]
    exact dsatT_congr (fun a ha => hM.datom a ha v) c hc
  refine ⟨⟨?_, fun a ha x y h => hM.rias a ha x y h, fun n hn x y z h1 h2 => hM.trans n hn x y z h1 h2,
    by simp [dElim]⟩, ⟨?_, fun p hp => hM.abox.2.1 p hp, fun p hp => hM.abox.2.2 p hp⟩,
    fun a ha o => by simp [dJ, ha]⟩
  · intro g hg x hx
    simp only [dElim, List.mem_append, List.mem_map] at hg
    rcases hg with (⟨g0, hg0, rfl⟩ | hg) | ⟨g0, hg0, rfl⟩
    · rcases x with o | v
      · simp only [dGuard, XInterp.sat] at hx ⊢
        rw [hobj _ (hF.gcis g0 hg0).1] at hx
        rw [hobj _ (hF.gcis g0 hg0).2]
        exact hM.gcis g0 hg0 o hx.2
      · simp [dGuard, XInterp.sat, dJ] at hx
    · simp only [dAx, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
        List.not_mem_nil, or_false] at hg
      rcases hg with (⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl | rfl⟩) | ⟨a, ha, rfl⟩
      · intro y hy
        obtain ⟨_, v, -, rfl⟩ := hM.dsort n hn _ _ hy
        simp [XInterp.sat, dJ]
      · intro y hy
        rcases x with o | v
        · simp [XInterp.sat, dJ] at hx
        · obtain ⟨_, _, h, -⟩ := hM.dsort n hn _ _ hy; cases h
      · intro y hy
        rcases x with o | v
        · simp [XInterp.sat, dJ] at hx
        · obtain ⟨_, _, h, -⟩ := hM.osort n (hF.orl n hn) _ _ hy; cases h
      · intro y hy
        rcases x with o | v
        · simp [XInterp.sat, dJ] at hx
        · obtain ⟨_, _, -, h⟩ := hM.osort n (hF.orl n hn) _ _ hy; cases h
      · rcases x with o | v
        · simp [XInterp.sat, dJ]
        · simp [XInterp.sat, dJ, (hF.oa a ha).1, (hF.oa a ha).2] at hx
    · rcases x with o | v
      · simp [dGuardD, XInterp.sat, dJ] at hx
      · simp only [dGuardD, XInterp.sat] at hx ⊢
        rw [dJ_data hd _ (hF.axD g0 hg0).1, hdatI _ (hF.axD g0 hg0).1] at hx
        rw [dJ_data hd _ (hF.axD g0 hg0).2, hdatI _ (hF.axD g0 hg0).2]
        exact hvalid g0 hg0 v hx.2
  · intro p hp
    simp only [dElimA, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨i, -, rfl⟩
    · obtain ⟨o, ho⟩ := hM.ind p.1
      show (dJ S I).sat p.2 (I.ind p.1)
      rw [ho, hobj _ (hF.types p hp).2, ← ho]
      exact hM.abox.1 p hp
    · obtain ⟨o, ho⟩ := hM.ind i
      show (dJ S I).sat (.not (.atom S.dat)) (I.ind i)
      rw [ho]; simp [XInterp.sat, dJ]

end Sound

end

end ContextCalculus.KoncludeHT
