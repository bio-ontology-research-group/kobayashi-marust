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

/-! ## Completeness of the translation -/

/-- The quantifier subconcepts. -/
def XC.dq : XC → List XC
  | .not c => c.dq
  | .and c d => c.dq ++ d.dq
  | .or c d => c.dq ++ d.dq
  | .some r c => .some r c :: c.dq
  | .all r c => .all r c :: c.dq
  | .atLeast n r c => .atLeast n r c :: c.dq
  | .atMost n r c => .atMost n r c :: c.dq
  | _ => []

/-- Witnesses a quantifier needs. -/
def dcost : XC → Nat
  | .some _ _ => 1
  | .all _ _ => 1
  | .atLeast n _ _ => n
  | .atMost n _ _ => n + 1
  | _ => 0

def dqL (O : XTBox) (A : XABox) : List XC :=
  O.gcis.flatMap (fun g => g.lhs.dq ++ g.rhs.dq) ++ A.types.flatMap (fun p => p.2.dq)

/-- The number of values each combination of data atoms must have. -/
def qBound (O : XTBox) (A : XABox) : Nat := ((dqL O A).map dcost).sum

/-- The data of the completeness construction. -/
structure DCtx (S : DSig) (D V : Type) where
  J : XInterp D
  ext : Nat → V → Prop
  axD : List XGCI
  L : List XC
  hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List V, l.Nodup ∧ (L.map dcost).sum ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a)
  v₀ : V
  o₀ : D
  ho₀ : ¬ J.atom S.dat o₀

namespace DCtx

variable {S : DSig} {D V : Type} (C : DCtx S D V)

def Dt (x : D) : Prop := C.J.atom S.dat x

abbrev Ob := {x : D // ¬ C.Dt x}

/-- Witnesses for the data quantifiers at `x`. -/
def wit (x : D) : XC → List D
  | .some r c => if h : DRole S r ∧ ∃ e, C.J.rel r x e ∧ C.J.sat c e then [Classical.choose h.2] else []
  | .all r c => if h : DRole S r ∧ ∃ e, C.J.rel r x e ∧ ¬ C.J.sat c e then [Classical.choose h.2] else []
  | .atLeast n r c => if h : DRole S r ∧ ∃ l : List D, l.Nodup ∧ l.length = n ∧
      ∀ e ∈ l, C.J.rel r x e ∧ C.J.sat c e then Classical.choose h.2 else []
  | .atMost n r c => if h : DRole S r ∧ ∃ l : List D, l.Nodup ∧ l.length = n + 1 ∧
      ∀ e ∈ l, C.J.rel r x e ∧ C.J.sat c e then Classical.choose h.2 else []
  | _ => []

theorem wit_len (x : D) (q : XC) : (C.wit x q).length ≤ dcost q := by
  cases q with
  | some r c => simp only [wit, dcost]; split_ifs <;> simp
  | all r c => simp only [wit, dcost]; split_ifs <;> simp
  | atLeast n r c =>
      simp only [wit, dcost]; split_ifs with h
      · exact (Classical.choose_spec h.2).2.1.le
      · simp
  | atMost n r c =>
      simp only [wit, dcost]; split_ifs with h
      · exact (Classical.choose_spec h.2).2.1.le
      · simp
  | _ => simp [wit, dcost]

theorem wit_rel {x e : D} {q : XC} (h : e ∈ C.wit x q) : ∃ r, DRole S r ∧ C.J.rel r x e := by
  cases q with
  | some r c =>
      simp only [wit] at h; split_ifs at h with h1
      · simp at h; subst h; exact ⟨r, h1.1, (Classical.choose_spec h1.2).1⟩
      · simp at h
  | all r c =>
      simp only [wit] at h; split_ifs at h with h1
      · simp at h; subst h; exact ⟨r, h1.1, (Classical.choose_spec h1.2).1⟩
      · simp at h
  | atLeast n r c =>
      simp only [wit] at h; split_ifs at h with h1
      · exact ⟨r, h1.1, ((Classical.choose_spec h1.2).2.2 e h).1⟩
      · simp at h
  | atMost n r c =>
      simp only [wit] at h; split_ifs at h with h1
      · exact ⟨r, h1.1, ((Classical.choose_spec h1.2).2.2 e h).1⟩
      · simp at h
  | _ => simp [wit] at h

theorem wit_some {x : D} {r : Role} {c : XC} (hr : DRole S r) (he : ∃ e, C.J.rel r x e ∧ C.J.sat c e) :
    ∃ e ∈ C.wit x (.some r c), C.J.rel r x e ∧ C.J.sat c e := by
  have h1 : DRole S r ∧ ∃ e, C.J.rel r x e ∧ C.J.sat c e := ⟨hr, he⟩
  refine ⟨Classical.choose he, ?_, Classical.choose_spec he⟩
  simp only [wit, dif_pos h1, List.mem_singleton]

theorem wit_all {x : D} {r : Role} {c : XC} (hr : DRole S r) (he : ∃ e, C.J.rel r x e ∧ ¬ C.J.sat c e) :
    ∃ e ∈ C.wit x (.all r c), C.J.rel r x e ∧ ¬ C.J.sat c e := by
  have h1 : DRole S r ∧ ∃ e, C.J.rel r x e ∧ ¬ C.J.sat c e := ⟨hr, he⟩
  refine ⟨Classical.choose he, ?_, Classical.choose_spec he⟩
  simp only [wit, dif_pos h1, List.mem_singleton]

theorem wit_atLeast {x : D} {n : Nat} {r : Role} {c : XC} (hr : DRole S r)
    (he : ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ e ∈ l, C.J.rel r x e ∧ C.J.sat c e) :
    (C.wit x (.atLeast n r c)).Nodup ∧ (C.wit x (.atLeast n r c)).length = n ∧
      ∀ e ∈ C.wit x (.atLeast n r c), C.J.rel r x e ∧ C.J.sat c e := by
  have h1 : DRole S r ∧ _ := ⟨hr, he⟩
  simp only [wit, dif_pos h1]
  exact Classical.choose_spec he

theorem wit_atMost {x : D} {n : Nat} {r : Role} {c : XC} (hr : DRole S r)
    (he : ∃ l : List D, l.Nodup ∧ l.length = n + 1 ∧ ∀ e ∈ l, C.J.rel r x e ∧ C.J.sat c e) :
    (C.wit x (.atMost n r c)).Nodup ∧ (C.wit x (.atMost n r c)).length = n + 1 ∧
      ∀ e ∈ C.wit x (.atMost n r c), C.J.rel r x e ∧ C.J.sat c e := by
  have h1 : DRole S r ∧ _ := ⟨hr, he⟩
  simp only [wit, dif_pos h1]
  exact Classical.choose_spec he

/-- The kept data successors of `x`. -/
def K (x : D) : List D := C.L.flatMap (C.wit x)

theorem K_len (x : D) : (C.K x).length ≤ (C.L.map dcost).sum := by
  unfold K
  induction C.L with
  | nil => simp
  | cons q L ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := C.wit_len x q
      omega

theorem mem_K {x e : D} {q : XC} (hq : q ∈ C.L) (he : e ∈ C.wit x q) : e ∈ C.K x :=
  List.mem_flatMap.2 ⟨q, hq, he⟩

theorem K_rel {x e : D} (he : e ∈ C.K x) : ∃ r, DRole S r ∧ C.J.rel r x e := by
  obtain ⟨q, -, h⟩ := List.mem_flatMap.1 he
  exact C.wit_rel h

/-- The type of a data node. -/
def Pe (e : D) : Nat → Prop := fun a => a ∈ S.da ∧ C.J.atom a e

def Adm (P : Nat → Prop) : Prop := ∀ g ∈ C.axD, DSatT P g.lhs → DSatT P g.rhs

def vlP (P : Nat → Prop) : List V := if h : C.Adm P then Classical.choose (C.hreal P h) else []

def Lst (x e : D) : List D := (C.K x).dedup.filter (fun e' => Decidable.decide (C.Pe e' = C.Pe e))

/-- The value of the kept data successor `e` of `x`: an injective choice
among the values of its type. -/
def fv (x e : D) : V := (C.vlP (C.Pe e)).getD ((C.Lst x e).idxOf e) C.v₀

theorem fv_spec {x e : D} (he : e ∈ C.K x) (hadm : C.Adm (C.Pe e)) :
    (C.vlP (C.Pe e)).Nodup ∧ (C.vlP (C.Pe e)).idxOf (C.fv x e) = (C.Lst x e).idxOf e ∧
      ∀ a ∈ S.da, (C.ext a (C.fv x e) ↔ C.J.atom a e) := by
  have hv : C.vlP (C.Pe e) = Classical.choose (C.hreal _ hadm) := by simp only [vlP, dif_pos hadm]
  obtain ⟨hnd, hlen, hty⟩ := Classical.choose_spec (C.hreal _ hadm)
  rw [← hv] at hnd hlen hty
  have hmem : e ∈ C.Lst x e := by simp [Lst, List.mem_dedup, he]
  have hi : (C.Lst x e).idxOf e < (C.vlP (C.Pe e)).length := by
    have h1 := List.idxOf_lt_length_of_mem hmem
    have h2 : (C.Lst x e).length ≤ (C.K x).length :=
      (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le
    have h3 := C.K_len x
    omega
  have hf : C.fv x e = (C.vlP (C.Pe e))[(C.Lst x e).idxOf e] := by
    simp only [fv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨hnd, by rw [hf]; exact hnd.idxOf_getElem _ hi, fun a ha => ?_⟩
  rw [hty _ (by rw [hf]; exact List.getElem_mem hi) a ha]
  simp [Pe, ha]

theorem fv_inj {x e₁ e₂ : D} (h₁ : e₁ ∈ C.K x) (h₂ : e₂ ∈ C.K x) (a₁ : C.Adm (C.Pe e₁))
    (a₂ : C.Adm (C.Pe e₂)) (h : C.fv x e₁ = C.fv x e₂) : e₁ = e₂ := by
  obtain ⟨-, hi₁, ht₁⟩ := C.fv_spec h₁ a₁
  obtain ⟨-, hi₂, ht₂⟩ := C.fv_spec h₂ a₂
  have hP : C.Pe e₁ = C.Pe e₂ := by
    funext a
    apply propext
    simp only [Pe]
    constructor
    · rintro ⟨ha, h1⟩; exact ⟨ha, (ht₂ a ha).1 (h ▸ (ht₁ a ha).2 h1)⟩
    · rintro ⟨ha, h1⟩; exact ⟨ha, (ht₁ a ha).1 (h ▸ (ht₂ a ha).2 h1)⟩
  have hL : C.Lst x e₁ = C.Lst x e₂ := by simp only [Lst, hP]
  rw [hP, h, hi₂, ← hL] at hi₁
  have m₁ : e₁ ∈ C.Lst x e₁ := by simp [Lst, List.mem_dedup, h₁]
  have m₂ : e₂ ∈ C.Lst x e₁ := by rw [hL]; simp [Lst, List.mem_dedup, h₂]
  have g₁ := List.getElem?_idxOf m₁
  have g₂ := List.getElem?_idxOf m₂
  rw [hi₁, g₁] at g₂
  exact Option.some.inj g₂

/-- **The two-sorted interpretation.** -/
def dI : XInterp (C.Ob ⊕ V) where
  atom a y := match y with
    | .inl o => C.J.atom a o.1
    | .inr v => C.ext a v
  role n y z := match y, z with
    | .inl o, .inl o' => n ∉ S.dr ∧ C.J.role n o.1 o'.1
    | .inl o, .inr v => n ∈ S.dr ∧ ∃ e ∈ C.K o.1, C.J.role n o.1 e ∧ C.fv o.1 e = v
    | _, _ => False
  ind i := if h : ¬ C.Dt (C.J.ind i) then .inl ⟨C.J.ind i, h⟩ else .inl ⟨C.o₀, C.ho₀⟩

theorem dI_relO {r : Role} (hr : ORole S r) (y z : C.Ob ⊕ V) :
    C.dI.rel r y z ↔ ∃ o o' : C.Ob, y = .inl o ∧ z = .inl o' ∧ C.J.rel r o.1 o'.1 := by
  rcases r with ⟨n, b⟩
  have hn := hr.2
  cases b <;> rcases y with o | v <;> rcases z with o' | v' <;>
    simp [XInterp.rel, XInterp.toInterp, Interp.rel, dI, hn]

theorem dI_relD {r : Role} (hr : DRole S r) (y z : C.Ob ⊕ V) :
    C.dI.rel r y z ↔ ∃ (o : C.Ob) (e : D), y = .inl o ∧ e ∈ C.K o.1 ∧ C.J.rel r o.1 e ∧
      z = .inr (C.fv o.1 e) := by
  rcases r with ⟨n, b⟩
  obtain ⟨hb, hn⟩ := hr
  simp at hb; subst hb
  rcases y with o | v <;> rcases z with o' | v' <;>
    simp [XInterp.rel, XInterp.toInterp, Interp.rel, dI, hn, eq_comm]

section Facts

variable {O : XTBox} (hJ : C.J.modelsTBox (dElim S C.axD O))
include hJ

theorem dt_of_data {n : Nat} (hn : n ∈ S.dr) {x e : D} (h : C.J.rel ⟨n, false⟩ x e) : C.Dt e := by
  have hg : (⟨.top, .all ⟨n, false⟩ (.atom S.dat)⟩ : XGCI) ∈ (dElim S C.axD O).gcis :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨n, hn, by simp⟩))))
  exact hJ.1 _ hg x trivial e h

theorem K_dt {x e : D} (he : e ∈ C.K x) : C.Dt e := by
  obtain ⟨⟨n, b⟩, ⟨hb, hn⟩, h⟩ := C.K_rel he
  simp at hb; subst hb
  exact C.dt_of_data hJ hn h

theorem ndt_of_obj {r : Role} (hr : ORole S r) {x y : D} (h : C.J.rel r x y) : ¬ C.Dt y := by
  intro hy
  rcases r with ⟨n, b⟩
  have hg : (⟨.atom S.dat, .all (Role.inverse ⟨n, b⟩) .bottom⟩ : XGCI) ∈ (dElim S C.axD O).gcis :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨n, hr.1, by cases b <;> simp [Role.inverse]⟩))))
  exact hJ.1 _ hg y hy x ((C.J.rel_inverse _ y x).2 h)

theorem ndt_of_oa {a : Nat} (ha : a ∈ S.oa) {x : D} (h : C.J.atom a x) : ¬ C.Dt x := by
  have hg : (⟨.atom a, .not (.atom S.dat)⟩ : XGCI) ∈ (dElim S C.axD O).gcis :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨a, ha, rfl⟩)))
  exact hJ.1 _ hg x h

theorem adm_of_dt (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da) {e : D} (he : C.Dt e) :
    C.Adm (C.Pe e) := by
  have hc : ∀ c : XC, c.DataC S.da → (DSatT (C.Pe e) c ↔ C.J.sat c e) := by
    intro c hcd
    rw [sat_dataC C.J c hcd e]
    exact dsatT_congr (fun a ha => by simp [Pe, ha]) c hcd
  intro g hg h1
  have hm : dGuardD S.dat g ∈ (dElim S C.axD O).gcis :=
    List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩)
  rw [hc _ (hax g hg).1] at h1
  rw [hc _ (hax g hg).2]
  exact hJ.1 _ hm e ⟨he, h1⟩

variable (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da)
include hax

theorem hval {o : D} {e : D} (he : e ∈ C.K o) {c : XC} (hc : c.DataC S.da) :
    C.dI.sat c (.inr (C.fv o e)) ↔ C.J.sat c e := by
  rw [sat_dataC C.dI c hc, sat_dataC C.J c hc]
  exact dsatT_congr (fun a ha => (C.fv_spec he (C.adm_of_dt hJ hax (C.K_dt hJ he))).2.2 a ha) c hc

theorem obj_to {r : Role} (hr : ORole S r) {o : C.Ob} {P : D → Prop} {Q : C.Ob ⊕ V → Prop}
    (hPQ : ∀ o' : C.Ob, Q (.inl o') → P o'.1) {l : List (C.Ob ⊕ V)} (hnd : l.Nodup)
    (hall : ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ Q y) :
    ∃ l' : List D, l'.Nodup ∧ l'.length = l.length ∧ ∀ y ∈ l', C.J.rel r o.1 y ∧ P y := by
  have hin : ∀ y ∈ l, ∃ o' : C.Ob, y = .inl o' ∧ C.J.rel r o.1 o'.1 := by
    intro y hy
    obtain ⟨o1, o', h1, rfl, h⟩ := (C.dI_relO hr _ _).1 (hall y hy).1
    cases h1; exact ⟨o', rfl, h⟩
  let h' : C.Ob ⊕ V → D := fun y => Sum.elim (fun o => o.1) (fun _ => C.o₀) y
  refine ⟨l.map h', hnd.map_on ?_, by simp, ?_⟩
  · intro y1 hy1 y2 hy2 heq
    obtain ⟨o1, rfl, -⟩ := hin y1 hy1
    obtain ⟨o2, rfl, -⟩ := hin y2 hy2
    simp only [h', Sum.elim_inl] at heq
    rw [Subtype.ext heq]
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    obtain ⟨o', rfl, hrel⟩ := hin y0 hy0
    exact ⟨hrel, hPQ o' (hall _ hy0).2⟩

theorem obj_from {r : Role} (hr : ORole S r) {o : C.Ob} {P : D → Prop} {Q : C.Ob ⊕ V → Prop}
    (hPQ : ∀ o' : C.Ob, P o'.1 → Q (.inl o')) {l' : List D} (hnd : l'.Nodup)
    (hall : ∀ y ∈ l', C.J.rel r o.1 y ∧ P y) :
    ∃ l : List (C.Ob ⊕ V), l.Nodup ∧ l.length = l'.length ∧ ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ Q y := by
  have hnd' : ∀ y ∈ l', ¬ C.Dt y := fun y hy => C.ndt_of_obj hJ hr (hall y hy).1
  let g : D → C.Ob ⊕ V := fun y => if h : ¬ C.Dt y then .inl ⟨y, h⟩ else .inl ⟨C.o₀, C.ho₀⟩
  refine ⟨l'.map g, hnd.map_on ?_, by simp, ?_⟩
  · intro y1 hy1 y2 hy2 heq
    simp only [g, dif_pos (hnd' y1 hy1), dif_pos (hnd' y2 hy2), Sum.inl.injEq] at heq
    exact congrArg Subtype.val heq
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    simp only [g, dif_pos (hnd' y0 hy0)]
    exact ⟨(C.dI_relO hr _ _).2 ⟨o, ⟨y0, hnd' y0 hy0⟩, rfl, rfl, (hall y0 hy0).1⟩,
      hPQ ⟨y0, hnd' y0 hy0⟩ (hall y0 hy0).2⟩

theorem data_to {r : Role} (hr : DRole S r) {o : C.Ob} {c : XC} (hc : c.DataC S.da)
    {l : List (C.Ob ⊕ V)} (hnd : l.Nodup) (hall : ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ C.dI.sat c y) :
    ∃ l' : List D, l'.Nodup ∧ l'.length = l.length ∧ ∀ e ∈ l', C.J.rel r o.1 e ∧ C.J.sat c e := by
  have hin : ∀ y ∈ l, ∃ e, e ∈ C.K o.1 ∧ C.J.rel r o.1 e ∧ y = .inr (C.fv o.1 e) := by
    intro y hy
    obtain ⟨o1, e, h1, he, hre, rfl⟩ := (C.dI_relD hr _ _).1 (hall y hy).1
    cases h1; exact ⟨e, he, hre, rfl⟩
  let pre : C.Ob ⊕ V → D := fun y =>
    if h : ∃ e, e ∈ C.K o.1 ∧ C.J.rel r o.1 e ∧ y = .inr (C.fv o.1 e) then Classical.choose h else C.o₀
  have hpre : ∀ y ∈ l, pre y ∈ C.K o.1 ∧ C.J.rel r o.1 (pre y) ∧ y = .inr (C.fv o.1 (pre y)) := by
    intro y hy
    simp only [pre, dif_pos (hin y hy)]
    exact Classical.choose_spec (hin y hy)
  refine ⟨l.map pre, hnd.map_on ?_, by simp, ?_⟩
  · intro y1 hy1 y2 hy2 heq
    rw [(hpre y1 hy1).2.2, (hpre y2 hy2).2.2, heq]
  · intro e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨hK, hre, hyv⟩ := hpre y hy
    refine ⟨hre, (C.hval hJ hax hK hc).1 ?_⟩
    rw [← hyv]; exact (hall y hy).2

theorem data_from {r : Role} (hr : DRole S r) {o : C.Ob} {c : XC} (hc : c.DataC S.da)
    {l' : List D} (hK : ∀ e ∈ l', e ∈ C.K o.1) (hnd : l'.Nodup)
    (hall : ∀ e ∈ l', C.J.rel r o.1 e ∧ C.J.sat c e) :
    ∃ l : List (C.Ob ⊕ V), l.Nodup ∧ l.length = l'.length ∧
      ∀ y ∈ l, C.dI.rel r (.inl o) y ∧ C.dI.sat c y := by
  refine ⟨l'.map fun e => .inr (C.fv o.1 e), hnd.map_on ?_, by simp, ?_⟩
  · intro e1 he1 e2 he2 heq
    simp only [Sum.inr.injEq] at heq
    exact C.fv_inj (hK e1 he1) (hK e2 he2) (C.adm_of_dt hJ hax (C.K_dt hJ (hK e1 he1)))
      (C.adm_of_dt hJ hax (C.K_dt hJ (hK e2 he2))) heq
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact ⟨(C.dI_relD hr _ _).2 ⟨o, e, rfl, hK e he, (hall e he).1, rfl⟩,
      (C.hval hJ hax (hK e he) hc).2 (hall e he).2⟩

theorem truth (hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i)) :
    ∀ c : XC, c.ObjC S → c.dq ⊆ C.L → ∀ o : C.Ob, (C.dI.sat c (.inl o) ↔ C.J.sat c o.1) := by
  intro c
  induction c with
  | top => intros; simp [XInterp.sat]
  | bottom => intros; simp [XInterp.sat]
  | atom a => intros; rfl
  | nom i =>
      intro hc _ o
      have hi : C.dI.ind i = .inl ⟨C.J.ind i, hind i hc⟩ := by simp only [dI, dif_pos (hind i hc)]
      simp only [XInterp.sat, hi, Sum.inl.injEq, Subtype.ext_iff]
  | not c ih => intro hc hq o; simp only [XInterp.sat, ih hc hq o]
  | and c d ihc ihd =>
      intro hc hq o
      have h1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      have h2 : d.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat, ihc hc.1 h1 o, ihd hc.2 h2 o]
  | or c d ihc ihd =>
      intro hc hq o
      have h1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      have h2 : d.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat, ihc hc.1 h1 o, ihd hc.2 h2 o]
  | self r =>
      intro hc _ o
      simp only [XInterp.sat, C.dI_relO hc]
      constructor
      · rintro ⟨o1, o2, h1, h2, h⟩; cases h1; cases h2; exact h
      · intro h; exact ⟨o, o, rfl, rfl, h⟩
  | allw w c _ => intro hc; exact absurd hc id
  | some r c ih =>
      intro hc hq o
      have hq0 : XC.some r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro ⟨y, hy, hs⟩
          obtain ⟨o1, o', h1, rfl, h⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact ⟨o'.1, h, (ih hc hq1 o').1 hs⟩
        · rintro ⟨y, hy, hs⟩
          have hy' := C.ndt_of_obj hJ hr hy
          exact ⟨.inl ⟨y, hy'⟩, (C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩,
            (ih hc hq1 ⟨y, hy'⟩).2 hs⟩
      · constructor
        · rintro ⟨y, hy, hs⟩
          obtain ⟨o1, e, h1, he, hre, rfl⟩ := (C.dI_relD hr _ _).1 hy
          cases h1
          exact ⟨e, hre, (C.hval hJ hax he hc).1 hs⟩
        · intro hJs
          obtain ⟨e, hw, hre, hse⟩ := C.wit_some hr hJs
          have he := C.mem_K hq0 hw
          exact ⟨.inr (C.fv o.1 e), (C.dI_relD hr _ _).2 ⟨o, e, rfl, he, hre, rfl⟩,
            (C.hval hJ hax he hc).2 hse⟩
  | all r c ih =>
      intro hc hq o
      have hq0 : XC.all r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro h y hy
          have hy' := C.ndt_of_obj hJ hr hy
          exact (ih hc hq1 ⟨y, hy'⟩).1 (h _ ((C.dI_relO hr _ _).2 ⟨o, ⟨y, hy'⟩, rfl, rfl, hy⟩))
        · intro h y hy
          obtain ⟨o1, o', h1, rfl, hj⟩ := (C.dI_relO hr _ _).1 hy
          cases h1
          exact (ih hc hq1 o').2 (h _ hj)
      · constructor
        · intro h y hy
          by_contra hn
          obtain ⟨e, hw, hre, hse⟩ := C.wit_all hr ⟨y, hy, hn⟩
          have he := C.mem_K hq0 hw
          exact hse ((C.hval hJ hax he hc).1 (h _ ((C.dI_relD hr _ _).2 ⟨o, e, rfl, he, hre, rfl⟩)))
        · intro h y hy
          obtain ⟨o1, e, h1, he, hre, rfl⟩ := (C.dI_relD hr _ _).1 hy
          cases h1
          exact (C.hval hJ hax he hc).2 (h e hre)
  | atLeast n r c ih =>
      intro hc hq o
      have hq0 : XC.atLeast n r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_to hJ hax hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').1 h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.obj_from hJ hax hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').2 h) hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
      · constructor
        · rintro ⟨l, hnd, hlen, hall⟩
          obtain ⟨l', h1, h2, h3⟩ := C.data_to hJ hax hr hc hnd hall
          exact ⟨l', h1, h2.trans hlen, h3⟩
        · intro hJs
          obtain ⟨w1, w2, w3⟩ := C.wit_atLeast hr hJs
          obtain ⟨l, h1, h2, h3⟩ := C.data_from hJ hax hr hc (fun e he => C.mem_K hq0 he) w1 w3
          exact ⟨l, h1, h2.trans w2, h3⟩
  | atMost n r c ih =>
      intro hc hq o
      have hq0 : XC.atMost n r c ∈ C.L := hq (by simp [XC.dq])
      have hq1 : c.dq ⊆ C.L := fun q h => hq (by simp [XC.dq, h])
      simp only [XInterp.sat]
      rcases hc with ⟨hr, hc⟩ | ⟨hr, hc⟩
      · constructor
        · intro h l' hnd hall
          obtain ⟨l, h1, h2, h3⟩ := C.obj_from hJ hax hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').2 h) hnd hall
          have := h l h1 h3; omega
        · intro h l hnd hall
          obtain ⟨l', h1, h2, h3⟩ := C.obj_to hJ hax hr (P := C.J.sat c) (Q := C.dI.sat c)
            (fun o' h => (ih hc hq1 o').1 h) hnd hall
          have := h l' h1 h3; omega
      · constructor
        · intro h l' hnd hall
          by_contra hlt
          have ht : (l'.take (n + 1)).length = n + 1 := by simp; omega
          have hW := C.wit_atMost hr ⟨l'.take (n + 1), hnd.sublist (List.take_sublist _ _), ht,
            fun e he => hall e (List.mem_of_mem_take he)⟩
          obtain ⟨l, h1, h2, h3⟩ := C.data_from hJ hax hr hc (fun e he => C.mem_K hq0 he) hW.1 hW.2.2
          have := h l h1 h3
          omega
        · intro h l hnd hall
          obtain ⟨l', h1, h2, h3⟩ := C.data_to hJ hax hr hc hnd hall
          have := h l' h1 h3; omega

end Facts

/-- **Completeness of the data translation**: the two-sorted interpretation
built from a model of the translated TBox and ABox is a two-sorted model. -/
theorem model {O : XTBox} {A : XABox} (hF : DFrag S C.axD O A) (hL : C.L = dqL O A)
    (hJ : C.J.modelsTBox (dElim S C.axD O)) (hJA : C.J.modelsABox (dElimA S A)) :
    IsDModel S C.ext O A C.dI := by
  have hax := hF.axD
  have hind : ∀ i ∈ S.ainds, ¬ C.Dt (C.J.ind i) := by
    intro i hi
    have := hJA.1 (i, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩))
    exact this
  have hieq : ∀ i (hi : i ∈ S.ainds), C.dI.ind i = .inl ⟨C.J.ind i, hind i hi⟩ := by
    intro i hi; simp only [dI, dif_pos (hind i hi)]
  have htr := C.truth hJ hax hind
  have hsub : ∀ g ∈ O.gcis, g.lhs.dq ⊆ C.L ∧ g.rhs.dq ⊆ C.L := by
    intro g hg
    rw [hL]
    exact ⟨fun q h => by simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inl h⟩,
      fun q h => by simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨g, hg, Or.inr h⟩⟩
  refine ⟨?_, ?_, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact absurd hn h.1
    · exact ⟨o, v', rfl, rfl⟩
  · intro n hn x y h
    rcases x with o | v <;> rcases y with o' | v' <;> simp [dI] at h
    · exact ⟨o, o', rfl, rfl⟩
    · exact absurd h.1 hn
  · intro i
    by_cases h : ¬ C.Dt (C.J.ind i)
    · exact ⟨⟨C.J.ind i, h⟩, by simp only [dI, dif_pos h]⟩
    · exact ⟨⟨C.o₀, C.ho₀⟩, by simp only [dI, dif_neg h]⟩
  · intro g hg o hl
    rw [htr _ (hF.gcis g hg).1 (hsub g hg).1] at hl
    rw [htr _ (hF.gcis g hg).2 (hsub g hg).2]
    exact hJ.1 (dGuard S.dat g) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨g, hg, rfl⟩))) o.1 ⟨o.2, hl⟩
  · intro a ha x y h
    rcases hF.rias a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨o, o', rfl, rfl, hj⟩ := (C.dI_relO h1 _ _).1 h
      exact (C.dI_relO h2 _ _).2 ⟨o, o', rfl, rfl, hJ.2.1 a ha _ _ hj⟩
    · obtain ⟨o, e, rfl, he, hj, rfl⟩ := (C.dI_relD h1 _ _).1 h
      exact (C.dI_relD h2 _ _).2 ⟨o, e, rfl, he, hJ.2.1 a ha _ _ hj, rfl⟩
  · intro n hn x y z h1 h2
    have hnd := hF.trans n hn
    rcases x with o | v <;> rcases y with o' | v' <;> rcases z with o'' | v'' <;>
      simp [dI, hnd] at h1 h2 ⊢
    exact hJ.2.2.1 n hn _ _ _ h1 h2
  · intro p hp
    have hp1 := (hF.types p hp)
    show C.dI.sat p.2 (C.dI.ind p.1)
    rw [hieq _ hp1.1, htr _ hp1.2 (by
      rw [hL]; intro q h; simp only [dqL, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨p, hp, h⟩)]
    exact hJA.1 p (List.mem_append_left _ hp)
  · intro p hp
    obtain ⟨hr, h1, h2⟩ := hF.roles p hp
    rw [hieq _ h1, hieq _ h2]
    exact (C.dI_relO hr _ _).2 ⟨_, _, rfl, rfl, hJA.2.1 p hp⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hF.diff p hp
    rw [hieq _ h1, hieq _ h2]
    intro h
    simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
    exact hJA.2.2 p hp h

end DCtx

/-! ## The restricted search on the translated input -/

theorem dataC_sok {T : XTerm} {inds da : List Nat} : ∀ c : XC, c.DataC da → c.SOK T inds := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | top => intro; trivial
  | bottom => intro; trivial
  | atom a => intro; trivial
  | _ => intro h; exact absurd h id

theorem dataC_noNom {j : Nat} {da : List Nat} : ∀ c : XC, c.DataC da → c.NoNom j := by
  intro c
  induction c with
  | not c ih => exact ih
  | and c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | or c d ihc ihd => exact fun h => ⟨ihc h.1, ihd h.2⟩
  | top => intro; trivial
  | bottom => intro; trivial
  | atom a => intro; trivial
  | _ => intro h; exact absurd h id

section Search

variable {S : DSig} {axD : List XGCI} {O : XTBox} {A : XABox} {inds : List Nat}

/-- A property of the GCI sides of the translation, from the input GCIs
and the data concepts. -/
theorem dElim_gci_prop {P : XC → Prop} (hand : ∀ c, P c → P (.and (.not (.atom S.dat)) c))
    (handD : ∀ c, P c → P (.and (.atom S.dat) c))
    (hO : ∀ g ∈ O.gcis, P g.lhs ∧ P g.rhs) (hax : ∀ g ∈ axD, P g.lhs ∧ P g.rhs)
    (hdAx : ∀ g ∈ dAx S, P g.lhs ∧ P g.rhs) :
    ∀ g ∈ (dElim S axD O).gcis, P g.lhs ∧ P g.rhs := by
  intro g hg
  simp only [dElim, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨g0, hg0, rfl⟩ | hg) | ⟨g0, hg0, rfl⟩
  · exact ⟨hand _ (hO g0 hg0).1, (hO g0 hg0).2⟩
  · exact hdAx g hg
  · exact ⟨handD _ (hax g0 hg0).1, (hax g0 hg0).2⟩

theorem dAx_prop {P : XC → Prop} (htop : P .top) (hbot : P .bottom) (hat : ∀ a, P (.atom a))
    (hnot : ∀ c, P c → P (.not c)) (hall : ∀ r c, P c → P (.all r c)) :
    ∀ g ∈ dAx S, P g.lhs ∧ P g.rhs := by
  intro g hg
  simp only [dAx, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hg
  rcases hg with (⟨n, -, rfl | rfl⟩ | ⟨n, -, rfl | rfl⟩) | ⟨a, -, rfl⟩
  · exact ⟨htop, hall _ _ (hat _)⟩
  · exact ⟨hat _, hall _ _ hbot⟩
  · exact ⟨hat _, hall _ _ hbot⟩
  · exact ⟨hat _, hall _ _ hbot⟩
  · exact ⟨hat _, hnot _ (hat _)⟩

theorem dFrag_shoiq (hF : DFrag S axD O A)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds) :
    (dElim S axD O).ShoiqFrag inds := by
  refine ⟨rfl, fun g hg d hd => ?_⟩
  have key := dElim_gci_prop (P := fun c => c.SOK (xtop (dElim S axD O)) inds)
    (fun c h => ⟨trivial, h⟩) (fun c h => ⟨trivial, h⟩)
    (fun g hg => ⟨sok_congr (T := xtop O) (T' := xtop (dElim S axD O)) (fun _ h => h) _ (hSO g hg).1, sok_congr (T := xtop O) (T' := xtop (dElim S axD O)) (fun _ h => h) _ (hSO g hg).2⟩)
    (fun g hg => ⟨dataC_sok _ (hF.axD g hg).1, dataC_sok _ (hF.axD g hg).2⟩)
    (dAx_prop trivial trivial (fun _ => trivial) (fun _ h => h) (fun _ _ h => h)) g hg
  rcases List.mem_append.1 hd with hd | hd
  · exact sok_xsubs _ _ key.1 d hd
  · exact sok_xsubs _ _ key.2 d hd

theorem dFrag_types (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) :
    ∀ e ∈ (dElimA S A).types.map (·.2) ++ [], ∀ d ∈ e.xsubs (dElim S axD O).trans,
      d.ShoiqOK (xtop (dElim S axD O)) inds := by
  intro e he d hd
  simp only [dElimA, List.append_nil, List.map_append, List.map_map, List.mem_append,
    List.mem_map, Function.comp] at he
  rcases he with ⟨p, hp, rfl⟩ | ⟨i, -, rfl⟩
  · exact sok_xsubs _ _ (sok_congr (fun _ h => h) _ (hSA p hp)) d hd
  · exact sok_xsubs _ _ (by simp [XC.SOK] : XC.SOK (xtop (dElim S axD O)) inds (.not (.atom S.dat))) d hd

theorem dElimA_inds (hF : DFrag S axD O A) (hai : ∀ i ∈ S.ainds, i ∈ inds) :
    (∀ p ∈ (dElimA S A).types, p.1 ∈ inds) ∧ (∀ p ∈ (dElimA S A).roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds) ∧
      ∀ p ∈ (dElimA S A).diff, p.1 ∈ inds ∧ p.2 ∈ inds := by
  refine ⟨fun p hp => ?_, fun p hp => ⟨hai _ (hF.roles p hp).2.1, hai _ (hF.roles p hp).2.2⟩,
    fun p hp => ⟨hai _ (hF.diff p hp).1, hai _ (hF.diff p hp).2⟩⟩
  simp only [dElimA, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨i, hi, rfl⟩
  · exact hai _ (hF.types p hp).1
  · exact hai _ hi

/-- The translation has a model exactly when the input has a two-sorted
model. -/
theorem dElim_iff {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
      ∃ l : List V, l.Nodup ∧ qBound O A ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a))
    (v₀ : V) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    (∀ (D : Type) (J : XInterp D), J.modelsTBox (dElim S axD O) → ¬ J.modelsABox (dElimA S A)) ↔
      ¬ HasDModel S ext O A := by
  constructor
  · rintro h ⟨Ob, I, hM⟩
    obtain ⟨h1, h2, -⟩ := dElim_sound hF hM hvalid
    exact h _ _ h1 h2
  · intro h D J hJ hJA
    have ho₀ : ¬ J.atom S.dat (J.ind i₀) :=
      hJA.1 (i₀, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩))
    let C : DCtx S D V := ⟨J, ext, axD, dqL O A, hreal, v₀, J.ind i₀, ho₀⟩
    exact h ⟨_, _, C.model hF rfl hJ hJA⟩

/-- **Exact consistency of the datatype fragment under the restricted
search.**  The search on the translated input terminates, ends closed or
complete, and closes exactly when the input has no two-sorted model. -/
theorem ddata_exact {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
      ∃ l : List V, l.Nodup ∧ qBound O A ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a))
    (v₀ : V) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextC (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds []) T T')
      (NS.init (dElimA S A) inds) ∧
    (RCloses (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ∨
      ∃ S', Relation.ReflTransGen (RNextC (xtop (dElim S axD O))
          (nclFrag (dElim S axD O) (dElimA S A) inds [])) (NS.init (dElimA S A) inds) S' ∧
        RComplete (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds []) S' ∧
        ¬ S'.Clash (xtop (dElim S axD O)).rias) ∧
    (RCloses (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds [])
        (NS.init (dElimA S A) inds) ↔ ¬ HasDModel S ext O A) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  obtain ⟨hacc, hdec, hiff⟩ := owl_rport_exact_full RChainNV.nmS_inj RChainNV.nmS_inj
    RChainNV.nmS_inj (dFrag_shoiq hF hSO) (dFrag_types hSA) ht hr hd (hai i₀ hi₀)
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← xinc_iff_owl RChainNV.nmS_inj RChainNV.nmS_inj RChainNV.nmS_inj]
  exact dElim_iff hF hvalid hreal v₀ hi₀

/-- **Exact subsumption with respect to TBox and ABox for the datatype
fragment** (test `(a ⊓ ¬b)(j)` for a fresh individual `j`, `a` an object
atom of the signature). -/
theorem ddata_subsumption {V : Type} {ext : Nat → V → Prop} {j a b : Nat} (hF : DFrag S axD O A)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hjn : j ∈ inds) (hj : j ∉ S.ainds) (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j)
    (hAj : A.FreshInd j) (ha : a ∈ S.oa) (hb : b ≠ S.dat)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
      ∃ l : List V, l.Nodup ∧ qBound O A ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a))
    (v₀ : V) :
    Acc (fun T' T => RNextC (xtop (dElim S axD O))
      (nclFrag (dElim S axD O) (aAdd (dElimA S A) j (subT a b)) inds []) T T')
      (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ∧
    (RCloses (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (aAdd (dElimA S A) j (subT a b)) inds [])
        (NS.init (aAdd (dElimA S A) j (subT a b)) inds) ↔ DEntails S ext O A a b) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  have hfresh' : ∀ g ∈ (dElim S axD O).gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j :=
    dElim_gci_prop (P := XC.NoNom j) (fun c h => ⟨trivial, h⟩) (fun c h => ⟨trivial, h⟩) hfresh
      (fun g hg => ⟨dataC_noNom _ (hF.axD g hg).1, dataC_noNom _ (hF.axD g hg).2⟩)
      (dAx_prop trivial trivial (fun _ => trivial) (fun _ h => h) (fun _ _ h => h))
  have hAj' : (dElimA S A).FreshInd j := by
    refine ⟨fun p hp => ?_, hAj.2.1, hAj.2.2⟩
    simp only [dElimA, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · exact hAj.1 p hp
    · exact ⟨fun h => hj (h ▸ hi), trivial⟩
  obtain ⟨hacc, -, hiff⟩ := r_subsumption_exactA (a := a) (b := b) (E := [])
    (dFrag_shoiq hF hSO) hjn hfresh' hAj' (dFrag_types hSA) ht hr hd
  refine ⟨hacc, hiff.trans ⟨?_, ?_⟩⟩
  · intro h Ob I hM o hao
    obtain ⟨h1, h2, h3⟩ := dElim_sound hF hM hvalid
    exact (h3 b hb o).1 (h _ _ h1 h2 _ ((h3 a (hF.oa a ha).2 o).2 hao))
  · intro h D J hJ hJA x hxa
    have hx : ¬ J.atom S.dat x := hJ.1 ⟨.atom a, .not (.atom S.dat)⟩
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨a, ha, rfl⟩)))) x hxa
    let C : DCtx S D V := ⟨J, ext, axD, dqL O A, hreal, v₀, x, hx⟩
    exact h _ _ (C.model hF rfl hJ hJA) ⟨x, hx⟩ hxa

end Search

end

end ContextCalculus.KoncludeHT
