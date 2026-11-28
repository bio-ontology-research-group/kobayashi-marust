import ContextCalculus.KoncludeHT.DType
import ContextCalculus.KoncludeHT.RDisj

/-!
# Disjoint data properties (and disjoint object properties) with datatypes

`DisjointDataProperties(p q)` is translated, like every data role, to
disjointness of the object roles `p`, `q` into the `Dat` elements, and the
search stops at disjointness clashes (`RDisj`).  Completeness needs that
two different data successors of one object get different values even
across roles: `DType`'s construction does that (`fv` is injective on the
kept successors `K o` of `o`, over all data roles, `DCtx.fv_inj`), when
every type allowed by `axD` has `qBound` values (the sum of the witnesses
of all data quantifiers; `∀` counts 1, `≤n` counts `n + 1`).
`DCtx.dI_disj`: the two-sorted model then satisfies every disjointness the
model of the translation satisfies.

Main results: `dElim_iff_disj`, `ddata_disj_exact` (termination, dichotomy
and exactness of the search with disjointness on the translated input
against two-sorted models with disjointness).  Witness
`ddata_disj_nonvacuous`.

The port's bridge asks a cell, when two data roles are disjoint, for
`Σ (∃: 1, ≥n/≤n: n, ∀: 0) + 2` values, counted on the source axioms
without polarity; `¬∀p.¬D` counts 0 there although it needs a witness, so
the port's requirement can be below `qBound`: counterexample
`tests/konclude-ht-datatypes/d17.ofn` (ten pairwise disjoint data roles,
each forced to a value in `integer[1,9]` through `¬∀pᵢ.string`): the bridge
answers `A` satisfiable, HermiT `A` unsatisfiable.
-/

namespace ContextCalculus.KoncludeHT

noncomputable section

open Classical

/-- Disjoint pairs of one sort: two object roles or two data roles. -/
def DisjSorted (S : DSig) (dj : List (Role × Role)) : Prop :=
  ∀ p ∈ dj, (ORole S p.1 ∧ ORole S p.2) ∨ (DRole S p.1 ∧ DRole S p.2)

namespace DCtx

variable {S : DSig} {D V : Type} (C : DCtx S D V)

/-- **The two-sorted model keeps role disjointness.** -/
theorem dI_disj {O : XTBox} (hJ : C.J.modelsTBox (dElim S C.axD O))
    (hax : ∀ g ∈ C.axD, g.lhs.DataC S.da ∧ g.rhs.DataC S.da) {dj : List (Role × Role)}
    (hs : DisjSorted S dj) (hdj : C.J.modelsDisj dj) : C.dI.modelsDisj dj := by
  rintro p hp y z ⟨h1, h2⟩
  rcases hs p hp with ⟨o1, o2⟩ | ⟨d1, d2⟩
  · obtain ⟨o, o', rfl, rfl, j1⟩ := (C.dI_relO o1 _ _).1 h1
    obtain ⟨u, u', h, h', j2⟩ := (C.dI_relO o2 _ _).1 h2
    cases Sum.inl.inj h; cases Sum.inl.inj h'
    exact hdj p hp _ _ ⟨j1, j2⟩
  · obtain ⟨o, e1, rfl, he1, j1, rfl⟩ := (C.dI_relD d1 _ _).1 h1
    obtain ⟨o', e2, h, he2, j2, hv⟩ := (C.dI_relD d2 _ _).1 h2
    cases Sum.inl.inj h
    have heq : e1 = e2 := C.fv_inj he1 he2 (C.adm_of_dt hJ hax (C.K_dt hJ he1))
      (C.adm_of_dt hJ hax (C.K_dt hJ he2)) (Sum.inr.inj hv)
    subst heq
    exact hdj p hp _ _ ⟨j1, j2⟩

end DCtx

section Search

variable {S : DSig} {axD : List XGCI} {O : XTBox} {A : XABox} {inds : List Nat}
  {dj : List (Role × Role)}

/-- The translation with disjointness has a model exactly when the input
has a two-sorted model with disjointness. -/
theorem dElim_iff_disj {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hs : DisjSorted S dj)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
      ∃ l : List V, l.Nodup ∧ qBound O A ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a))
    (v₀ : V) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    (¬ ∃ (D : Type) (J : XInterp D), J.modelsTBox (dElim S axD O) ∧ J.modelsABox (dElimA S A) ∧
        J.modelsDisj dj) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj := by
  constructor
  · rintro h ⟨Ob, I, hM, hd⟩
    obtain ⟨h1, h2, -⟩ := dElim_sound hF hM hvalid
    exact h ⟨_, _, h1, h2, fun p hp x y hxy => hd p hp x y hxy⟩
  · rintro h ⟨D, J, hJ, hJA, hdj⟩
    have ho₀ : ¬ J.atom S.dat (J.ind i₀) :=
      hJA.1 (i₀, .not (.atom S.dat)) (List.mem_append_right _ (List.mem_map.2 ⟨i₀, hi₀, rfl⟩))
    let C : DCtx S D V := ⟨J, ext, axD, dqL O A, hreal, v₀, J.ind i₀, ho₀⟩
    exact h ⟨_, _, C.model hF rfl hJ hJA, C.dI_disj hJ hF.axD hs hdj⟩

/-- **Exact consistency of the datatype fragment with disjoint data (and
object) properties under the restricted search.** -/
theorem ddata_disj_exact {V : Type} {ext : Nat → V → Prop} (hF : DFrag S axD O A)
    (hSO : ∀ g ∈ O.gcis, g.lhs.SOK (xtop O) inds ∧ g.rhs.SOK (xtop O) inds)
    (hSA : ∀ p ∈ A.types, p.2.SOK (xtop O) inds) (hai : ∀ i ∈ S.ainds, i ∈ inds)
    (hs : DisjSorted S dj)
    (hsimp : ∀ p ∈ dj, Simple (xtop (dElim S axD O)) p.1 ∧ Simple (xtop (dElim S axD O)) p.2)
    (hvalid : ∀ g ∈ axD, ∀ v, DSatT (fun a => ext a v) g.lhs → DSatT (fun a => ext a v) g.rhs)
    (hreal : ∀ P : Nat → Prop, (∀ g ∈ axD, DSatT P g.lhs → DSatT P g.rhs) →
      ∃ l : List V, l.Nodup ∧ qBound O A ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ S.da, (ext a v ↔ P a))
    (v₀ : V) {i₀ : Nat} (hi₀ : i₀ ∈ S.ainds) :
    Acc (fun T' T => RNextD (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds [])
      dj T T') (NS.init (dElimA S A) inds) ∧
    (RClosesD (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds []) dj
        (NS.init (dElimA S A) inds) ∨
      ∃ S', Relation.ReflTransGen (RNextD (xtop (dElim S axD O))
          (nclFrag (dElim S axD O) (dElimA S A) inds []) dj) (NS.init (dElimA S A) inds) S' ∧
        RComplete (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds []) S' ∧
        ¬ S'.Clash (xtop (dElim S axD O)).rias ∧ ¬ S'.DClash (xtop (dElim S axD O)).rias dj) ∧
    (RClosesD (xtop (dElim S axD O)) (nclFrag (dElim S axD O) (dElimA S A) inds []) dj
        (NS.init (dElimA S A) inds) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ V)), IsDModel S ext O A I ∧ I.modelsDisj dj) := by
  obtain ⟨ht, hr, hd⟩ := dElimA_inds hF hai
  obtain ⟨hacc, hdec, hiff⟩ := owl_rdisj_exact RChainNV.nmS_inj RChainNV.nmS_inj
    RChainNV.nmS_inj (dFrag_shoiq hF hSO) (dFrag_types hSA) ht hr hd (hai i₀ hi₀) hsimp
  refine ⟨hacc, hdec, hiff.trans ?_⟩
  rw [← rd_inconsistent_iff_owl RChainNV.nmS_inj RChainNV.nmS_inj RChainNV.nmS_inj]
  exact dElim_iff_disj hF hs hvalid hreal v₀ hi₀

end Search

/-! ## Witness: two disjoint data roles -/

namespace DTypeDisjNV

def sDD : DSig := ⟨[5, 6], [10], 20, [], [0], [0]⟩
def oDD : XTBox := ⟨[⟨.atom 0, .some ⟨5, false⟩ (.atom 10)⟩, ⟨.atom 0, .some ⟨6, false⟩ (.atom 10)⟩],
  [], [], []⟩
def aDD : XABox := ⟨[(0, .atom 0)], [], []⟩
def extDD (a v : Nat) : Prop := a = 10 ∧ v % 2 = 0
def djDD : List (Role × Role) := [(⟨5, false⟩, ⟨6, false⟩)]

theorem fragDD : DFrag sDD [] oDD aDD where
  datda := by decide
  orl := by simp [sDD]
  oa := by simp [sDD]
  gcis := by
    intro g hg; simp [oDD] at hg
    rcases hg with rfl | rfl <;> simp [XC.ObjC, sDD, DRole, XC.DataC]
  axD := by simp
  rias := by simp [oDD]
  trans := by simp [oDD]
  types := by intro p hp; simp [aDD] at hp; subst hp; simp [XC.ObjC, sDD]
  roles := by simp [aDD]
  diff := by simp [aDD]

theorem qBoundDD : qBound oDD aDD = 2 := by
  simp [qBound, dqL, oDD, aDD, XC.dq, dcost]

theorem realDD : ∀ P : Nat → Prop, (∀ g ∈ ([] : List XGCI), DSatT P g.lhs → DSatT P g.rhs) →
    ∃ l : List Nat, l.Nodup ∧ qBound oDD aDD ≤ l.length ∧ ∀ v ∈ l, ∀ a ∈ sDD.da, (extDD a v ↔ P a) := by
  intro P _
  rw [qBoundDD]
  by_cases h : P 10
  · refine ⟨[0, 2], by simp, by simp, ?_⟩
    intro v hv a ha
    simp [sDD] at ha; subst ha
    simp at hv
    rcases hv with rfl | rfl <;> simp [extDD, h]
  · refine ⟨[1, 3], by simp, by simp, ?_⟩
    intro v hv a ha
    simp [sDD] at ha; subst ha
    simp at hv
    rcases hv with rfl | rfl <;> simp [extDD, h]

end DTypeDisjNV

open DTypeDisjNV in
/-- **Non-vacuity of `ddata_disj_exact`**: `A₀ ⊑ ∃p.D ⊓ ∃q.D` with `p`, `q`
disjoint data roles. -/
theorem ddata_disj_nonvacuous :
    Acc (fun T' T => RNextD (xtop (dElim sDD [] oDD)) (nclFrag (dElim sDD [] oDD) (dElimA sDD aDD) [0] [])
      djDD T T') (NS.init (dElimA sDD aDD) [0]) ∧
    (RClosesD (xtop (dElim sDD [] oDD)) (nclFrag (dElim sDD [] oDD) (dElimA sDD aDD) [0] []) djDD
        (NS.init (dElimA sDD aDD) [0]) ↔
      ¬ ∃ (Ob : Type) (I : XInterp (Ob ⊕ Nat)), IsDModel sDD extDD oDD aDD I ∧ I.modelsDisj djDD) := by
  obtain ⟨h1, -, h3⟩ := ddata_disj_exact (inds := [0]) (dj := djDD) fragDD
    (by intro g hg; simp [oDD] at hg
        rcases hg with rfl | rfl <;> exact ⟨trivial, trivial⟩)
    (by intro p hp; simp [aDD] at hp; subst hp; trivial)
    (by simp [sDD])
    (by intro p hp; simp [djDD] at hp; subst hp; right; simp [DRole, sDD])
    (by intro p hp; simp [djDD] at hp; subst hp
        constructor <;> intro R hR <;> simp [xtop, dElim, oDD] at hR)
    (by simp) realDD 0 (i₀ := 0) (by simp [sDD])
  exact ⟨h1, h3⟩

end

end ContextCalculus.KoncludeHT
