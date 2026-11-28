import ContextCalculus.KoncludeHT.NFrag
import ContextCalculus.KoncludeHT.NReq
import ContextCalculus.KoncludeHT.NExact
import ContextCalculus.KoncludeHT.NSubsume
import ContextCalculus.KoncludeHT.NSubOWL
import ContextCalculus.KoncludeHT.QOpt
import ContextCalculus.KoncludeHT.QChain
import ContextCalculus.KoncludeHT.QLazy

/-!
# Non-vacuity of the finished-graph conditions

Each "finished graph ⇒ model" theorem is only as good as its hypothesis is
satisfiable.  This file exhibits concrete graphs and states meeting each
condition (`NFinal`, `QFinal`, `OFinal`, `QTab`, and the hypotheses of
`nfinal_of_complete` / `n_consistent_of_complete` on a real search
state), so a defect like the unsatisfiable `NFinal` of 2026-11 is caught by
the build.
-/

namespace ContextCalculus.KoncludeHT

/-- The empty terminology. -/
def T0 : XTerm := ⟨[], [], [], [], []⟩

/-- A two-node nominal forest: the nominal `[0]` and a tree child `[0, 1]`
over role `0`, both labelled `A₀`. -/
def ngEx : NGraph where
  nodes := {[0], [0, 1]}
  label _ := {⟨.atom 0, false⟩}
  erole v := if v = [0, 1] then {⟨0, false⟩} else ∅
  blk _ := False
  rep v := v
  lat _ _ := ∅
  ind _ := [0]

theorem nfinal_nonvacuous : NFinal T0 ngEx := by
  refine
    { root_out := by simp [ngEx]
      tree := ?_
      nom_unb := by simp [ngEx]
      down := by simp [ngEx]
      rep_node := ?_
      rep_self := by simp [ngEx]
      pairwise := by simp [ngEx]
      lat_symm := by simp [ngEx]
      lat_node := by simp [ngEx]
      lat_tree := by simp [ngEx]
      ind_node := by simp [ngEx]
      noW := by simp [ngEx, XS.NoW]
      selfNeg := by simp [ngEx]
      nomPos := by simp [ngEx]
      nomNeg := by simp [ngEx]
      clash := by simp [ngEx]
      not := by simp [ngEx, XS.notPart]
      and := by simp [ngEx, XS.andParts]
      or := by simp [ngEx, XS.orParts]
      rule := by simp [T0]
      domain := by simp [T0]
      all := by simp [ngEx, XS.allFiller]
      allTrans := by simp [ngEx, XS.allFiller]
      atLeast := by simp [ngEx, XS.atLeastPart]
      ex := by simp [ngEx, XS.exFiller]
      atMost := by simp [ngEx, XS.atMostPart]
      nn := by simp [ngEx, XS.atMostPart] }
  · intro x k hx hne
    simp only [ngEx, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h
    · cases x with
      | nil => exact absurd rfl hne
      | cons a x => simp at h
    · cases x with
      | nil => exact absurd rfl hne
      | cons a x => simp at h; obtain ⟨rfl, h⟩ := h; cases x <;> simp_all
  · intro x k hne _ hx
    simp only [ngEx, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h
    · cases x with
      | nil => exact absurd rfl hne
      | cons a x => simp at h
    · exact ⟨Or.inr h, not_false, by rw [h]; simp⟩

/-- A two-node SHIQ graph: root `[]` and child `[1]` over role `0`. -/
def qgEx : QGraph where
  nodes := {[], [1]}
  label _ := {⟨.atom 0, false⟩}
  erole v := if v = [1] then {⟨0, false⟩} else ∅
  blk _ := False
  rep v := v

theorem qfinal_nonvacuous : QFinal T0 qgEx := by
  refine
    { root := by simp [qgEx]
      tree := ?_
      root_unb := by simp [qgEx]
      down := by simp [qgEx]
      rep_node := ?_
      rep_self := by simp [qgEx]
      shiq := by simp [qgEx, XS.Shiq]
      clash := by simp [qgEx]
      not := by simp [qgEx, XS.notPart]
      and := by simp [qgEx, XS.andParts]
      or := by simp [qgEx, XS.orParts]
      rule := by simp [T0]
      domain := by simp [T0]
      all := by simp [qgEx, XS.allFiller]
      allTrans := by simp [qgEx, XS.allFiller]
      ex := by simp [qgEx, XS.exFiller]
      atLeast := by simp [qgEx, XS.atLeastPart]
      atMost := by simp [qgEx, XS.atMostPart]
      pairwise := by simp [qgEx] }
  · intro x k hx
    simp only [qgEx, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h
    · simp at h
    · cases x with
      | nil => exact Or.inl rfl
      | cons a x => simp at h
  · intro x k _ hx
    exact ⟨hx, not_false, by simp [qgEx]⟩

theorem ofinal_nonvacuous : OFinal T0 qgEx (fun _ => False) := by
  have h := qfinal_nonvacuous
  refine
    { root := h.root, tree := h.tree, root_unb := h.root_unb, down := h.down
      rep_node := by simp [QGraph.DB, qgEx]
      rep_self := h.rep_self
      cb_blk := by simp
      sub := by simp [QGraph.DB, qgEx]
      b2 := by simp [QGraph.DB, qgEx]
      b3c := by simp [QGraph.DB, qgEx]
      b5 := by simp [QGraph.DB, qgEx]
      b3a := by simp [QGraph.DB, qgEx]
      b4 := by simp [QGraph.DB, qgEx]
      shiq := h.shiq, clash := h.clash, not := h.not, and := h.and, or := h.or
      rule := h.rule, domain := h.domain, all := h.all, allTrans := h.allTrans
      ex := h.ex, atLeast := h.atLeast, atMost := h.atMost }

/-- A one-element tableau with an `r₀`-loop labelled `A₀`. -/
def qtabEx : QTab T0 Unit where
  L _ := {⟨.atom 0, false⟩}
  E _ _ _ := True
  ind _ := ()
  symm := by simp
  mono := by simp
  noW := by simp [XS.NoW]
  nomPos := by simp
  nomNeg := by simp
  selfPos := by simp
  selfNeg := by simp
  clash := by simp
  not := by simp [XS.notPart]
  and := by simp [XS.andParts]
  or := by simp [XS.orParts]
  rule := by simp [T0]
  domain := by simp [T0]
  all := by simp [XS.allFiller]
  allTrans := by simp [XS.allFiller]
  ex := by simp [XS.exFiller]
  atLeast := by simp [XS.atLeastPart]
  atMost := by simp [XS.atMostPart]

/-- A one-element chain tableau. -/
def ctabEx : CTab T0 Unit where
  L _ := {⟨.atom 0, false⟩}
  E _ _ _ := True
  ind _ := ()
  symm := by simp
  mono := by simp
  noNegW := by simp
  nomPos := by simp
  nomNeg := by simp
  selfPos := by simp
  selfNeg := by simp
  clash := by simp
  not := by simp [XS.notPart]
  and := by simp [XS.andParts]
  or := by simp [XS.orParts]
  rule := by simp [T0]
  domain := by simp [T0]
  ex := by simp [XS.exFiller]
  atLeast := by simp [XS.atLeastPart]
  atMost := by simp [XS.atMostPart]
  allToW := by simp [XS.allFiller]
  allwNil := by simp
  allwStep := by simp
  allwSub := by simp
  allwTrans := by simp
  allwChain := by simp

/-! ## A real search state meets the hypotheses of `nfinal_of_complete` -/

/-- The ABox `A₀(a₀)`. -/
def aEx : XABox := ⟨[(0, .atom 0)], [], []⟩

def clEx : List XS := [⟨.nom 0, false⟩, ⟨.atom 0, false⟩]

theorem init_lab {x : QNode} {s : XS} (h : s ∈ (NS.init aEx [0]).label x) :
    (s = ⟨.nom 0, false⟩ ∨ s = ⟨.atom 0, false⟩) ∧ x = indPos 0 := by
  simp only [NS.init, aEx, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  rcases h with ⟨i, ⟨rfl, h⟩, rfl⟩ | ⟨p, ⟨rfl, -, h⟩, rfl⟩
  · exact ⟨Or.inl rfl, h.symm⟩
  · exact ⟨Or.inr rfl, h.symm⟩

theorem init_complete_gen (cl : List XS) : NComplete T0 cl (NS.init aEx [0]) ∧
    ¬ (NS.init aEx [0]).Clash T0.rias := by
  have part : ∀ {x : QNode} {s : XS}, s ∈ (NS.init aEx [0]).label x →
      s.notPart = none ∧ s.andParts = none ∧ s.orParts = none ∧ s.allFiller = none ∧
      s.atMostPart = none ∧ s.genPart = none := by
    intro x s h
    rcases (init_lab h).1 with rfl | rfl <;>
      simp [XS.notPart, XS.andParts, XS.orParts, XS.allFiller, XS.atMostPart, XS.genPart,
        XS.exFiller, XS.atLeastPart]
  constructor
  · rintro ⟨Gs, h⟩
    cases h with
    | not _ _ hs hp => rw [(part hs).1] at hp; cases hp
    | and _ _ hs hp => rw [(part hs).2.1] at hp; cases hp
    | and₂ _ _ hs hp => rw [(part hs).2.1] at hp; cases hp
    | or _ _ hs hp => rw [(part hs).2.2.1] at hp; cases hp
    | all _ _ hs hp => rw [(part hs).2.2.2.1] at hp; cases hp
    | allTrans _ _ hs hp => rw [(part hs).2.2.2.1] at hp; cases hp
    | rule _ _ hρ => simp [T0] at hρ
    | domain _ _ hδ => simp [T0] at hδ
    | choose _ _ hs hp => rw [(part hs).2.2.2.2.1] at hp; cases hp
    | gen _ _ _ hs hp => rw [(part hs).2.2.2.2.2] at hp; cases hp
    | merge _ _ hs hp => rw [(part hs).2.2.2.2.1] at hp; cases hp
    | nn _ _ _ hs hp => rw [(part hs).2.2.2.2.1] at hp; cases hp
    | @nom x i _ _ hs _ hne =>
        obtain ⟨h1, rfl⟩ := init_lab hs
        simp at h1
        subst h1
        exact hne (by simp [NS.init])
  · rintro ⟨x, _, ⟨c, h1, h2⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, _⟩ | ⟨s, hs, n, r, c, hp, -⟩⟩
    · rcases (init_lab h2).1 with h | h <;> simp at h
    · rcases (init_lab h).1 with h | h <;> simp at h
    · rcases (init_lab h).1 with h | h <;> simp at h
    · rcases (init_lab h).1 with h | h <;> simp at h
    · simp [NS.init, aEx] at h
    · rcases (init_lab h).1 with h | h <;> simp at h
    · rw [(part hs).2.2.2.2.1] at hp; cases hp

theorem init_complete_ex : NComplete T0 clEx (NS.init aEx [0]) ∧
    ¬ (NS.init aEx [0]).Clash T0.rias := init_complete_gen clEx

theorem clEx_closed : NClosed T0 clEx := by
  have hp : ∀ s ∈ clEx, s.notPart = none ∧ s.andParts = none ∧ s.orParts = none ∧
      s.allFiller = none ∧ s.atMostPart = none ∧ s.genPart = none := by
    intro s hs
    simp only [clEx, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      simp [XS.notPart, XS.andParts, XS.orParts, XS.allFiller, XS.atMostPart, XS.genPart,
        XS.exFiller, XS.atLeastPart]
  refine
    { not := ?_, and := ?_, or := ?_, all := ?_, trans := ?_, rule := by simp [T0],
      domain := by simp [T0], choose := ?_, gen := ?_, nn := ?_, selfGen := ?_,
      selfAtMost := ?_ } <;> intro s hs <;> have := hp s hs <;> intros <;> simp_all

/-- **Non-vacuity of `n_consistent_of_complete`**: its hypotheses hold for
the initial state of `A₀(a₀)` over the empty terminology, so the theorem
yields a model. -/
theorem n_consistent_nonvacuous : ∃ (D : Type) (I : XInterp D), I.modelsTBox ⟨[], [], [], []⟩ ∧
    I.modelsABox aEx := by
  obtain ⟨hcomp, hnc⟩ := init_complete_ex
  obtain ⟨D, I, hO, hA, -⟩ := n_consistent_of_complete (O := ⟨[], [], [], []⟩) clEx_closed
    Relation.ReflTransGen.refl hcomp hnc (i₀ := 0) (by simp)
    (by intro s hs; simp [clEx] at hs; rcases hs with rfl | rfl <;> trivial)
    (by simp [clEx]) (by intro s hs n r c hp; simp [clEx] at hs; rcases hs with rfl | rfl <;>
      simp [XS.atMostPart] at hp)
    (by intro i b h; simp [clEx] at h; simp [h.1]) (by simp [clEx]) rfl
    (by intro D I _; exact ⟨by simp, by simp, by simp, by simp⟩)
    (by simp [aEx, clEx]) (by simp [aEx]) (by simp [aEx])
  exact ⟨D, I, hO, hA⟩

/-! ## Lazy unfolding of a `CCEQ` host (`lazy_model`, `cceq_refutes`) -/

/-- The host `A₀ ≡ A₁` with marker `A₂` (`A₁ ⊑ A₂`): the source TBox. -/
def oLazy : XTBox := ⟨[⟨.atom 0, .atom 1⟩, ⟨.atom 1, .atom 0⟩, ⟨.atom 1, .atom 2⟩], [], [], []⟩

/-- The lazy encoding: the unfolding `A₀ → A₁` and the marker rule `A₁ → A₂`,
no rule from `A₁` back to `A₀`. -/
def tLazy : XTerm := ⟨[⟨[⟨.atom 0, false⟩], ⟨.atom 1, false⟩⟩,
  ⟨[⟨.atom 1, false⟩], ⟨.atom 2, false⟩⟩], [], [], [], []⟩

/-- The single host `A₀` with definition `A₁`. -/
def zLazy : LazyDefs where
  isH a := a = 0
  dfn _ := .atom 1
  rk _ := 0
  bound := 1
  rk_lt := by intros; omega
  acyc := by intro a _; simp [XC.AllAtoms]

/-- A one-element tableau labelled `A₃` (no host, no marker). -/
def qtabLazy : QTab tLazy Unit where
  L _ := {⟨.atom 3, false⟩}
  E _ _ _ := True
  ind _ := ()
  symm := by simp
  mono := by simp
  noW := by simp [XS.NoW]
  nomPos := by simp
  nomNeg := by simp
  selfPos := by simp
  selfNeg := by simp
  clash := by simp
  not := by simp [XS.notPart]
  and := by simp [XS.andParts]
  or := by simp [XS.orParts]
  rule := by simp [tLazy]
  domain := by simp [tLazy]
  all := by simp [XS.allFiller]
  allTrans := by simp [XS.allFiller]
  ex := by simp [XS.exFiller]
  atLeast := by simp [XS.atLeastPart]
  atMost := by simp [XS.atMostPart]

theorem lazy_hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm tLazy →
    (∀ a, zLazy.isH a → ∀ x, I.sat (zLazy.dfn a) x → I.atom a x) → I.modelsTBox oLazy := by
  intro D I hT hH
  obtain ⟨hr, -⟩ := hT
  have r1 := hr ⟨[⟨.atom 0, false⟩], ⟨.atom 1, false⟩⟩ (by simp [tLazy]) (by simp [XLRule.PosTrig])
  have r2 := hr ⟨[⟨.atom 1, false⟩], ⟨.atom 2, false⟩⟩ (by simp [tLazy]) (by simp [XLRule.PosTrig])
  refine ⟨?_, by simp [oLazy], by simp [oLazy], by simp [oLazy]⟩
  intro g hg x hx
  simp only [oLazy, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simpa [XInterp.modelsRule, XInterp.sat] using r1 x (by simpa [XInterp.sat] using hx)
  · exact hH 0 rfl x hx
  · simpa [XInterp.modelsRule, XInterp.sat] using r2 x (by simpa [XInterp.sat] using hx)

/-- **Non-vacuity of `cceq_refutes`** (and so of `lazy_model`): on the
host `A₀ ≡ A₁` with marker `A₂`, a tableau without the marker refutes the
candidate `A₀`: there is a model of the source TBox satisfying the label in
which `A₀` is false. -/
theorem cceq_nonvacuous : ∃ I : XInterp Unit, I.modelsTBox oLazy ∧
    (∀ s ∈ qtabLazy.L (), I.satS s ()) ∧ ¬ I.atom 0 () :=
  cceq_refutes qtabLazy zLazy (O := oLazy) rfl lazy_hcomp
    (by intro a ha p; simp [qtabLazy, zLazy] at ha ⊢; subst ha; simp)
    (by
      intro ρ hρ _
      simp only [tLazy, List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · exact Or.inr ⟨0, rfl, rfl, rfl⟩
      · left; intro t ht a h; simp at ht; subst ht; cases h; simp [zLazy])
    (h := 0) (m := 2) rfl (by simp [zLazy]) [.atom 1]
    (by
      intro D I hT P hP x hx
      simp at hP; subst hP
      have r2 := hT.1 ⟨[⟨.atom 1, false⟩], ⟨.atom 2, false⟩⟩ (by simp [tLazy]) (by simp [XLRule.PosTrig])
      simpa [XInterp.modelsRule, XInterp.sat] using r2 x (by simpa [XInterp.sat] using hx))
    (by intro D I x hx; exact ⟨_, List.mem_singleton_self _, hx⟩)
    () (by simp [qtabLazy])

/-! ## The SHOIQ fragment condition (`nside_frag`, `owl_frag_consistent`) -/

/-- The empty TBox, in the SHOIQ + Self fragment over the individual `0`. -/
def oEmpty : XTBox := ⟨[], [], [], []⟩

theorem xtop_oEmpty : xtop oEmpty = T0 := rfl

theorem oEmpty_frag : oEmpty.ShoiqFrag [0] := ⟨rfl, by simp [oEmpty]⟩

/-- **Non-vacuity of `owl_frag_consistent`**: every hypothesis holds for the
ABox `A₀(a₀)` over the empty TBox, with the initial state as the complete
state; so the theorem certifies OWL consistency. -/
theorem frag_nonvacuous {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) :
    ¬ OWL.Inconsistent (oEmpty.toOWL cn rn inm aEx) := by
  obtain ⟨hcomp, hnc⟩ := init_complete_gen (nclFrag oEmpty aEx [0] [])
  exact owl_frag_consistent hcn hrn hinm (E := []) oEmpty_frag
    (by
      intro e he d hd
      simp [aEx] at he; subst he
      simp [XC.xsubs] at hd; subst hd
      exact ⟨trivial, by simp, by simp, by simp⟩)
    (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) (i₀ := 0) (by simp)
    Relation.ReflTransGen.refl hcomp hnc

/-! ## The requirement invariant (`NStep.req_keep`) on a real run -/

def clLoop : List XS := [⟨.nom 0, false⟩, sLoop, ⟨.atom 1, false⟩, ⟨.self ⟨0, false⟩, false⟩,
  ⟨.self ⟨0, true⟩, false⟩]

theorem clLoop_closed : NClosed tLoop clLoop := by
  refine
    { not := ?_, and := ?_, or := ?_, all := ?_, trans := ?_, rule := by simp [tLoop, clLoop],
      domain := by simp [tLoop], choose := ?_, gen := ?_, nn := ?_, selfGen := ?_,
      selfAtMost := ?_ } <;> intro s hs <;> simp only [clLoop, List.mem_cons, List.not_mem_nil,
      or_false] at hs <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp [XS.notPart, XS.andParts, XS.orParts, XS.allFiller, XS.atMostPart, XS.genPart,
      XS.exFiller, XS.atLeastPart, sLoop, clLoop, SelfOK, Role.inverse]

theorem clLoop_pos {s : XS} (h : s ∈ clLoop) : s.neg = false ∧ s.atMostPart = none ∧
    s.c ≠ .bottom := by
  simp only [clLoop, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [XS.atMostPart, sLoop]

/-- A state of `NInv` whose labels lie in `clLoop` and whose inequalities
are irreflexive does not clash. -/
theorem no_clash_loop {S : NS} (hI : NInv clLoop [0] aLoop S)
    (hneq : ∀ p ∈ S.neq, p.1 ≠ p.2) : ¬ S.Clash tLoop.rias := by
  rintro ⟨x, hx, ⟨c, -, h⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, -⟩ | ⟨s, hs, n, r, c, hp, -⟩⟩
  · simpa using (clLoop_pos (hI.labels x hx _ h)).1
  · simpa using (clLoop_pos (hI.labels x hx _ h)).2.2
  · simpa using (clLoop_pos (hI.labels x hx _ h)).1
  · simpa using (clLoop_pos (hI.labels x hx _ h)).1
  · exact hneq _ h rfl
  · simpa using (clLoop_pos (hI.labels x hx _ h)).1
  · rw [(clLoop_pos (hI.labels x hx _ hs)).2.1] at hp; cases hp

/-- **Non-vacuity of `NStep.req_keep`**: after the generating rule at the
individual `o` of `(≥2 R.C)(o)` (state `S`, invariant `NInv`), the rule
`C → {o}` at a new successor gives a clash-free state `S'` in which `o` is
alive, and `o`'s requirement `≥2 R.C`, satisfied in `S`, is satisfied in
`S'`. -/
theorem req_keep_nonvacuous : ∃ (S : NS) (Gs : List NS) (S' : NS),
    NInv clLoop [0] aLoop S ∧ NStep tLoop clLoop S Gs ∧ S' ∈ Gs ∧ ¬ S'.Clash tLoop.rias ∧
    indPos 0 ∈ S'.alive ∧ S.Req tLoop.rias (indPos 0) 2 ⟨0, false⟩ ⟨.atom 1, false⟩ ∧
    S'.Req tLoop.rias (indPos 0) 2 ⟨0, false⟩ ⟨.atom 1, false⟩ := by
  classical
  have hI0 : NInv clLoop [0] aLoop (NS.init aLoop [0]) :=
    NInv.init (by intro p hp _; simp [aLoop] at hp; subst hp; simp [clLoop, sLoop])
      (by simp [clLoop]) (by simp [aLoop])
  set S0 := NS.init aLoop [0]
  set o := indPos 0
  set k := clLoop.idxOf sLoop
  obtain ⟨g, hg⟩ := exists_fresh_gen S0.created o k 2
  have hfa : ∀ v ∈ genPosG o k g 2, v ∉ S0.alive := fun v hv ha => hg v hv (hI0.aliveC ha)
  have ho : o ∈ S0.alive := by simp [S0, o, NS.init]
  have hs : sLoop ∈ S0.label o := by simp [S0, o, NS.init, aLoop, sLoop]
  set f : XS := ⟨.atom 1, false⟩
  set S1 := S0.mkN o ⟨0, false⟩ f (genPosG o k g 2)
  have hgen : NStep tLoop clLoop S0 [S1] := by
    refine NStep.gen g ho (NS.not_blk_short (by simp [o, indPos])) hs
      (by simp [sLoop, XS.genPart, XS.exFiller, XS.atLeastPart, f]) ?_ hg
    rintro ⟨zs, hnd, hlen, hz, -⟩
    have : ∀ z ∈ zs, z = o := by
      intro z hz'
      have := (hz z hz').1.1.2.1
      simp [S0, NS.init, o] at this ⊢; exact this
    match zs, hlen with
    | [a, b], _ => simp [this a (by simp), this b (by simp)] at hnd
  have hI1 : NInv clLoop [0] aLoop S1 := hgen.ninv clLoop_closed hI0 _ (by simp)
  have hq1 : S1.Req tLoop.rias o 2 ⟨0, false⟩ f := gen_req ho hfa
  set y := o ++ [Nat.pair k (Nat.pair g 0)]
  have hy : y ∈ genPosG o k g 2 := NS.genPosG_mem.2 ⟨0, by omega, rfl⟩
  have hya : y ∈ S1.alive := mkN_alive.2 (Or.inr hy)
  set S2 := S1.addLabel y ⟨.nom 0, false⟩
  have hrule : NStep tLoop clLoop S1 [S2] :=
    NStep.rule (ρ := ⟨[f], ⟨.nom 0, false⟩⟩) hya
      (NS.not_ind_of_not_blk (NS.not_blk_short (by simp [y, o, indPos])))
      (by simp [tLoop, f]) (by rw [mkN_label hy]; simp)
      (by rw [mkN_label hy]; simp [f])
  have hI2 : NInv clLoop [0] aLoop S2 := hrule.ninv clLoop_closed hI1 _ (by simp)
  have hnc : ¬ S2.Clash tLoop.rias := by
    apply no_clash_loop hI2
    intro p hp
    simp only [S2, S1, NS.addLabel, NS.mkN, NS.addE, NS.mk0, Finset.mem_union,
      Finset.mem_filter] at hp
    rcases hp with hp | ⟨-, hp⟩
    · simp [S0, NS.init, aLoop] at hp
    · exact hp
  have ho2 : o ∈ S2.alive := show o ∈ S1.alive from mkN_alive.2 (Or.inl ho)
  exact ⟨S1, [S2], S2, hI1, hrule, by simp, hnc, ho2, hq1,
    hrule.req_keep hI1 (by simp) hnc ho2 hq1⟩

/-- **Non-vacuity of `owl_frag_exact`** (and `n_decide`): for `A₀(a₀)` over
the empty TBox the clash-free search terminates from the initial state (it
is complete), so the theorem applies and the search does not close. -/
theorem frag_exact_nonvacuous {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) :
    (NCloses (xtop oEmpty) (nclFrag oEmpty aEx [0] []) (NS.init aEx [0]) ↔
      OWL.Inconsistent (oEmpty.toOWL cn rn inm aEx)) ∧
    ¬ NCloses (xtop oEmpty) (nclFrag oEmpty aEx [0] []) (NS.init aEx [0]) := by
  obtain ⟨hcomp, -⟩ := init_complete_gen (nclFrag oEmpty aEx [0] [])
  have hacc : Acc (fun S' S => NNextC (xtop oEmpty) (nclFrag oEmpty aEx [0] []) S S')
      (NS.init aEx [0]) :=
    Acc.intro _ fun _ h => absurd ⟨_, h.2.choose_spec.1⟩ hcomp
  have hiff := owl_frag_exact hcn hrn hinm (E := []) oEmpty_frag
    (by
      intro e he d hd
      simp [aEx] at he; subst he
      simp [XC.xsubs] at hd; subst hd
      exact ⟨trivial, by simp, by simp, by simp⟩)
    (by simp [aEx]) (by simp [aEx]) (by simp [aEx]) (i₀ := 0) (by simp) hacc
  exact ⟨hiff, fun h => frag_nonvacuous hcn hrn hinm (hiff.1 h)⟩

/-! ## The NN requirement moves (`NStep.nreq_moves`) on a real step -/

def amD : XS := ⟨.atMost 0 ⟨0, false⟩ (.atom 2), false⟩

/-- `(≥2 R.C)(o)` and `(≤0 R.D)(o)`. -/
def aLoop2 : XABox := ⟨[(0, .atLeast 2 ⟨0, false⟩ (.atom 1)), (0, .atMost 0 ⟨0, false⟩ (.atom 2))],
  [], []⟩

def clLoop2 : List XS := clLoop ++ [amD, ⟨.atom 2, false⟩, ⟨.atom 2, true⟩]

/-- **Non-vacuity of `NStep.nreq_moves`**: at the individual `o` of
`aLoop2` the NN requirement of `≤0 R.D` holds; after the generating rule the
state does not clash and the requirement is still there. -/
theorem nreq_moves_nonvacuous : ∃ (S : NS) (Gs : List NS) (S' : NS),
    NInv clLoop2 [0] aLoop2 S ∧ NStep tLoop clLoop2 S Gs ∧ S' ∈ Gs ∧ ¬ S'.Clash tLoop.rias ∧
    indPos 0 ∈ S.alive ∧ S.NReq tLoop.rias (indPos 0) 0 ⟨0, false⟩ (.atom 2) ∧
    amD ∈ S.label (indPos 0) ∧
    ∃ x' ∈ S'.alive, x'.length = 1 ∧ S'.NReq tLoop.rias x' 0 ⟨0, false⟩ (.atom 2) ∧
      amD ∈ S'.label x' := by
  classical
  have hI0 : NInv clLoop2 [0] aLoop2 (NS.init aLoop2 [0]) :=
    NInv.init (by intro p hp _; simp [aLoop2] at hp; rcases hp with rfl | rfl <;>
      simp [clLoop2, clLoop, sLoop, amD]) (by simp [clLoop2, clLoop]) (by simp [aLoop2])
  set S0 := NS.init aLoop2 [0]
  set o := indPos 0
  set k := clLoop2.idxOf sLoop
  obtain ⟨g, hg⟩ := exists_fresh_gen S0.created o k 2
  have ho : o ∈ S0.alive := by simp [S0, o, NS.init]
  have hs : sLoop ∈ S0.label o := by simp [S0, o, NS.init, aLoop2, sLoop]
  have hm : amD ∈ S0.label o := by simp [S0, o, NS.init, aLoop2, amD]
  set f : XS := ⟨.atom 1, false⟩
  set S1 := S0.mkN o ⟨0, false⟩ f (genPosG o k g 2)
  have hgen : NStep tLoop clLoop2 S0 [S1] := by
    refine NStep.gen g ho (NS.not_blk_short (by simp [o, indPos])) hs
      (by simp [sLoop, XS.genPart, XS.exFiller, XS.atLeastPart, f]) ?_ hg
    rintro ⟨zs, hnd, hlen, hz, -⟩
    have : ∀ z ∈ zs, z = o := by
      intro z hz'
      have := (hz z hz').1.1.2.1
      simp [S0, NS.init, o] at this ⊢; exact this
    match zs, hlen with
    | [a, b], _ => simp [this a (by simp), this b (by simp)] at hnd
  have lab : ∀ v, ∀ s ∈ S1.label v, s = ⟨.nom 0, false⟩ ∨ s = sLoop ∨ s = amD ∨ s = f := by
    intro v t ht
    by_cases hv : v ∈ genPosG o k g 2
    · rw [mkN_label hv] at ht; simp at ht; exact Or.inr (Or.inr (Or.inr ht))
    · have : t ∈ S0.label v := by
        simpa [S1, NS.mkN, NS.addE, NS.mk0, hv] using ht
      simp only [S0, NS.init, aLoop2, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with ⟨i, ⟨rfl, -⟩, rfl⟩ | ⟨p, ⟨rfl | rfl, -⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hnc : ¬ S1.Clash tLoop.rias := by
    rintro ⟨x, -, ⟨c, -, h⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, -⟩ | ⟨t, ht, n, r, c, hp, ys, -, hl, -, hys⟩⟩
    · rcases lab _ _ h with h | h | h | h <;> simp [sLoop, amD, f] at h
    · rcases lab _ _ h with h | h | h | h <;> simp [sLoop, amD, f] at h
    · rcases lab _ _ h with h | h | h | h <;> simp [sLoop, amD, f] at h
    · rcases lab _ _ h with h | h | h | h <;> simp [sLoop, amD, f] at h
    · simp only [S1, NS.mkN, NS.addE, NS.mk0, Finset.mem_union, Finset.mem_filter] at h
      rcases h with h | ⟨-, h⟩
      · simp [S0, NS.init, aLoop2] at h
      · exact h rfl
    · rcases lab _ _ h with h | h | h | h <;> simp [sLoop, amD, f] at h
    · rcases lab _ _ ht with rfl | rfl | rfl | rfl <;>
        simp [XS.atMostPart, sLoop, amD, f] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      match ys, hl with
      | [y], _ =>
        rcases lab _ _ (hys y (by simp)).2 with h | h | h | h <;> simp [sLoop, amD, f] at h
  have hq : S0.NReq tLoop.rias o 0 ⟨0, false⟩ (.atom 2) := ⟨[], by simp, rfl, by simp, by simp⟩
  exact ⟨S0, [S1], S1, hI0, hgen, by simp, hnc, ho, hq, hm,
    hgen.nreq_moves hI0 (by simp) hnc ho rfl hq hm⟩

/-- **Non-vacuity of `n_unsat_exact`**: the test of `A₀` through the
individual `0` over the empty TBox meets every hypothesis (the initial
state is complete, so the clash-free search terminates); the search does
not close, so `A₀` is satisfiable. -/
theorem unsat_exact_nonvacuous :
    ¬ ∀ (D : Type) (I : XInterp D), I.modelsTBox oEmpty → ∀ x, ¬ I.sat (.atom 0) x := by
  obtain ⟨hcomp, hnc⟩ := init_complete_gen (nclFrag oEmpty (aTest 0 (.atom 0)) [0] [])
  have hacc : Acc (fun S' S => NNextC (xtop oEmpty) (nclFrag oEmpty (aTest 0 (.atom 0)) [0] []) S S')
      (NS.init (aTest 0 (.atom 0)) [0]) :=
    Acc.intro _ fun _ h => absurd ⟨_, h.2.choose_spec.1⟩ hcomp
  rw [← n_unsat_exact (E := []) (j := 0) (C := .atom 0) oEmpty_frag (by simp) (by simp [oEmpty])
    (by simp [XC.NoNom])
    (by
      intro e he d hd
      simp at he; subst he
      simp [XC.xsubs] at hd; subst hd
      exact ⟨trivial, by simp, by simp, by simp⟩) hacc]
  intro hcl
  cases hcl with
  | clash h => exact hnc h
  | step h _ => exact hcomp ⟨_, h⟩

/-! ## Termination without number restrictions (`NTerm`) -/

/-- `A₀ ⊑ ∃R.(A₁ ⊓ {a₀})`: the search runs the generating rule and the
nominal rule. -/
def oNom : XTBox := ⟨[⟨.atom 0, .some ⟨0, false⟩ (.and (.atom 1) (.nom 0))⟩], [], [], []⟩

/-- **Non-vacuity of `owl_frag_exact_noCount`** (and of `nnextC_acc_of_bound`,
`init_acc_noAtMost`): every hypothesis holds for `A₀(a₀)` over `oNom`, so
the clash-free search provably terminates there and decides OWL
consistency. -/
theorem noCount_nonvacuous {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) :
    Acc (fun S' S => NNextC (xtop oNom) (nclFrag oNom aEx [0] []) S S') (NS.init aEx [0]) ∧
    (NCloses (xtop oNom) (nclFrag oNom aEx [0] []) (NS.init aEx [0]) ↔
      OWL.Inconsistent (oNom.toOWL cn rn inm aEx)) := by
  have hok : ∀ d ∈ (XC.atom 0).xsubs oNom.trans ++
      (XC.some ⟨0, false⟩ (.and (.atom 1) (.nom 0))).xsubs oNom.trans,
      d.ShoiqOK (xtop oNom) [0] ∧ d.NoCount := by
    intro d hd
    simp [XC.xsubs, XC.variants, oNom] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩
  have hO : oNom.ShoiqFrag [0] := ⟨rfl, by
    intro g hg d hd; simp [oNom] at hg; subst hg; exact (hok d hd).1⟩
  have hE : ∀ e ∈ aEx.types.map (·.2) ++ [], ∀ d ∈ e.xsubs oNom.trans,
      d.ShoiqOK (xtop oNom) [0] ∧ d.NoCount := by
    intro e he d hd
    simp [aEx] at he; subst he
    simp [XC.xsubs] at hd; subst hd
    exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩
  exact owl_frag_exact_noCount hcn hrn hinm hO (fun e he d hd => (hE e he d hd).1)
    (by intro g hg d hd; simp [oNom] at hg; subst hg; exact (hok d hd).2)
    (fun e he d hd => (hE e he d hd).2) (by simp [aEx]) (by simp [aEx]) (by simp [aEx])
    (i₀ := 0) (by simp)

/-- **Non-vacuity of `owl_n_subsumption_exact_noCount`** (and of
`n_subsumption_exactA`, `owl_n_subsumption_exact`): every hypothesis holds
for the TBox `oNom`, the ABox `A₀(a₀)` and the test individual `1`, so the
search provably terminates there and decides `A₀ ⊑ A₁` against OWL. -/
theorem subOWL_nonvacuous {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) :
    Acc (fun S' S => NNextC (xtop oNom) (nclFrag oNom (aAdd aEx 1 (subT 0 1)) [0, 1] []) S S')
      (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ∧
    (NCloses (xtop oNom) (nclFrag oNom (aAdd aEx 1 (subT 0 1)) [0, 1] [])
        (NS.init (aAdd aEx 1 (subT 0 1)) [0, 1]) ↔
      OWL.EntailsSub (oNom.toOWL cn rn inm aEx) (cn 0) (cn 1)) := by
  have hok : ∀ d ∈ (XC.atom 0).xsubs oNom.trans ++
      (XC.some ⟨0, false⟩ (.and (.atom 1) (.nom 0))).xsubs oNom.trans,
      d.ShoiqOK (xtop oNom) [0, 1] ∧ d.NoCount := by
    intro d hd
    simp [XC.xsubs, XC.variants, oNom] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩
  have hO : oNom.ShoiqFrag [0, 1] := ⟨rfl, by
    intro g hg d hd; simp [oNom] at hg; subst hg; exact (hok d hd).1⟩
  have hE : ∀ e ∈ aEx.types.map (·.2) ++ [], ∀ d ∈ e.xsubs oNom.trans,
      d.ShoiqOK (xtop oNom) [0, 1] ∧ d.NoCount := by
    intro e he d hd
    simp [aEx] at he; subst he
    simp [XC.xsubs] at hd; subst hd
    exact ⟨⟨trivial, by simp, by simp, by simp⟩, trivial⟩
  exact owl_n_subsumption_exact_noCount hcn hrn hinm hO (by simp)
    (by intro g hg; simp [oNom] at hg; subst hg; simp [XC.NoNom])
    ⟨by simp [aEx, XC.NoNom], by simp [aEx], by simp [aEx]⟩
    (fun e he d hd => (hE e he d hd).1)
    (by intro g hg d hd; simp [oNom] at hg; subst hg; exact (hok d hd).2)
    (fun e he d hd => (hE e he d hd).2) (by simp [aEx]) (by simp [aEx]) (by simp [aEx])

end ContextCalculus.KoncludeHT
