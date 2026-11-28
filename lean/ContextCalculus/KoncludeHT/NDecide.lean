import ContextCalculus.KoncludeHT.NSearch
import ContextCalculus.KoncludeHT.NModel

/-!
# SHOIQ + Self: a complete clash-free search state is a finished forest

`nfinal_of_complete`: under the state invariant `NInv` (proved for every
reachable state in `NInv.step`), a state of the SHOIQ + Self search in which
no rule applies and no clash occurs, read as an `NGraph` (`NS.toNG`: lateral
edges kept between unblocked nodes), is a finished nominal forest
(`NFinal`).  Hence `nmodel_of_final` gives a model of TBox and ABox
(`nmodel_of_complete`).

The two places where nominals make this harder than SHIQ:

* a nominal node's generating requirements count only children and
  nominals (`RNbr`), so they survive the blocking of lateral neighbours;
* at a nominal with `≤n R.C`, a blockable lateral neighbour with `C`
  contradicts completeness (`no_lat_C`): the NN rule has fired, so `m`
  pairwise unequal nominal neighbours with `C` and `≤m R.C` are present,
  and the neighbour can be merged into one of them (or there is a clash).
-/

namespace ContextCalculus.KoncludeHT

open NS

variable {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox} {S : NS}

def SelfOK (cl : List XS) (r : Role) : Prop :=
  (⟨.self r, false⟩ : XS) ∈ cl ∧ (⟨.self r.inverse, false⟩ : XS) ∈ cl

theorem SelfOK.inv {cl : List XS} {r : Role} (h : SelfOK cl r) : SelfOK cl r.inverse :=
  ⟨h.2, by rw [Role.inverse_inverse]; exact h.1⟩

/-- The invariant of reachable states (for an ABox `A` over `inds`). -/
structure NInv (cl : List XS) (inds : List Nat) (A : XABox) (S : NS) : Prop
    extends S.Inv0 where
  nilA : [] ∉ S.alive
  tree : ∀ x k, x ++ [k] ∈ S.alive → x ≠ [] → x ∈ S.alive
  latShape : ∀ u ∈ S.alive, ∀ v ∈ S.alive, ∀ r ∈ S.lat u v,
    (u.length = 1 ∨ v.length = 1) ∧ ¬ TreeRel u v
  latSym : ∀ u v, ∀ r ∈ S.lat u v, r.inverse ∈ S.lat v u
  indA : ∀ i ∈ inds, S.ind i ∈ S.alive ∧ (S.ind i).length = 1 ∧
    (⟨.nom i, false⟩ : XS) ∈ S.label (S.ind i)
  indN : ∀ i, i ∉ inds → S.ind i = []
  labels : ∀ x ∈ S.alive, ∀ s ∈ S.label x, s ∈ cl
  types : ∀ p ∈ A.types, p.1 ∈ inds → (⟨p.2, false⟩ : XS) ∈ S.label (S.ind p.1)
  roles : ∀ p ∈ A.roles, p.2.1 ∈ inds → p.2.2 ∈ inds → p.1 ∈ S.lat (S.ind p.2.1) (S.ind p.2.2)
  diff : ∀ p ∈ A.diff, p.1 ∈ inds → p.2 ∈ inds → (S.ind p.1, S.ind p.2) ∈ S.neq
  /-- Every edge role has its `Self` concepts in the closure (for merges of a
  node into its parent). -/
  eroleR : ∀ v, ∀ r ∈ S.erole v, SelfOK cl r
  latR : ∀ u v, ∀ r ∈ S.lat u v, SelfOK cl r

def NComplete (T : XTerm) (cl : List XS) (S : NS) : Prop := ¬ ∃ Gs, NStep T cl S Gs

/-! ## Blocking facts -/

namespace NS

noncomputable def rep (S : NS) (y : QNode) : QNode := by
  classical
  exact if h : S.DBlk y then Classical.choose h else y

theorem blk_prefix {a x : QNode} (h : a <+: x) (ha : S.Blk a) : S.Blk x := by
  obtain ⟨z, hz, hd⟩ := ha; exact ⟨z, hz.trans h, hd⟩

theorem blk_child {x : QNode} {k : Nat} (hx : ¬ S.Blk x) :
    S.Blk (x ++ [k]) ↔ S.DBlk (x ++ [k]) := by
  constructor
  · rintro ⟨z, hz, hd⟩
    rcases (List.prefix_concat_iff).1 hz with h | h
    · subst h; exact hd
    · exact absurd ⟨z, h, hd⟩ hx
  · intro h; exact ⟨_, List.prefix_refl _, h⟩

theorem rep_spec {y : QNode} (h : S.DBlk y) : S.BlockedBy y (S.rep y) := by
  classical
  have : S.rep y = Classical.choose h := by simp [NS.rep, h]
  rw [this]; exact Classical.choose_spec h

theorem dblk_len {y : QNode} (h : S.DBlk y) : 3 ≤ y.length := by
  obtain ⟨w, hw, hl, -⟩ := h
  have := hw.length_le
  rw [List.length_dropLast] at this; omega

/-- Nominal nodes and their children are never blocked. -/
theorem not_blk_short {x : QNode} (hx : x.length ≤ 2) : ¬ S.Blk x := by
  rintro ⟨z, hz, hd⟩
  have := dblk_len hd; have := hz.length_le; omega

theorem not_ind_of_not_blk {x : QNode} (h : ¬ S.Blk x) : ¬ S.Ind x := by
  rintro ⟨z, hz, _, hd⟩; exact h ⟨z, hz, hd⟩

end NS

theorem NInv.alive_prefix (h : NInv cl inds A S) {x : QNode} (hx : x ∈ S.alive) :
    ∀ {a}, a <+: x → a ≠ [] → a ∈ S.alive := by
  induction x using List.reverseRecOn with
  | nil => intro a ha hne; rw [List.prefix_nil] at ha; exact absurd ha hne
  | append_singleton x k ih =>
      intro a ha hne
      rcases (List.prefix_concat_iff).1 ha with ha | ha
      · rw [ha]; exact hx
      · have hx' : x ≠ [] := by
          intro h; subst h; rw [List.prefix_nil] at ha; exact hne ha
        exact ih (h.tree x k hx hx') ha hne

/-! ## The graph of a state -/

/-- The graph of a state: alive nodes, lateral edges between unblocked nodes;
individuals outside `inds` are sent to the node of `i₀`. -/
noncomputable def NS.toNG (S : NS) (inds : List Nat) (i₀ : Nat) : NGraph := by
  classical
  exact
    { nodes := S.alive
      label := S.label
      erole := S.erole
      blk := S.Blk
      rep := S.rep
      lat := fun u v => if u ∈ S.alive ∧ v ∈ S.alive ∧ ¬ S.Blk u ∧ ¬ S.Blk v then S.lat u v else ∅
      ind := fun i => if i ∈ inds then S.ind i else S.ind i₀ }

theorem toNG_lat {u v : QNode} {i₀ : Nat} {r : Role} :
    r ∈ (S.toNG inds i₀).lat u v ↔
      (u ∈ S.alive ∧ v ∈ S.alive ∧ ¬ S.Blk u ∧ ¬ S.Blk v) ∧ r ∈ S.lat u v := by
  classical
  simp only [NS.toNG]
  split_ifs with h
  · exact ⟨fun hr => ⟨h, hr⟩, fun hr => hr.2⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hr => h hr.1

theorem toNG_nnbr {H : List RIA} {i₀ : Nat} {x y : QNode} {r : Role} (hx : x ∈ S.alive)
    (h : (S.toNG inds i₀).NNbr H x r y) : S.Nbr H x r y := by
  rcases h with ⟨_, hy, h⟩ | ⟨r', hr', hsub⟩ | ⟨rfl, hl⟩
  · exact ⟨hx, hy, by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  · obtain ⟨⟨_, hy, _⟩, hr⟩ := toNG_lat.1 hr'
    exact ⟨hx, hy, Or.inr (Or.inr (Or.inl ⟨r', hr, hsub⟩))⟩
  · exact ⟨hx, hx, Or.inr (Or.inr (Or.inr ⟨rfl, hl⟩))⟩

theorem rnbr_to_nnbr (hI : NInv cl inds A S) {H : List RIA} {i₀ : Nat} {x z : QNode} {r : Role}
    (hb : ¬ S.Blk x) (h : S.RNbr H x r z) : (S.toNG inds i₀).NNbr H x r z := by
  obtain ⟨⟨hx, hz, h⟩, hc⟩ := h
  rcases h with h | h | ⟨r', hr', hsub⟩ | ⟨rfl, hl⟩
  · exact Or.inl ⟨hx, hz, Or.inl h⟩
  · exact Or.inl ⟨hx, hz, Or.inr h⟩
  · refine Or.inr (Or.inl ⟨r', toNG_lat.2 ⟨⟨hx, hz, hb, ?_⟩, hr'⟩, hsub⟩)
    apply NS.not_blk_short
    rcases (hI.latShape x hx z hz r' hr').1 with h1 | h1
    · rcases hc h1 with h2 | h2
      · omega
      · have := congrArg List.length h2; rw [List.length_dropLast] at this; omega
    · omega
  · exact Or.inr (Or.inr ⟨rfl, hl⟩)

/-! ## Fresh generations -/

theorem exists_notMem_nat (C : Finset Nat) : ∃ g, g ∉ C :=
  ⟨C.sup id + 1, fun h => by have := Finset.le_sup (f := id) h; simp only [id] at this; omega⟩

theorem exists_fresh_gen (C : Finset QNode) (x : QNode) (k n : Nat) :
    ∃ g, ∀ v ∈ genPosG x k g n, v ∉ C := by
  classical
  obtain ⟨g, hg⟩ := exists_notMem_nat
    (C.image fun v => (Nat.unpair (Nat.unpair (v.getLast?.getD 0)).2).1)
  refine ⟨g, fun v hv hvC => hg ?_⟩
  obtain ⟨i, _, rfl⟩ := genPosG_mem.1 hv
  exact Finset.mem_image.2 ⟨_, hvC, by simp⟩

theorem exists_fresh_nn (C : Finset QNode) (x : QNode) (k n : Nat) :
    ∃ g, ∀ v ∈ nnPos x k g n, v ∉ C := by
  classical
  obtain ⟨g, hg⟩ := exists_notMem_nat
    (C.image fun v => (Nat.unpair ((Nat.unpair (v.headD 0)).1 - 1)).2)
  refine ⟨g, fun v hv hvC => hg ?_⟩
  obtain ⟨i, _, rfl⟩ := nnPos_mem.1 hv
  exact Finset.mem_image.2 ⟨_, hvC, by simp⟩

theorem nreq_of_complete (hcomp : NComplete T cl S) {x : QNode} (hx : x ∈ S.alive)
    (hb : ¬ S.Blk x) {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role} {f : XS}
    (hp : s.genPart = some (n, r, f)) : S.Req T.rias x n r f := by
  by_contra hreq
  obtain ⟨g, hg⟩ := exists_fresh_gen S.created x (cl.idxOf s) n
  exact hcomp ⟨_, .gen g hx hb hs hp hreq hg⟩

/-! ## Merges -/

open Classical in
/-- The alternatives of the at-most merge for a list of candidates. -/
noncomputable def nmergeAlts (S : NS) (x : QNode) (ys : List QNode) : List NS :=
  ys.flatMap fun y => ys.filterMap fun z =>
    if y ≠ z ∧ ¬ S.Neq y z ∧ CanMerge x y z then some (S.merge y z) else none

theorem NS.neq_symm {y z : QNode} (h : S.Neq y z) : S.Neq z y := h.symm

theorem nmerge_applicable {x : QNode} (hx : x ∈ S.alive) (hi : ¬ S.Ind x) {s : XS}
    (hs : s ∈ S.label x) {n : Nat} {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c))
    {ys : List QNode} (hnd : ys.Nodup) (hlen : ys.length = n + 1)
    (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)
    (hpair : ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z)
    (hcan : ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z → CanMerge x y z ∨ CanMerge x z y) :
    ∃ Gs, NStep T cl S Gs := by
  classical
  refine ⟨nmergeAlts S x ys, .merge hx hi hs hp hnd hlen hall hpair ?_ ?_⟩
  · intro y hy z hz hyz hnq
    rcases hcan y hy z hz hyz hnq with h | h
    · refine Or.inl ⟨h, ?_⟩
      simp only [nmergeAlts, List.mem_flatMap, List.mem_filterMap]
      exact ⟨y, hy, z, hz, by rw [if_pos ⟨hyz, hnq, h⟩]⟩
    · refine Or.inr ⟨h, ?_⟩
      simp only [nmergeAlts, List.mem_flatMap, List.mem_filterMap]
      exact ⟨z, hz, y, hy, by rw [if_pos ⟨Ne.symm hyz, fun h' => hnq h'.symm, h⟩]⟩
  · intro S' hS'
    simp only [nmergeAlts, List.mem_flatMap, List.mem_filterMap] at hS'
    obtain ⟨y, hy, z, hz, hif⟩ := hS'
    split_ifs at hif with hc
    · cases hif; exact ⟨y, hy, z, hz, hc.1, hc.2.1, hc.2.2, rfl⟩

/-- The neighbours of `x` that `≤`-merges can always combine: children, the
parent, nominals, `x` itself. -/
def Cls (x y : QNode) : Prop :=
  (2 ≤ y.length ∧ y.dropLast = x) ∨ (2 ≤ x.length ∧ y = x.dropLast) ∨ y.length = 1 ∨ y = x

theorem pair_merge {x y z : QNode} (hx : 1 ≤ x.length) (hy : Cls x y) (hz : Cls x z)
    (hyz : y ≠ z) : CanMerge x y z ∨ CanMerge x z y := by
  unfold CanMerge
  have hd : ∀ v : QNode, v.dropLast.length = v.length - 1 := fun v => List.length_dropLast
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | hy | hy <;>
    rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | hz | hz
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hy1, hz1, hy2, Or.inl hz2⟩)))
  · by_cases h : z.length = 1
    · exact Or.inl (Or.inr (Or.inl ⟨hy1, h⟩))
    · have := hd x; rw [← hz2] at this
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hy1, by omega, hy2, Or.inr hz2.symm⟩)))
  · exact Or.inl (Or.inr (Or.inl ⟨hy1, hz⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hy1, hz.trans hy2.symm⟩)))
  · by_cases h : y.length = 1
    · exact Or.inr (Or.inr (Or.inl ⟨hz1, h⟩))
    · have := hd x; rw [← hy2] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz1, by omega, hz2, Or.inr hy2.symm⟩)))
  · exact absurd (hy2.trans hz2.symm) hyz
  · by_cases h : y.length = 1
    · exact Or.inl (Or.inl ⟨h, hz⟩)
    · have := hd x; rw [← hy2] at this
      exact Or.inl (Or.inr (Or.inl ⟨by omega, hz⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hz]; exact hy1, by rw [hz]; exact hy2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hz1, hy⟩))
  · by_cases h : z.length = 1
    · exact Or.inl (Or.inl ⟨hy, h⟩)
    · have := hd x; rw [← hz2] at this
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hy⟩))
  · exact Or.inl (Or.inl ⟨hy, hz⟩)
  · by_cases h : x.length = 1
    · exact Or.inl (Or.inl ⟨hy, by rw [hz]; exact h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hz]; omega, hy⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz1, hy.trans hz2.symm⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by rw [hy]; exact hz1, by rw [hy]; exact hz2⟩)))
  · by_cases h : x.length = 1
    · exact Or.inl (Or.inl ⟨by rw [hy]; exact h, hz⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨by rw [hy]; omega, hz⟩))
  · exact absurd (hy.trans hz.symm) hyz

theorem nnbr_cls (hI : NInv cl inds A S) {H : List RIA} {i₀ : Nat} {x y : QNode} {r : Role}
    (hx : x ∈ S.alive) (h : (S.toNG inds i₀).NNbr H x r y) :
    Cls x y ∨ (x.length = 1 ∧ 2 ≤ y.length ∧ y.dropLast ≠ x) := by
  have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
  rcases h with ⟨_, hy, ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩⟩ | ⟨r', hr', _⟩ | ⟨rfl, _⟩
  · refine Or.inl (Or.inl ⟨?_, by simp⟩)
    have : x.length ≠ 0 := by simpa using hxn
    simp; omega
  · have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
    refine Or.inl (Or.inr (Or.inl ⟨?_, by simp⟩))
    have : y.length ≠ 0 := by simpa using hyn
    simp; omega
  · obtain ⟨⟨_, hy, _⟩, hr⟩ := toNG_lat.1 hr'
    have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
    obtain ⟨hsh, htr⟩ := hI.latShape x hx y hy r' hr
    by_cases hy1 : y.length = 1
    · exact Or.inl (Or.inr (Or.inr (Or.inl hy1)))
    · have hx1 : x.length = 1 := hsh.resolve_right hy1
      have : y.length ≠ 0 := by simpa using hyn
      refine Or.inr ⟨hx1, by omega, fun h => htr (Or.inl ⟨by omega, h.symm⟩)⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))

/-- At a nominal with `≤n R.C`, no blockable lateral `R`-neighbour carries
`C` in a complete clash-free state. -/
theorem no_lat_C (hcomp : NComplete T cl S) (hnc : ¬ S.Clash T.rias) {x : QNode}
    (hx : x ∈ S.alive) (hxl : x.length = 1) {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role}
    {c : XC} (hp : s.atMostPart = some (n, r, c)) {t : QNode} (ht : S.Nbr T.rias x r t)
    (htl : 2 ≤ t.length) (htd : t.dropLast ≠ x) (hc : (⟨c, false⟩ : XS) ∈ S.label t) : False := by
  have hi : ¬ S.Ind x := NS.not_ind_of_not_blk (NS.not_blk_short (by omega))
  by_cases hsat : ∃ m, 1 ≤ m ∧ m ≤ n ∧ (⟨.atMost m r c, false⟩ : XS) ∈ S.label x ∧
      S.NReq T.rias x m r c
  · obtain ⟨m, _, _, hm, zs, hnd, hlen, hall, hneq⟩ := hsat
    have htz : t ∉ zs := fun h => by have := (hall t h).2.2; omega
    have hp' : (⟨.atMost m r c, false⟩ : XS).atMostPart = some (m, r, c) := by
      simp [XS.atMostPart]
    have hnd' : (t :: zs).Nodup := List.nodup_cons.2 ⟨htz, hnd⟩
    have hlen' : (t :: zs).length = m + 1 := by simp [hlen]
    have hall' : ∀ y ∈ t :: zs, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨ht, hc⟩
      · exact ⟨(hall y hy).1, (hall y hy).2.1⟩
    by_cases hpair : ∃ y ∈ t :: zs, ∃ z ∈ t :: zs, y ≠ z ∧ ¬ S.Neq y z
    · refine hcomp (nmerge_applicable hx hi hm hp' hnd' hlen' hall' hpair ?_)
      intro y hy z hz hyz hnq
      rcases List.mem_cons.1 hy with h1 | hy <;> rcases List.mem_cons.1 hz with h2 | hz
      · exact absurd (h1.trans h2.symm) hyz
      · exact Or.inl (Or.inr (Or.inl ⟨by rw [h1]; exact htl, (hall z hz).2.2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [h2]; exact htl, (hall y hy).2.2⟩))
      · exact absurd (hneq y hy z hz hyz) hnq
    · push Not at hpair
      exact hnc ⟨x, hx, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, hm, m, r, c, hp', t :: zs, hnd', hlen', hpair, hall'⟩)))))⟩
  · obtain ⟨g, hg⟩ := exists_fresh_nn S.created x (cl.idxOf s) n
    exact hcomp ⟨_, .nn g hx hxl hs hp ht htl htd hc hsat hg⟩

/-! ## The extraction -/

theorem toNG_ind {i₀ i : Nat} (hi : i ∈ inds) : (S.toNG inds i₀).ind i = S.ind i := by
  classical
  simp only [NS.toNG, if_pos hi]

theorem toNG_ind' {i₀ i : Nat} : (S.toNG inds i₀).ind i = S.ind i ∨
    (S.toNG inds i₀).ind i = S.ind i₀ := by
  classical
  simp only [NS.toNG]; split_ifs <;> simp

/-- **A complete clash-free SHOIQ + Self state is a finished nominal forest.** -/
theorem nfinal_of_complete (hI : NInv cl inds A S) (hcomp : NComplete T cl S)
    (hnc : ¬ S.Clash T.rias) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds) :
    NFinal T (S.toNG inds i₀) := by
  classical
  have nclash : ∀ x ∈ S.alive, _ := fun x hx => fun hcx => hnc ⟨x, hx, hcx⟩
  have ni : ∀ {x}, ¬ S.Blk x → ¬ S.Ind x := fun h => NS.not_ind_of_not_blk h
  refine
    { root_out := hI.nilA
      tree := hI.tree
      nom_unb := fun o _ hl => NS.not_blk_short (by omega)
      down := fun x k hb => NS.blk_prefix (List.prefix_append _ _) hb
      rep_node := ?_
      rep_self := ?_
      pairwise := ?_
      lat_symm := ?_
      lat_node := ?_
      lat_tree := ?_
      ind_node := ?_
      noW := fun x hx _ s hs => hnoW s (hI.labels x hx s hs)
      selfNeg := ?_
      nomPos := ?_
      nomNeg := ?_
      clash := ?_
      not := ?_
      and := ?_
      or := ?_
      rule := ?_
      domain := ?_
      all := ?_
      allTrans := ?_
      atLeast := ?_
      ex := ?_
      atMost := ?_
      nn := ?_ }
  · intro x k hxn hx hy
    show S.rep (x ++ [k]) ∈ S.alive ∧ ¬ S.Blk (S.rep (x ++ [k])) ∧ 2 ≤ (S.rep (x ++ [k])).length
    have hxa : x ∈ S.alive := hI.tree x k hy hxn
    by_cases hd : S.DBlk (x ++ [k])
    · have hb := NS.rep_spec hd
      unfold NS.BlockedBy at hb
      rw [List.dropLast_concat] at hb
      refine ⟨hI.alive_prefix hxa hb.1 ?_, fun h' => hx (NS.blk_prefix hb.1 h'), hb.2.1⟩
      intro h; have := hb.2.1; rw [h] at this; simp at this
    · have : S.rep (x ++ [k]) = x ++ [k] := by simp [NS.rep, hd]
      rw [this]
      refine ⟨hy, fun h' => hd ((NS.blk_child hx).1 h'), ?_⟩
      have : x.length ≠ 0 := by simpa using hxn
      simp; omega
  · intro y hy
    show S.rep y = y
    have : ¬ S.DBlk y := fun h' => hy ⟨y, List.prefix_refl _, h'⟩
    simp [NS.rep, this]
  · intro x k hx _ hb
    have hbb := NS.rep_spec ((NS.blk_child hx).1 hb)
    unfold NS.BlockedBy at hbb
    rw [List.dropLast_concat] at hbb
    exact ⟨hbb.2.2.1, hbb.2.2.2.1, hbb.2.2.2.2, by have := hbb.1.length_le; have := hbb.2.1; omega⟩
  · intro x y r hr
    obtain ⟨⟨hx, hy, hbx, hby⟩, hr⟩ := toNG_lat.1 hr
    exact toNG_lat.2 ⟨⟨hy, hx, hby, hbx⟩, hI.latSym x y r hr⟩
  · intro x y r hr
    obtain ⟨⟨hx, hy, hbx, hby⟩, hr⟩ := toNG_lat.1 hr
    exact ⟨hx, hy, hbx, hby, (hI.latShape x hx y hy r hr).1⟩
  · intro x y r hr heq
    obtain ⟨⟨hx, hy, _, _⟩, hr⟩ := toNG_lat.1 hr
    have htr := (hI.latShape x hx y hy r hr).2
    by_cases hl : 2 ≤ x.length
    · exact htr (Or.inr ⟨hl, heq⟩)
    · have : x.dropLast = [] := by
        rw [← List.length_eq_zero_iff, List.length_dropLast]; omega
      rw [heq, this] at hy; exact hI.nilA hy
  · intro i
    rcases toNG_ind' (S := S) (inds := inds) (i₀ := i₀) (i := i) with h | h
    · rw [h]
      by_cases hi : i ∈ inds
      · exact ⟨(hI.indA i hi).1, (hI.indA i hi).2.1⟩
      · have : (S.toNG inds i₀).ind i = S.ind i₀ := by simp [NS.toNG, hi]
        rw [← h, this]; exact ⟨(hI.indA i₀ hi₀).1, (hI.indA i₀ hi₀).2.1⟩
    · rw [h]; exact ⟨(hI.indA i₀ hi₀).1, (hI.indA i₀ hi₀).2.1⟩
  · intro x hx _ r hs
    exact ⟨hselfS r (hI.labels x hx _ hs), fun hn => nclash x hx
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hs, toNG_nnbr hx hn⟩))))))⟩
  · intro x hx hb i hs
    have hi := hnom i false (hI.labels x hx _ hs)
    rw [toNG_ind hi]
    by_contra hne
    exact hcomp ⟨_, .nom hx (ni hb) hs (hI.indA i hi).1 hne⟩
  · intro x hx _ i hs heq
    have hi := hnom i true (hI.labels x hx _ hs)
    rw [toNG_ind hi] at heq
    have h2 := (hI.indA i hi).2.2
    rw [← heq] at h2
    exact nclash x hx (Or.inl ⟨_, h2, hs⟩)
  · intro x hx _
    refine ⟨fun c hc => nclash x hx (Or.inl ⟨c, hc⟩), fun hc => nclash x hx (Or.inr (Or.inl hc)),
      fun hc => nclash x hx (Or.inr (Or.inr (Or.inl hc))),
      fun r c hc => nclash x hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, c, hc⟩))))⟩
  · intro x hx hb s hs p hp
    by_contra hn; exact hcomp ⟨_, .not hx (ni hb) hs hp hn⟩
  · intro x hx hb s hs p q hp
    constructor
    · by_contra hn; exact hcomp ⟨_, .and hx (ni hb) hs hp hn⟩
    · by_contra hn; exact hcomp ⟨_, .and₂ hx (ni hb) hs hp hn⟩
  · intro x hx hb s hs p q hp
    by_contra hn; push Not at hn
    exact hcomp ⟨_, .or hx (ni hb) hs hp hn.1 hn.2⟩
  · intro x hx hb ρ hρ _ ht
    by_contra hn; exact hcomp ⟨_, .rule hx (ni hb) hρ ht hn⟩
  · intro x hx hb δ hδ y hn'
    by_contra hn; exact hcomp ⟨_, .domain hx (ni hb) hδ (toNG_nnbr hx hn') hn⟩
  · intro x hx hb s hs r f hf y hn'
    by_contra hn; exact hcomp ⟨_, .all hx (ni hb) hs hf (toNG_nnbr hx hn') hn⟩
  · intro x hx hb s hs Q f hf R htr hsub y hn'
    by_contra hn; exact hcomp ⟨_, .allTrans hx (ni hb) hs hf htr hsub (toNG_nnbr hx hn') hn⟩
  · intro x hx hb s hs n r f hp
    obtain ⟨zs, hnd, hlen, hall, _⟩ := nreq_of_complete hcomp hx hb hs (XS.genPart_atLeast hp)
    exact ⟨zs, hnd, hlen, fun z hz => ⟨rnbr_to_nnbr hI hb (hall z hz).1, (hall z hz).2⟩⟩
  · intro x hx hb s hs r f hf
    obtain ⟨zs, _, hlen, hall, _⟩ := nreq_of_complete hcomp hx hb hs (XS.genPart_ex hf)
    match zs, hlen with
    | [z], _ => exact ⟨z, rnbr_to_nnbr hI hb (hall z (by simp)).1, (hall z (by simp)).2⟩
  · intro x hx hb s hs n r c hp
    refine ⟨hsimple s (hI.labels x hx s hs) n r c hp, ?_⟩
    intro ys hnd hall
    by_contra hlen; push Not at hlen
    have hpos : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y := by
      intro y hy
      have hn' := toNG_nnbr hx (hall y hy).1
      refine ⟨hn', ?_⟩
      by_contra hn
      exact hcomp ⟨_, .choose hx (ni hb) hs hp hn' hn (hall y hy).2⟩
    have hcls : ∀ y ∈ ys, Cls x y := by
      intro y hy
      rcases nnbr_cls hI hx (hall y hy).1 with h | ⟨h1, h2, h3⟩
      · exact h
      · exact (no_lat_C hcomp hnc hx h1 hs hp (hpos y hy).1 h2 h3 (hpos y hy).2).elim
    set ys' := ys.take (n + 1)
    have hnd' : ys'.Nodup := hnd.sublist (List.take_sublist _ _)
    have hlen' : ys'.length = n + 1 := by simp [ys']; omega
    have hsub : ∀ y ∈ ys', y ∈ ys := fun y hy => List.mem_of_mem_take hy
    have hx1 : 1 ≤ x.length := by
      have : x ≠ [] := fun h => hI.nilA (h ▸ hx)
      have : x.length ≠ 0 := by simpa using this
      omega
    by_cases hpair : ∃ y ∈ ys', ∃ z ∈ ys', y ≠ z ∧ ¬ S.Neq y z
    · exact hcomp (nmerge_applicable hx (ni hb) hs hp hnd' hlen' (fun y hy => hpos y (hsub y hy))
        hpair (fun y hy z hz hyz _ => pair_merge hx1 (hcls y (hsub y hy)) (hcls z (hsub z hz)) hyz))
    · push Not at hpair
      exact nclash x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨s, hs, n, r, c, hp, ys', hnd', hlen', hpair, fun y hy => hpos y (hsub y hy)⟩))))))
  · intro o ho hol s hs n r c hp t htl r' hr' hsub
    obtain ⟨⟨_, ht, _, _⟩, hr⟩ := toNG_lat.1 hr'
    have hn' : S.Nbr T.rias o r t := ⟨ho, ht, Or.inr (Or.inr (Or.inl ⟨r', hr, hsub⟩))⟩
    have htd : t.dropLast ≠ o := fun h =>
      (hI.latShape o ho t ht r' hr).2 (Or.inl ⟨htl, h.symm⟩)
    by_contra hn
    have hc : (⟨c, false⟩ : XS) ∈ S.label t := by
      by_contra hc
      exact hcomp ⟨_, .choose ho (ni (NS.not_blk_short (by omega))) hs hp hn' hc hn⟩
    exact no_lat_C hcomp hnc ho hol hs hp hn' htl htd hc

/-- **A complete clash-free SHOIQ + Self state has a model of TBox and
ABox**, in which every unblocked node's label holds. -/
theorem nmodel_of_complete {O : XTBox} (hI : NInv cl inds A S) (hcomp : NComplete T cl S)
    (hnc : ¬ S.Clash T.rias) {i₀ : Nat} (hi₀ : i₀ ∈ inds)
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds) (hch : T.chains = [])
    (hpos : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hAt : ∀ p ∈ A.types, p.1 ∈ inds) (hAr : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hAd : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∀ x ∈ S.alive, ¬ S.Blk x → ∃ d : D, (∀ s ∈ S.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ S.label x := by
  have hG := nfinal_of_complete hI hcomp hnc hi₀ hnoW hselfS hsimple hnom
  refine nmodel_of_final hG hch hpos ?_ ?_ ?_
  · intro p hp
    rw [toNG_ind (hAt p hp)]; exact hI.types p hp (hAt p hp)
  · intro p hp
    rw [toNG_ind (hAr p hp).1, toNG_ind (hAr p hp).2]
    have h1 := hI.indA _ (hAr p hp).1
    have h2 := hI.indA _ (hAr p hp).2
    exact toNG_lat.2 ⟨⟨h1.1, h2.1, NS.not_blk_short (by omega), NS.not_blk_short (by omega)⟩,
      hI.roles p hp (hAr p hp).1 (hAr p hp).2⟩
  · intro p hp heq
    rw [toNG_ind (hAd p hp).1, toNG_ind (hAd p hp).2] at heq
    have h := hI.diff p hp (hAd p hp).1 (hAd p hp).2
    rw [heq] at h
    exact hnc ⟨_, (hI.indA _ (hAd p hp).2).1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩

end ContextCalculus.KoncludeHT
