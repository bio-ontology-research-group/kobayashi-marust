import ContextCalculus.KoncludeHT.KPortN
import ContextCalculus.KoncludeHT.NOModel
import ContextCalculus.KoncludeHT.NRExact

/-!
# Exactness of the port search with nominals

A final clash-free state of the port search `KPStepN B` (with the search
invariant `NInv`) is a finished graph with Konclude's optimized blocking
(`kportN_nofinal : NOFinal …`), so it has a model (`nomodel_of_final`).
The blocking `B` (anywhere blockers allowed) must be *valid* (`NBValid`, the
nominal analogue of `KAny.BValid`):

* `B` blocks only nodes of length at least 3 (nominal nodes and their
  children are never blocked);
* a directly blocked node with an unblocked parent has a good blocker: an
  alive, unblocked node of length at least 2 that passes `KTestN`, and that
  is not the node's own parent unless the a-path holds (a c-path blocker is
  folded onto, and the fold onto the parent is a loop, which `¬∃R.Self`
  forbids; see `NOModel.lean`).

With the termination of `KPStepN` (`kportN_acc_init`, from `NBAnc`) this
gives exact SHOIQ + Self consistency against OWL (`owl_kportN_exact`), exact
subsumption with respect to TBox and ABox (`owl_kportN_subsumption`) and
classification (`owl_kportN_classify`).  Witness: `nkBV`, ancestor blocking
by Konclude's test without c-path blocking by the parent, meets both
conditions (`nkBV_anc`, `nkBV_valid`).
-/

namespace ContextCalculus.KoncludeHT

open NS

noncomputable section

open Classical

variable {B : NS → QNode → Prop} {T : XTerm} {cl : List XS} {inds : List Nat} {A : XABox}
  {S : NS}

/-- A good blocker of `y`. -/
def GoodN (B : NS → QNode → Prop) (T : XTerm) (S : NS) (y w : QNode) : Prop :=
  w ∈ S.alive ∧ ¬ NBBlk B S w ∧ 2 ≤ w.length ∧ S.KTestN T y w ∧
    (w ≠ y.dropLast ∨ (S.KN3a T y w ∧ S.KN4 T y w))

/-- Valid blockers for states with the invariant. -/
def NBValid (B : NS → QNode → Prop) (T : XTerm) (cl : List XS) (inds : List Nat) (A : XABox) :
    Prop :=
  (∀ S y, B S y → 3 ≤ y.length) ∧
  ∀ S, NInv cl inds A S → ∀ y ∈ S.alive, B S y → ¬ NBBlk B S y.dropLast → ∃ w, GoodN B T S y w

/-- The chosen blocker. -/
def repBN (B : NS → QNode → Prop) (T : XTerm) (S : NS) (y : QNode) : QNode :=
  if h : B S y ∧ ∃ w, GoodN B T S y w then Classical.choose h.2 else y

theorem repBN_spec {y : QNode} (h : B S y ∧ ∃ w, GoodN B T S y w) :
    GoodN B T S y (repBN B T S y) := by
  have : repBN B T S y = Classical.choose h.2 := by simp [repBN, h]
  rw [this]; exact Classical.choose_spec h.2

theorem repBN_self {y : QNode} (h : ¬ B S y) : repBN B T S y = y := by simp [repBN, h]

/-- The directly blocked nodes whose blocker passes only the c-path. -/
def cbN (B : NS → QNode → Prop) (T : XTerm) (S : NS) (y : QNode) : Prop :=
  y ∈ S.alive ∧ B S y ∧ ¬ NBBlk B S y.dropLast ∧
    ¬ (S.KN3a T y (repBN B T S y) ∧ S.KN4 T y (repBN B T S y))

/-- The graph of a port state. -/
def NS.toNGB (S : NS) (B : NS → QNode → Prop) (T : XTerm) (inds : List Nat) (i₀ : Nat) : NGraph :=
  { nodes := S.alive
    label := S.label
    erole := S.erole
    blk := NBBlk B S
    rep := repBN B T S
    lat := fun u v => if u ∈ S.alive ∧ v ∈ S.alive ∧ ¬ NBBlk B S u ∧ ¬ NBBlk B S v then S.lat u v
      else ∅
    ind := fun i => if i ∈ inds then S.ind i else S.ind i₀ }

variable {i₀ : Nat}

theorem toNGB_lat {u v : QNode} {r : Role} :
    r ∈ (S.toNGB B T inds i₀).lat u v ↔
      (u ∈ S.alive ∧ v ∈ S.alive ∧ ¬ NBBlk B S u ∧ ¬ NBBlk B S v) ∧ r ∈ S.lat u v := by
  simp only [NS.toNGB]
  split_ifs with h
  · exact ⟨fun hr => ⟨h, hr⟩, fun hr => hr.2⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hr => h hr.1

theorem toNGB_nnbr {H : List RIA} {x y : QNode} {r : Role} (hx : x ∈ S.alive)
    (h : (S.toNGB B T inds i₀).NNbr H x r y) : S.Nbr H x r y := by
  rcases h with ⟨_, hy, h⟩ | ⟨r', hr', hsub⟩ | ⟨rfl, hl⟩
  · exact ⟨hx, hy, by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩
  · obtain ⟨⟨_, hy, _⟩, hr⟩ := toNGB_lat.1 hr'
    exact ⟨hx, hy, Or.inr (Or.inr (Or.inl ⟨r', hr, hsub⟩))⟩
  · exact ⟨hx, hx, Or.inr (Or.inr (Or.inr ⟨rfl, hl⟩))⟩

theorem toNGB_onbr {H : List RIA} {x y : QNode} {r : Role} (hx : x ∈ S.alive)
    (h : (S.toNGB B T inds i₀).ONbr H x r y) : S.ONbr H x r y := ⟨toNGB_nnbr hx h.1, h.2⟩

theorem toNGB_nbr {H : List RIA} {x y : QNode} {r : Role}
    (h : (S.toNGB B T inds i₀).Nbr H x r y) : S.Nbr H x r y := by
  obtain ⟨hx, hy, h⟩ := h
  exact ⟨hx, hy, by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩

theorem nbblk_short (hV : NBValid B T cl inds A) {x : QNode} (hx : x.length ≤ 2) :
    ¬ NBBlk B S x := by
  rintro ⟨z, hz, hd⟩
  have := hV.1 S z hd; have := hz.length_le; omega

theorem nbblk_child' {x : QNode} {k : Nat} (hx : ¬ NBBlk B S x) :
    NBBlk B S (x ++ [k]) ↔ B S (x ++ [k]) := by
  constructor
  · rintro ⟨z, hz, hd⟩
    rcases (List.prefix_concat_iff).1 hz with h | h
    · subst h; exact hd
    · exact absurd ⟨z, h, hd⟩ hx
  · intro h; exact ⟨_, List.prefix_refl _, h⟩

theorem not_nbind_of {x : QNode} (h : ¬ NBBlk B S x) : ¬ NBInd B S x :=
  fun ⟨z, hz, _, hd⟩ => h ⟨z, hz, hd⟩

/-- A neighbour in the state is a neighbour in the graph, unless it is a
blocked lateral one. -/
theorem snbr_nnbr {H : List RIA} {x z : QNode} {r : Role} (hb : ¬ NBBlk B S x)
    (h : S.Nbr H x r z) (hlat : ∀ r' ∈ S.lat x z, ¬ NBBlk B S z) :
    (S.toNGB B T inds i₀).NNbr H x r z := by
  obtain ⟨hx, hz, h⟩ := h
  rcases h with h | h | ⟨r', hr', hsub⟩ | ⟨rfl, hl⟩
  · exact Or.inl ⟨hx, hz, Or.inl h⟩
  · exact Or.inl ⟨hx, hz, Or.inr h⟩
  · exact Or.inr (Or.inl ⟨r', toNGB_lat.2 ⟨⟨hx, hz, hb, hlat r' hr'⟩, hr'⟩, hsub⟩)
  · exact Or.inr (Or.inr ⟨rfl, hl⟩)

/-- Lateral neighbours of a blockable node are nominal nodes. -/
theorem lat_unb (hV : NBValid B T cl inds A) (hI : NInv cl inds A S) {x z : QNode}
    (hx : x ∈ S.alive) (hz : z ∈ S.alive) (hx2 : 2 ≤ x.length) :
    ∀ r' ∈ S.lat x z, ¬ NBBlk B S z := by
  intro r' hr'
  apply nbblk_short hV
  rcases (hI.latShape x hx z hz r' hr').1 with h | h <;> omega

theorem rnbrB (hV : NBValid B T cl inds A) (hI : NInv cl inds A S) {H : List RIA} {x z : QNode}
    {r : Role} (hb : ¬ NBBlk B S x) (h : S.RNbr H x r z) : (S.toNGB B T inds i₀).NNbr H x r z := by
  obtain ⟨hn, hc⟩ := h
  refine snbr_nnbr hb hn fun r' hr' => ?_
  apply nbblk_short hV
  obtain ⟨hx, hz, -⟩ := hn
  rcases (hI.latShape x hx z hz r' hr') with ⟨h1 | h1, htr⟩
  · rcases hc h1 with h2 | h2
    · omega
    · exfalso; apply htr; left
      have := congrArg List.length h2; rw [List.length_dropLast] at this
      exact ⟨by omega, h2.symm⟩
  · omega

/-- The S-level classification of neighbours (as `nnbr_cls`). -/
theorem snbr_cls (hI : NInv cl inds A S) {H : List RIA} {x y : QNode} {r : Role}
    (hx : x ∈ S.alive) (h : S.Nbr H x r y) :
    Cls x y ∨ (x.length = 1 ∧ 2 ≤ y.length ∧ y.dropLast ≠ x) := by
  have hxn : x ≠ [] := fun h => hI.nilA (h ▸ hx)
  obtain ⟨-, hy, h⟩ := h
  rcases h with ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩ | ⟨r', hr', _⟩ | ⟨rfl, _⟩
  · refine Or.inl (Or.inl ⟨?_, by simp⟩)
    have : x.length ≠ 0 := by simpa using hxn
    simp; omega
  · have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
    refine Or.inl (Or.inr (Or.inl ⟨?_, by simp⟩))
    have : y.length ≠ 0 := by simpa using hyn
    simp; omega
  · have hyn : y ≠ [] := fun h => hI.nilA (h ▸ hy)
    obtain ⟨hsh, htr⟩ := hI.latShape x hx y hy r' hr'
    by_cases hy1 : y.length = 1
    · exact Or.inl (Or.inr (Or.inr (Or.inl hy1)))
    · have hx1 : x.length = 1 := hsh.resolve_right hy1
      have : y.length ≠ 0 := by simpa using hyn
      refine Or.inr ⟨hx1, by omega, fun h => htr (Or.inl ⟨by omega, h.symm⟩)⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))

theorem ni_ng {x y : QNode} {sd : XS} {n : Nat} {r : Role} {c : XC}
    (hl : x.length = 1) (hs : sd ∈ S.label x) (hp : sd.atMostPart = some (n, r, c))
    (hnb : S.Nbr T.rias x r y) (hy2 : 2 ≤ y.length) (hyx : y.dropLast ≠ x)
    (hc : (⟨c, false⟩ : XS) ∈ S.label y) : ∃ Gs, NGStep T cl S x Gs := by
  obtain ⟨i, hi⟩ := exists_fresh_niPos S.created x (cl.idxOf sd)
  refine ⟨_, NGStep.ni (ms := (S.alive.filter fun z => S.NIW T.rias x r c z ∧ ¬ S.Neq y z).toList)
    (ws := (S.alive.filter fun z => S.NIW T.rias x r c z).toList) hl hs hp hnb hy2 hyx hc
    ?_ ?_ hi⟩
  · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1.1.2.1, h⟩⟩
  · intro z; simp only [Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

/-- The `≤` merge of the port applies to `n + 1` candidates of the merge
classes that are not pairwise unequal. -/
theorem ng_merge {x : QNode} (hx1 : 1 ≤ x.length) {s : XS} (hs : s ∈ S.label x) {n : Nat}
    {r : Role} {c : XC} (hp : s.atMostPart = some (n, r, c)) {ys : List QNode} (hnd : ys.Nodup)
    (hl : ys.length = n + 1) (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)
    (hcls : ∀ y ∈ ys, Cls x y) (hex : ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) :
    ∃ Gs, NGStep T cl S x Gs := by
  have hlat : x.length = 1 → ∀ y ∈ ys, 2 ≤ y.length → y.dropLast = x := by
    intro h1 y hy h2
    rcases hcls y hy with ⟨_, h⟩ | ⟨h, _⟩ | h | h
    · exact h
    · omega
    · omega
    · rw [h] at h2; omega
  have hcov : ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → CanMerge x y z ∨ CanMerge x z y :=
    fun y hy z hz hyz => pair_merge hx1 (hcls y hy) (hcls z hz) hyz
  let P : QNode × QNode → Prop := fun q => q.1 ≠ q.2 ∧ ¬ S.Neq q.1 q.2 ∧ CanMerge x q.1 q.2 ∧
    (q.1.length = 1 → nlvl q.2 ≤ nlvl q.1)
  let L := (ys.flatMap fun y => ys.map fun z => (y, z)).filter fun q => Decidable.decide (P q)
  have hL : ∀ y z, (y, z) ∈ L ↔ y ∈ ys ∧ z ∈ ys ∧ P (y, z) := by
    intro y z
    simp only [L, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, ha, b, hb, he⟩, hP⟩
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨ha, hb, hP⟩
    · rintro ⟨ha, hb, hP⟩; exact ⟨⟨y, ha, z, hb, rfl⟩, hP⟩
  have hmemG : ∀ y z, y ∈ ys → z ∈ ys → P (y, z) →
      S.merge y z ∈ L.map fun q => S.merge q.1 q.2 :=
    fun y z hy hz hP => List.mem_map.2 ⟨(y, z), (hL y z).2 ⟨hy, hz, hP⟩, rfl⟩
  refine ⟨L.map fun q => S.merge q.1 q.2, .merge hs hp hnd hl hall hlat hex ?_ ?_⟩
  · intro y hy z hz hyz hn
    have hzy : z ≠ y := fun h => hyz h.symm
    have hnz : ¬ S.Neq z y := fun h' => hn (h'.elim Or.inr Or.inl)
    rcases hcov y hy z hz hyz with hcm | hcm
    · by_cases hy1 : y.length = 1
      · have hz1 := canMerge_nom hcm hy1
        rcases le_total (nlvl z) (nlvl y) with hle | hle
        · exact Or.inl ⟨hcm, fun _ => hle, hmemG y z hy hz ⟨hyz, hn, hcm, fun _ => hle⟩⟩
        · have hcm' : CanMerge x z y := Or.inl ⟨hz1, hy1⟩
          exact Or.inr ⟨hcm', fun _ => hle, hmemG z y hz hy ⟨hzy, hnz, hcm', fun _ => hle⟩⟩
      · exact Or.inl ⟨hcm, fun h => absurd h hy1,
          hmemG y z hy hz ⟨hyz, hn, hcm, fun h => absurd h hy1⟩⟩
    · by_cases hz1 : z.length = 1
      · have hy1 := canMerge_nom hcm hz1
        rcases le_total (nlvl y) (nlvl z) with hle | hle
        · exact Or.inr ⟨hcm, fun _ => hle, hmemG z y hz hy ⟨hzy, hnz, hcm, fun _ => hle⟩⟩
        · have hcm' : CanMerge x y z := Or.inl ⟨hy1, hz1⟩
          exact Or.inl ⟨hcm', fun _ => hle, hmemG y z hy hz ⟨hyz, hn, hcm', fun _ => hle⟩⟩
      · exact Or.inr ⟨hcm, fun h => absurd h hz1,
          hmemG z y hz hy ⟨hzy, hnz, hcm, fun h => absurd h hz1⟩⟩
  · intro S' hS'
    obtain ⟨⟨y, z⟩, hq, rfl⟩ := List.mem_map.1 hS'
    obtain ⟨hy, hz, hyz, hn, hcm, hdir⟩ := (hL y z).1 hq
    exact ⟨y, hy, z, hz, hyz, hn, hcm, hdir, rfl⟩

/-- Where no non-generating rule applies, `n + 1` neighbours with `C` under
`≤ n R.C` are pairwise unequal. -/
theorem merge_sat (hI : NInv cl inds A S) {x : QNode} (hfin : ¬ ∃ Gs, NGStep T cl S x Gs)
    (hx : x ∈ S.alive) {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role} {c : XC}
    (hp : s.atMostPart = some (n, r, c)) {ys : List QNode} (hnd : ys.Nodup)
    (hl : ys.length = n + 1) (hall : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) :
    ∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → S.Neq y z := by
  by_contra hne
  push Not at hne
  have hx1 : 1 ≤ x.length := by
    have : x ≠ [] := fun h => hI.nilA (h ▸ hx)
    have : x.length ≠ 0 := by simpa using this
    omega
  have hcls : ∀ y ∈ ys, Cls x y := by
    intro y hy
    rcases snbr_cls hI hx (hall y hy).1 with h | ⟨h1, h2, h3⟩
    · exact h
    · exact (hfin (ni_ng h1 hs hp (hall y hy).1 h2 h3 (hall y hy).2)).elim
  exact hfin (ng_merge hx1 hs hp hnd hl hall hcls hne)

theorem quiet_of_fin (hI : NInv cl inds A S) {v : QNode} (hfin : ¬ ∃ Gs, NGStep T cl S v Gs)
    (hv : v ∈ S.alive) (hgen : ¬ NGenApp B T S v) : QuietN B T S v := by
  refine ⟨?_, ?_, ?_, ?_, hgen⟩
  · intro s hs R f hf u hu
    by_contra hn; exact hfin ⟨_, .all hs hf hu hn⟩
  · intro s hs Q f hf R htr hsub u hu
    by_contra hn; exact hfin ⟨_, .allTrans hs hf htr hsub hu hn⟩
  · intro s hs n R c hp u hu
    by_contra hn; push Not at hn
    exact hfin ⟨_, .choose hs hp hu hn.1 hn.2⟩
  · intro s hs n R c hp ys hnd hl hall
    exact merge_sat hI hfin hv hs hp hnd hl hall

theorem labfin (hfin : ¬ ∃ Gs, KPStepN B T cl S Gs) {x : QNode} (hx : x ∈ S.alive)
    (hb : ¬ NBInd B S x) : ¬ ∃ Gs, NGStep T cl S x Gs :=
  fun ⟨Gs, h⟩ => hfin ⟨Gs, .lab hx hb h⟩

/-- At a final state, generating descriptors of unblocked nodes have their
witnesses (the shallowest node with a pending generating rule could
generate: its ancestors are quiet). -/
theorem req_final (hI : NInv cl inds A S) (hnc : ¬ S.Clash T.rias)
    (hfin : ¬ ∃ Gs, KPStepN B T cl S Gs) {x : QNode} (hx : x ∈ S.alive) (hb : ¬ NBBlk B S x)
    {s : XS} (hs : s ∈ S.label x) {n : Nat} {r : Role} {f : XS} (hp : s.genPart = some (n, r, f)) :
    S.Req T.rias x n r f := by
  by_contra hreq
  have hex : ∃ m, ∃ v, NGenApp B T S v ∧ v.length = m :=
    ⟨_, x, ⟨hx, hb, s, hs, n, r, f, hp, hreq⟩, rfl⟩
  obtain ⟨v, ⟨hva, hkb, s', hs', n', r', f', hp', hreq'⟩, hvl⟩ := Nat.find_spec hex
  obtain ⟨g, hg⟩ := exists_fresh_gen S.created v (cl.idxOf s') n'
  refine hfin ⟨_, KPStepN.gen g hnc ?_ hva hkb hs' hp' hreq' (fun w hw => hg w hw)⟩
  intro u hu hne hu0
  have hua : u ∈ S.alive := hI.alive_prefix hva hu hu0
  have hub : ¬ NBBlk B S u := fun h => hkb (nbblk_prefix hu h)
  refine quiet_of_fin hI (labfin hfin hua (not_nbind_of hub)) hua ?_
  intro hg'
  have hlt : u.length < v.length := by
    rcases Nat.lt_or_ge u.length v.length with h | h
    · exact h
    · exact absurd (hu.eq_of_length (le_antisymm hu.length_le h)) hne
  have := Nat.find_min' hex ⟨u, hg', rfl⟩
  omega

/-- **A final clash-free state of the port search with valid blockers is a
finished graph with Konclude's optimized blocking.** -/
theorem kportN_nofinal (hV : NBValid B T cl inds A) (hI : NInv cl inds A S)
    (hnc : ¬ S.Clash T.rias) (hfin : ¬ ∃ Gs, KPStepN B T cl S Gs) (hi₀ : i₀ ∈ inds)
    (hnoW : ∀ s ∈ cl, s.NoW) (hselfS : ∀ r, (⟨.self r, true⟩ : XS) ∈ cl → Simple T r)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    (hnom : ∀ i b, (⟨.nom i, b⟩ : XS) ∈ cl → i ∈ inds) :
    NOFinal T (S.toNGB B T inds i₀) (cbN B T S) := by
  have nclash : ∀ x ∈ S.alive, _ := fun x hx => fun hcx => hnc ⟨x, hx, hcx⟩
  have act : ∀ {x}, x ∈ S.alive → ¬ NBBlk B S x → ¬ ∃ Gs, NGStep T cl S x Gs :=
    fun hx hb => labfin hfin hx (not_nbind_of hb)
  have dbB : ∀ {x k}, (S.toNGB B T inds i₀).DB x k → B S (x ++ [k]) :=
    fun h => (nbblk_child' h.1).1 h.2.2
  have dbG : ∀ {x k}, (S.toNGB B T inds i₀).DB x k →
      GoodN B T S (x ++ [k]) (repBN B T S (x ++ [k])) := by
    intro x k h
    have hd := dbB h
    have hdl : (x ++ [k]).dropLast = x := List.dropLast_concat
    exact repBN_spec ⟨hd, hV.2 S hI _ h.2.1 hd (by rw [hdl]; exact h.1)⟩
  have dbcb : ∀ {x k}, (S.toNGB B T inds i₀).DB x k → (cbN B T S (x ++ [k]) ↔
      ¬ (S.KN3a T (x ++ [k]) (repBN B T S (x ++ [k])) ∧ S.KN4 T (x ++ [k]) (repBN B T S (x ++ [k])))) := by
    intro x k h
    have hdl : (x ++ [k]).dropLast = x := List.dropLast_concat
    exact ⟨fun hc => hc.2.2.2, fun hc => ⟨h.2.1, dbB h, by rw [hdl]; exact h.1, hc⟩⟩
  have cpath : ∀ {x k}, (S.toNGB B T inds i₀).DB x k → cbN B T S (x ++ [k]) →
      S.KN3c T (x ++ [k]) (repBN B T S (x ++ [k])) ∧ S.KN5 T (x ++ [k]) := by
    intro x k h hc
    rcases (dbG h).2.2.2.1.2.2 with h' | h'
    · exact h'
    · exact absurd h' ((dbcb h).1 hc)
  have apath : ∀ {x k}, (S.toNGB B T inds i₀).DB x k → ¬ cbN B T S (x ++ [k]) →
      S.KN3a T (x ++ [k]) (repBN B T S (x ++ [k])) ∧ S.KN4 T (x ++ [k]) (repBN B T S (x ++ [k])) :=
    fun h hc => by_contra fun h' => hc ((dbcb h).2 h')
  refine
    { root_out := hI.nilA
      tree := hI.tree
      nom_unb := fun o _ hl => nbblk_short hV (by omega)
      down := fun x k h => nbblk_prefix (List.prefix_append _ _) h
      rep_node := ?_
      rep_self := fun y hy => repBN_self (fun h => hy ⟨y, List.prefix_refl _, h⟩)
      db_par := ?_
      cb_blk := fun y h => ⟨y, List.prefix_refl _, h.2.1⟩
      cb_par := ?_
      sub := fun x k h => (dbG h).2.2.2.1.1
      b2 := ?_
      b3c := ?_
      b5 := ?_
      b3a := ?_
      b4 := ?_
      dclash := fun x k h c hc => nclash _ h.2.1 (Or.inl ⟨c, hc⟩)
      ddomain := ?_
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
    show repBN B T S (x ++ [k]) ∈ S.alive ∧ ¬ NBBlk B S (repBN B T S (x ++ [k])) ∧
      2 ≤ (repBN B T S (x ++ [k])).length
    by_cases hd : B S (x ++ [k])
    · have hg := dbG (x := x) (k := k) ⟨hx, hy, (nbblk_child' hx).2 hd⟩
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    · rw [repBN_self hd]
      refine ⟨hy, fun h' => hd ((nbblk_child' hx).1 h'), ?_⟩
      have : x.length ≠ 0 := by simpa using hxn
      simp; omega
  · intro x k h; have := hV.1 S _ (dbB h); simp at this; omega
  · rintro y ⟨hy, hd, hpar, hna⟩
    have hg := repBN_spec (T := T) ⟨hd, hV.2 S hI y hy hd hpar⟩
    rcases hg.2.2.2.2 with h | h
    · exact h
    · exact absurd h hna
  · intro x k h s hs R f hf r' hr'
    have := (dbG h).2.2.2.1.2.1 s hs R f hf r' hr'
    simpa only [List.dropLast_concat] using this
  · intro x k h hc s hs n R c hp r' hr' hsub
    have := (cpath h hc).1 s hs n R c hp r' hr' hsub
    simpa only [List.dropLast_concat] using this
  · intro x k h hc s hs n R f hg hn hnb
    have h5 := (cpath h hc).2
    unfold NS.KN5 at h5
    simp only [List.dropLast_concat] at h5
    exact h5 s hs n R f hg hn (toNGB_nbr hnb)
  · intro x k h hc s hs n R c hp r' hr' hsub
    rcases (apath h hc).1 s hs n R c hp r' hr' hsub with h1 | h1
    · left; simpa only [List.dropLast_concat] using h1
    · right; intro ys hnd hall
      exact h1 ys hnd (fun z hz => ⟨toNGB_onbr (dbG h).1 (hall z hz).1, (hall z hz).2⟩)
  · intro x k h hc s hs n R f hg
    rcases (apath h hc).2 s hs n R f hg with ⟨r', h1, h2, h3⟩ | ⟨zs, h1, h2, h3⟩
    · left; exact ⟨r', h1, h2, by simpa only [List.dropLast_concat] using h3⟩
    · right
      have hg' := dbG h
      refine ⟨zs, h1, h2, fun z hz => ⟨⟨snbr_nnbr hg'.2.1 (h3 z hz).1.1
        (lat_unb hV hI hg'.1 (h3 z hz).1.1.2.1 hg'.2.2.1), (h3 z hz).1.2⟩, (h3 z hz).2⟩⟩
  · intro x k h δ hδ hnb
    have hb : ¬ NBInd B S (x ++ [k]) := by
      rintro ⟨z, hz, hne, hd⟩
      rcases (List.prefix_concat_iff).1 hz with h' | h'
      · exact hne h'
      · exact h.1 ⟨z, h', hd⟩
    by_contra hn
    exact labfin hfin h.2.1 hb ⟨_, .domain hδ (toNGB_nbr hnb) hn⟩
  · intro x y r hr
    obtain ⟨⟨hx, hy, hbx, hby⟩, hr⟩ := toNGB_lat.1 hr
    exact toNGB_lat.2 ⟨⟨hy, hx, hby, hbx⟩, hI.latSym x y r hr⟩
  · intro x y r hr
    obtain ⟨⟨hx, hy, hbx, hby⟩, hr⟩ := toNGB_lat.1 hr
    exact ⟨hx, hy, hbx, hby, (hI.latShape x hx y hy r hr).1⟩
  · intro x y r hr heq
    obtain ⟨⟨hx, hy, _, _⟩, hr⟩ := toNGB_lat.1 hr
    have htr := (hI.latShape x hx y hy r hr).2
    by_cases hl : 2 ≤ x.length
    · exact htr (Or.inr ⟨hl, heq⟩)
    · have : x.dropLast = [] := by
        rw [← List.length_eq_zero_iff, List.length_dropLast]; omega
      rw [heq, this] at hy; exact hI.nilA hy
  · intro i
    show (if i ∈ inds then S.ind i else S.ind i₀) ∈ S.alive ∧
      (if i ∈ inds then S.ind i else S.ind i₀).length = 1
    split_ifs with hi
    · exact ⟨(hI.indA i hi).1, (hI.indA i hi).2.1⟩
    · exact ⟨(hI.indA i₀ hi₀).1, (hI.indA i₀ hi₀).2.1⟩
  · intro x hx _ r hs
    exact ⟨hselfS r (hI.labels x hx _ hs), fun hn => nclash x hx
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hs, toNGB_nnbr hx hn⟩))))))⟩
  · intro x hx hb i hs
    have hi := hnom i false (hI.labels x hx _ hs)
    show x = (if i ∈ inds then S.ind i else S.ind i₀)
    rw [if_pos hi]
    by_contra hne
    exact act hx hb ⟨_, .nom hs (hI.indA i hi).1 hne⟩
  · intro x hx _ i hs heq
    have hi := hnom i true (hI.labels x hx _ hs)
    have heq' : x = S.ind i := by
      have : x = (if i ∈ inds then S.ind i else S.ind i₀) := heq
      rwa [if_pos hi] at this
    have h2 := (hI.indA i hi).2.2
    rw [← heq'] at h2
    exact nclash x hx (Or.inl ⟨_, h2, hs⟩)
  · intro x hx _
    refine ⟨fun c hc => nclash x hx (Or.inl ⟨c, hc⟩), fun hc => nclash x hx (Or.inr (Or.inl hc)),
      fun hc => nclash x hx (Or.inr (Or.inr (Or.inl hc))),
      fun r c hc => nclash x hx (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, c, hc⟩))))⟩
  · intro x hx hb s hs p hp
    by_contra hn; exact act hx hb ⟨_, .not hs hp hn⟩
  · intro x hx hb s hs p q hp
    constructor
    · by_contra hn; exact act hx hb ⟨_, .and hs hp hn⟩
    · by_contra hn; exact act hx hb ⟨_, .and₂ hs hp hn⟩
  · intro x hx hb s hs p q hp
    by_contra hn; push Not at hn
    exact act hx hb ⟨_, .or hs hp hn.1 hn.2⟩
  · intro x hx hb ρ hρ _ ht
    by_contra hn; exact act hx hb ⟨_, .rule hρ ht hn⟩
  · intro x hx hb δ hδ y hn'
    by_contra hn; exact act hx hb ⟨_, .domain hδ (toNGB_nnbr hx hn') hn⟩
  · intro x hx hb s hs r f hf y hn'
    by_contra hn; exact act hx hb ⟨_, .all hs hf (toNGB_nnbr hx hn') hn⟩
  · intro x hx hb s hs Q f hf R htr hsub y hn'
    by_contra hn; exact act hx hb ⟨_, .allTrans hs hf htr hsub (toNGB_nnbr hx hn') hn⟩
  · intro x hx hb s hs n r f hp
    obtain ⟨zs, hnd, hlen, hall, _⟩ := req_final hI hnc hfin hx hb hs (XS.genPart_atLeast hp)
    exact ⟨zs, hnd, hlen, fun z hz => ⟨rnbrB hV hI hb (hall z hz).1, (hall z hz).2⟩⟩
  · intro x hx hb s hs r f hf
    obtain ⟨zs, _, hlen, hall, _⟩ := req_final hI hnc hfin hx hb hs (XS.genPart_ex hf)
    match zs, hlen with
    | [z], _ => exact ⟨z, rnbrB hV hI hb (hall z (by simp)).1, (hall z (by simp)).2⟩
  · intro x hx hb s hs n r c hp
    refine ⟨hsimple s (hI.labels x hx s hs) n r c hp, fun y hy => ?_, ?_⟩
    · by_contra hn; push Not at hn
      exact act hx hb ⟨_, .choose hs hp (toNGB_nnbr hx hy) hn.1 hn.2⟩
    · intro ys hnd hall
      by_contra hlen; push Not at hlen
      have hpos : ∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y := by
        intro y hy
        have hn' := toNGB_nnbr hx (hall y hy).1
        refine ⟨hn', ?_⟩
        by_contra hn
        exact act hx hb ⟨_, .choose hs hp hn' hn (hall y hy).2⟩
      set ys' := ys.take (n + 1)
      have hnd' : ys'.Nodup := hnd.sublist (List.take_sublist _ _)
      have hlen' : ys'.length = n + 1 := by simp [ys']; omega
      have hall' : ∀ y ∈ ys', S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y :=
        fun y hy => hpos y (List.mem_of_mem_take hy)
      have hpair := merge_sat hI (act hx hb) hx hs hp hnd' hlen' hall'
      exact nclash x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨s, hs, n, r, c, hp, ys', hnd', hlen', hpair, hall'⟩))))))
  · intro o ho hol s hs n r c hp t htl r' hr' hsub
    obtain ⟨⟨_, ht, hob, -⟩, hr⟩ := toNGB_lat.1 hr'
    have hn' : S.Nbr T.rias o r t := ⟨ho, ht, Or.inr (Or.inr (Or.inl ⟨r', hr, hsub⟩))⟩
    have htd : t.dropLast ≠ o := fun h =>
      (hI.latShape o ho t ht r' hr).2 (Or.inl ⟨htl, h.symm⟩)
    by_contra hn
    have hc : (⟨c, false⟩ : XS) ∈ S.label t := by
      by_contra hc
      exact act ho hob ⟨_, .choose hs hp hn' hc hn⟩
    exact act ho hob (ni_ng hol hs hp hn' htl htd hc)

/-- **Model existence at the final states of the port search with nominals.** -/
theorem kportN_model {O : XTBox} (hV : NBValid B (xtop O) cl inds A) (hI : NInv cl inds A S)
    (hnc : ¬ S.Clash (xtop O).rias) (hfin : ¬ ∃ Gs, KPStepN B (xtop O) cl S Gs)
    (hside : NSide (xtop O) cl inds A) (hO : O.ShoiqFrag inds) (hi₀ : i₀ ∈ inds) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A := by
  have hG := kportN_nofinal (i₀ := i₀) hV hI hnc hfin hi₀ hside.noW hside.selfS hside.simple
    hside.nom
  have hind : ∀ i ∈ inds, (S.toNGB B (xtop O) inds i₀).ind i = S.ind i := fun i hi => by
    simp [NS.toNGB, hi]
  obtain ⟨D, I, h1, h2, -⟩ := nomodel_of_final (A := A) hG hO.1 (xtop_complete O)
    (fun p hp => by
      rw [hind _ (hside.types p hp).1]; exact hI.types p hp (hside.types p hp).1)
    (fun p hp => by
      have ha := (hside.roles p hp).1; have hb := (hside.roles p hp).2.1
      rw [hind _ ha, hind _ hb]
      have h1 := hI.indA _ ha
      have h2 := hI.indA _ hb
      exact toNGB_lat.2 ⟨⟨h1.1, h2.1, nbblk_short hV (by omega), nbblk_short hV (by omega)⟩,
        hI.roles p hp ha hb⟩)
    (fun p hp heq => by
      have ha := (hside.diff p hp).1; have hb := (hside.diff p hp).2
      rw [hind _ ha, hind _ hb] at heq
      have h := hI.diff p hp ha hb
      rw [heq] at h
      exact hnc ⟨_, (hI.indA _ hb).1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩)
  exact ⟨D, I, h1, h2⟩

theorem kportN_reach_ninv (hB : NBAnc B T) (hcl : NClosed T cl) {S₀ S : NS}
    (h : Relation.ReflTransGen (BNextC T (KPStepN B T cl)) S₀ S) (hI : NInv cl inds A S₀) :
    NInv cl inds A S := by
  induction h with
  | refl => exact hI
  | tail _ hst ih =>
      obtain ⟨-, Gs, hs, hm⟩ := hst
      exact (kportN_rstep hB ih hs).ninv hcl ih _ hm

theorem bcloses_kpi_iff (hB : NBAnc B T) (hcl : NClosed T cl) {S : NS} (hI : NInv cl inds A S) :
    BCloses T (KPI B T cl inds A) S ↔ BCloses T (KPStepN B T cl) S := by
  constructor
  · intro h
    induction h with
    | clash hc => exact .clash hc
    | step hs _ ih =>
        exact .step hs.2 fun S' hm => ih S' hm ((kportN_rstep hB hs.1 hs.2).ninv hcl hs.1 S' hm)
  · intro h
    induction h with
    | clash hc => exact BCloses.clash hc
    | step hs _ ih =>
        exact .step ⟨hI, hs⟩ fun S' hm => ih S' hm ((kportN_rstep hB hI hs).ninv hcl hI S' hm)

section ToOWL

variable {cn rn inm : Nat → OWL.IRI}
variable (hcn : Function.Injective cn) (hrn : Function.Injective rn) (hinm : Function.Injective inm)

include hcn hrn hinm in
/-- **Exact SHOIQ + Self consistency for the port search with nominals**:
Konclude's test (blocking at least what the a-path blocks against an
ancestor, `NBAnc`) with valid blockers (`NBValid`, anywhere allowed) and the
port's scheduler guard.  The search terminates from the initial state and
closes exactly when TBox plus ABox are OWL-inconsistent. -/
theorem owl_kportN_exact {O : XTBox} {inds : List Nat} {A : XABox} {E : List XC}
    (hB : NBAnc B (xtop O)) (hV : NBValid B (xtop O) (nclFrag O A inds E) inds A)
    (hO : O.ShoiqFrag inds)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) {i₀ : Nat} (hi₀ : i₀ ∈ inds) :
    Acc (fun S' S => BNextC (xtop O) (KPStepN B (xtop O) (nclFrag O A inds E)) S S')
      (NS.init A inds) ∧
    (BCloses (xtop O) (KPStepN B (xtop O) (nclFrag O A inds E)) (NS.init A inds) ↔
      OWL.Inconsistent (O.toOWL cn rn inm A)) := by
  have hside := nside_frag (E := E) hO hE htypes hroles hdiff
  have hI0 : NInv (nclFrag O A inds E) inds A (NS.init A inds) :=
    NInv.init (fun p hp _ => (hside.types p hp).2) hside.nomCl (fun p hp => (hside.roles p hp).2.2)
  obtain ⟨-, hiff⟩ := owl_bport_exact_of_model hcn hrn hinm
    (P := KPI B (xtop O) (nclFrag O A inds E) inds A) (kpi_portSound hB) hO hE htypes hroles hdiff
    (fun S hr hf hc => by
      have hI := RReach.ninv (inds := inds) (A := A) hside.closed
        (bnext_reach (kpi_portSound hB) hr) hI0
      exact kportN_model hV hI hc (fun ⟨Gs, h⟩ => hf ⟨Gs, hI, h⟩) hside hO hi₀)
  exact ⟨kportN_acc_init hB hside.closed hI0, (bcloses_kpi_iff hB hside.closed hI0).symm.trans hiff⟩

omit hcn hrn hinm in
/-- **Exact subsumption with respect to TBox and ABox for the port search
with nominals** (the test individual `j` gets `A ⊓ ¬B`). -/
theorem kportN_subsumptionA {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat} {E : List XC}
    (hB : NBAnc B (xtop O))
    (hV : NBValid B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) inds (aAdd A j (subT a b)))
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => BNextC (xtop O) (KPStepN B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
      S S') (NS.init (aAdd A j (subT a b)) inds) ∧
    (BCloses (xtop O) (KPStepN B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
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
  have hI0 := NInv.init (cl := nclFrag O (aAdd A j (subT a b)) inds E) (inds := inds)
    (A := aAdd A j (subT a b)) (fun p hp _ => (hside.types p hp).2) hside.nomCl
    (fun p hp => (hside.roles p hp).2.2)
  refine ⟨kportN_acc_init hB hside.closed hI0, ?_⟩
  constructor
  · intro hcl D I hI hA x hxa
    by_contra hxb
    apply kportN_inconsistent hB hside.closed (xtop_sound O) hI0 hcl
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
    rcases kportN_decide hB hside.closed hI0 with h | ⟨S, hr, hf, hnc⟩
    · exact h
    · exfalso
      have hI := kportN_reach_ninv hB hside.closed hr hI0
      obtain ⟨D, I, hOI, hA⟩ := kportN_model hV hI hnc hf hside hO hjn
      have hsub : I.modelsABox A :=
        ⟨fun p hp => hA.1 p (List.mem_cons_of_mem _ hp), hA.2.1, hA.2.2⟩
      have ht := hA.1 (j, subT a b) List.mem_cons_self
      exact ht.2 (hall D I hOI hsub _ ht.1)

include hcn hrn hinm in
/-- **Exact OWL subsumption and classification for the port search with
nominals**: for every pair of class names the search on the ABox extended by
`(A ⊓ ¬B)(j)` terminates and closes exactly when TBox plus ABox entail
`SubClassOf(A, B)`. -/
theorem owl_kportN_subsumption {O : XTBox} {inds : List Nat} {A : XABox} {j a b : Nat}
    {E : List XC} (hB : NBAnc B (xtop O))
    (hV : NBValid B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) inds (aAdd A j (subT a b)))
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) :
    Acc (fun S' S => BNextC (xtop O) (KPStepN B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
      S S') (NS.init (aAdd A j (subT a b)) inds) ∧
    (BCloses (xtop O) (KPStepN B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) := by
  obtain ⟨hacc, hiff⟩ := kportN_subsumptionA (a := a) (b := b) (E := E) hB hV hO hjn hfresh hAj hE
    htypes hroles hdiff
  exact ⟨hacc, hiff.trans (xsub_iff_owl hcn hrn hinm)⟩

include hcn hrn hinm in
/-- **Classification**: the subsumption test of `owl_kportN_subsumption`
for every pair of class names, with blockers valid for every test ABox. -/
theorem owl_kportN_classify {O : XTBox} {inds : List Nat} {A : XABox} {j : Nat} {E : List XC}
    (hB : NBAnc B (xtop O))
    (hV : ∀ a b, NBValid B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E) inds
      (aAdd A j (subT a b)))
    (hO : O.ShoiqFrag inds) (hjn : j ∈ inds)
    (hfresh : ∀ g ∈ O.gcis, g.lhs.NoNom j ∧ g.rhs.NoNom j) (hAj : A.FreshInd j)
    (hE : ∀ e ∈ A.types.map (·.2) ++ E, ∀ d ∈ e.xsubs O.trans, d.ShoiqOK (xtop O) inds)
    (htypes : ∀ p ∈ A.types, p.1 ∈ inds)
    (hroles : ∀ p ∈ A.roles, p.2.1 ∈ inds ∧ p.2.2 ∈ inds)
    (hdiff : ∀ p ∈ A.diff, p.1 ∈ inds ∧ p.2 ∈ inds) (a b : Nat) :
    (BCloses (xtop O) (KPStepN B (xtop O) (nclFrag O (aAdd A j (subT a b)) inds E))
        (NS.init (aAdd A j (subT a b)) inds) ↔
      OWL.EntailsSub (O.toOWL cn rn inm A) (cn a) (cn b)) :=
  (owl_kportN_subsumption hcn hrn hinm hB (hV a b) hO hjn hfresh hAj hE htypes hroles hdiff).2

end ToOWL

/-! ## Non-vacuity: ancestor blocking by Konclude's test is valid once c-path
blocking by the parent is left out -/

/-- Konclude's test against an ancestor, without c-path-only blocking by
the parent. -/
def nkBV (T : XTerm) : NS → QNode → Prop := fun S y =>
  ∃ w, S.KBlockedBy T y w ∧ (w ≠ y.dropLast ∨ (S.KN3a T y w ∧ S.KN4 T y w))

theorem nkBV_anc (T : XTerm) : NBAnc (nkBV T) T :=
  fun _ _ w h1 h2 b1 b2 b3 b4 => ⟨w, ⟨h1, h2, b1, b2, Or.inr ⟨b3, b4⟩⟩, Or.inr ⟨b3, b4⟩⟩

theorem nkBV_valid (T : XTerm) (cl : List XS) (inds : List Nat) (A : XABox) :
    NBValid (nkBV T) T cl inds A := by
  refine ⟨?_, ?_⟩
  · rintro S y ⟨w, ⟨hw, hw2, -⟩, -⟩
    have := hw.length_le; rw [List.length_dropLast] at this; omega
  · rintro S hI y hy ⟨w, ⟨hw, hw2, ht⟩, hx⟩ hpar
    have hw0 : w ≠ [] := by intro h; subst h; simp at hw2
    have hy0 : y.dropLast ≠ [] := by
      intro h; rw [h] at hw; exact hw0 (List.prefix_nil.1 hw)
    have hya : y.dropLast ∈ S.alive := by
      have hyn : y ≠ [] := fun h => by simp [h] at hy0
      have := List.dropLast_append_getLast hyn
      exact hI.tree _ _ (this.symm ▸ hy) hy0
    exact ⟨w, hI.alive_prefix hya hw hw0, fun h => hpar (nbblk_prefix hw h), hw2, ht, hx⟩

end

end ContextCalculus.KoncludeHT
