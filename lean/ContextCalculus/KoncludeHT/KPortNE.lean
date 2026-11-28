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

end

end ContextCalculus.KoncludeHT
