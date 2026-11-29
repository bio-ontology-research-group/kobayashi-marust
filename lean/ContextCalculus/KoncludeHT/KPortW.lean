import ContextCalculus.KoncludeHT.KPortN

/-!
# The port search with nominals under a weaker scheduler need not terminate

The refinement of the Rust scheduler found that in consistency and ABox
tests the port orders by rule priority first, so a deeper node's `∃`
(priority 4) may run while an ancestor still has a pending qualified or
`n ≥ 2` `≤` merge (priority 3).  `KPStepNW` is the port search `KPStepN`
with exactly this weaker guard: a generating node needs its proper
ancestors quiet *except* for pending `≤` merges (`QuietNW`: the `∀`,
transitive `∀` and choose rules are saturated there and no generating rule
applies there).  Every step of `KPStepN` is a step of `KPStepNW`
(`KPStepN.toW`).

The weaker guard loses termination (`kportNW_not_acc`), with Konclude's
ancestor test as the blocking (`nkB`), on the ABox `a : C` and the TBox

  `C ⊑ F`, `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻.F`, `G ⊑ F`.

The run, at the newest chain node `cₙ`: the four `C` rules, the `∃R⁻.G`
child `gₙ` (the parent has no `G`), `G ⊑ F` at `gₙ`, then the `∃R.C` child
`cₙ₊₁`.  The `≤1 R⁻.F` merge at `cₙ` (its parent and `gₙ` are two
`R⁻`-neighbours with `F`) stays pending forever, which the weaker guard
allows.  So every chain node `cₘ` (`m ≥ 1`) keeps one `R⁻`-child with `F`
besides its parent, and Konclude's test fails for every candidate `cₘ`
against every deeper chain node: the a-path at B3a (`≤1 R⁻.F` reaches over
the edge `R` of the tested node, its parent has no `¬F`, and `cₘ` has one
`R⁻`-neighbour with `F` other than its parent, not fewer than one), the
c-path at B3c (no `¬F` at the parent).  No node is ever blocked; the chain
grows forever.  (Under the guard of `KPStepN` the merge must run first, the
parent and `gₘ` are merged, and the chain is blocked: `kportN_acc_init`.)
-/

namespace ContextCalculus.KoncludeHT

open NS

/-- `QuietN` without the merge condition: `≤` merges may be pending. -/
structure QuietNW (B : NS → QNode → Prop) (T : XTerm) (S : NS) (v : QNode) : Prop where
  all : ∀ s ∈ S.label v, ∀ R f, s.allFiller = some (R, f) → ∀ u, S.Nbr T.rias v R u →
    f ∈ S.label u
  trans : ∀ s ∈ S.label v, ∀ Q f, s.allFiller = some (Q, f) → ∀ R : Role, R.name ∈ T.trans →
    SubRole T.rias R Q → ∀ u, S.Nbr T.rias v R u → s.retarget R ∈ S.label u
  choose : ∀ s ∈ S.label v, ∀ n R c, s.atMostPart = some (n, R, c) → ∀ u, S.Nbr T.rias v R u →
    (⟨c, false⟩ : XS) ∈ S.label u ∨ (⟨c, true⟩ : XS) ∈ S.label u
  gen : ¬ NGenApp B T S v

/-- **The port search under the weaker scheduler**: as `KPStepN`, but the
ancestors of a generating node may hold pending `≤` merges. -/
inductive KPStepNW (B : NS → QNode → Prop) (T : XTerm) (cl : List XS) (S : NS) : List NS → Prop
  | lab {x Gs} : x ∈ S.alive → ¬ NBInd B S x → NGStep T cl S x Gs → KPStepNW B T cl S Gs
  | gen {x s n r f} (g : Nat) : ¬ S.Clash T.rias →
      (∀ v, v <+: x → v ≠ x → v ≠ [] → QuietNW B T S v) →
      x ∈ S.alive → ¬ NBBlk B S x → s ∈ S.label x → s.genPart = some (n, r, f) →
      ¬ S.Req T.rias x n r f → (∀ v ∈ genPosG x (cl.idxOf s) g n, v ∉ S.created) →
      KPStepNW B T cl S [S.mkN x r f (genPosG x (cl.idxOf s) g n)]

theorem QuietN.toW {B : NS → QNode → Prop} {T : XTerm} {S : NS} {v : QNode}
    (h : QuietN B T S v) : QuietNW B T S v := ⟨h.all, h.trans, h.choose, h.gen⟩

theorem KPStepN.toW {B : NS → QNode → Prop} {T : XTerm} {cl : List XS} {S : NS} {Gs : List NS}
    (h : KPStepN B T cl S Gs) : KPStepNW B T cl S Gs := by
  cases h with
  | lab hx hb h => exact .lab hx hb h
  | gen g hnc hq hx hb hs hp hr hf => exact .gen g hnc (fun v a b c => (hq v a b c).toW) hx hb hs hp hr hf

namespace KWeakEx

def rR : Role := ⟨0, false⟩
def sC : XS := ⟨.atom 0, false⟩
def sF : XS := ⟨.atom 1, false⟩
def sG : XS := ⟨.atom 2, false⟩
def sEx : XS := ⟨.some rR (.atom 0), false⟩
def sEG : XS := ⟨.some rR.inverse (.atom 2), false⟩
def sAM : XS := ⟨.atMost 1 rR.inverse (.atom 1), false⟩
def sN : XS := ⟨.nom 0, false⟩

/-- `C ⊑ F`, `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻.F`, `G ⊑ F`. -/
def tW : XTerm := ⟨[⟨[sC], sF⟩, ⟨[sC], sEx⟩, ⟨[sC], sEG⟩, ⟨[sC], sAM⟩, ⟨[sG], sF⟩], [], [], [], []⟩

/-- The ABox `a : C`. -/
def aW : XABox := ⟨[(0, .atom 0)], [], []⟩

theorem sub_eq {r s : Role} (h : SubRole tW.rias r s) : r = s := by
  induction h with
  | refl => rfl
  | step _ hst _ => simp [tW] at hst

/-- The descriptors that ever occur. -/
def Ok (s : XS) : Prop := s = sN ∨ s = sC ∨ s = sF ∨ s = sG ∨ s = sEx ∨ s = sEG ∨ s = sAM

theorem ok_pos {s : XS} (h : Ok s) : s.neg = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ok_allFiller {s : XS} (h : Ok s) : s.allFiller = none := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ok_atMost {s : XS} (h : Ok s) {n : Nat} {r : Role} {c : XC}
    (hp : s.atMostPart = some (n, r, c)) : s = sAM ∧ n = 1 ∧ r = rR.inverse ∧ c = .atom 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [XS.atMostPart, sN, sC, sF, sG, sEx, sEG, sAM] at hp ⊢ <;> exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩

theorem ok_gen {s : XS} (h : Ok s) {n : Nat} {r : Role} {f : XS}
    (hp : s.genPart = some (n, r, f)) :
    (s = sEx ∧ n = 1 ∧ r = rR ∧ f = sC) ∨ (s = sEG ∧ n = 1 ∧ r = rR.inverse ∧ f = sG) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [XS.genPart, XS.exFiller, XS.atLeastPart, sN, sC, sF, sG, sEx, sEG, sAM] at hp ⊢ <;>
    exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩

section
variable (cl : List XS)

def pX : Nat := Nat.pair (cl.idxOf sEx) (Nat.pair 0 0)
def pG : Nat := Nat.pair (cl.idxOf sEG) (Nat.pair 1 0)

theorem pX_ne : pX cl ≠ pG cl := by
  intro h; simp [pX, pG, Nat.pair_eq_pair] at h

/-- The chain node at depth `m` below the individual. -/
def c : Nat → QNode
  | 0 => indPos 0
  | m + 1 => c m ++ [pX cl]

/-- The `∃R⁻.G` child of the chain node `c m`. -/
def g (m : Nat) : QNode := c cl m ++ [pG cl]

theorem c_length : ∀ m, (c cl m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [c, c_length m]

theorem g_length (m : Nat) : (g cl m).length = m + 2 := by simp [g, c_length]

theorem c_inj {a b : Nat} (h : c cl a = c cl b) : a = b := by
  have := congrArg List.length h; simpa [c_length] using this

theorem g_inj {a b : Nat} (h : g cl a = g cl b) : a = b := by
  have := congrArg List.length h; simpa [g_length] using this

theorem snoc_c {j m k : Nat} (h : c cl j ++ [k] = c cl m) : m = j + 1 ∧ k = pX cl := by
  have hl := congrArg List.length h; simp [c_length] at hl
  subst hl
  simp only [c, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
  exact ⟨rfl, h⟩

theorem snoc_g {j m k : Nat} (h : c cl j ++ [k] = g cl m) : j = m ∧ k = pG cl := by
  have hl := congrArg List.length h; simp [c_length, g_length] at hl
  subst hl
  simp only [g, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
  exact ⟨rfl, h⟩

theorem g_ne_c {j m : Nat} (h : g cl j = c cl m) : False := by
  have hl := congrArg List.length h; simp [c_length, g_length] at hl
  subst hl
  simp only [g, c, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
  exact pX_ne cl h.symm

theorem snoc_g_c {j m k : Nat} (h : g cl j ++ [k] = c cl m) : False := by
  have hl := congrArg List.length h; simp [c_length, g_length] at hl
  obtain rfl : m = j + 2 := by omega
  have h' : (g cl j ++ [k]).dropLast = (c cl (j + 2)).dropLast := by rw [h]
  simp only [List.dropLast_concat, c] at h'
  exact g_ne_c cl (m := j + 1) h'

theorem prefix_c : ∀ {m : Nat} {z : QNode}, z <+: c cl m → z = [] ∨ ∃ i ≤ m, z = c cl i
  | 0, z, h => by
      have hl := h.length_le; rw [c_length] at hl
      rcases Nat.lt_or_ge z.length 1 with h1 | h1
      · exact Or.inl (List.length_eq_zero_iff.1 (by omega))
      · exact Or.inr ⟨0, le_rfl, h.eq_of_length (by rw [c_length]; omega)⟩
  | m + 1, z, h => by
      rcases (List.prefix_concat_iff).1 (show z <+: c cl m ++ [pX cl] from h) with h | h
      · exact Or.inr ⟨m + 1, le_rfl, h⟩
      · rcases prefix_c h with h | ⟨i, hi, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩

theorem dropLast_c (m : Nat) : (c cl (m + 1)).dropLast = c cl m := by simp [c]

theorem dropLast_c0 : (c cl 0).dropLast = [] := rfl

/-- The invariant of every state of the run during round `n` (chain up to
`c n` finished below `c n`). -/
structure V (n : Nat) (S : NS) : Prop where
  alive : ∀ v ∈ S.alive, (∃ m ≤ n + 1, v = c cl m) ∨ ∃ m ≤ n, v = g cl m
  created : ∀ v, v ∈ S.created ↔ v ∈ S.alive
  done : ∀ m < n, c cl (m + 1) ∈ S.alive ∧ g cl m ∈ S.alive ∧ sF ∈ S.label (c cl m) ∧
    sEx ∈ S.label (c cl m) ∧ sEG ∈ S.label (c cl m) ∧ sAM ∈ S.label (c cl m) ∧
    sC ∈ S.label (c cl (m + 1)) ∧ sG ∈ S.label (g cl m) ∧ sF ∈ S.label (g cl m)
  c0 : c cl 0 ∈ S.alive
  cn : c cl n ∈ S.alive
  lab : ∀ v, ∀ s ∈ S.label v, Ok s
  noG : ∀ m, sG ∉ S.label (c cl m)
  erC : ∀ m, ∀ r ∈ S.erole (c cl (m + 1)), r = rR
  erG : ∀ m, ∀ r ∈ S.erole (g cl m), r = rR.inverse
  hasC : ∀ m, c cl (m + 1) ∈ S.alive → rR ∈ S.erole (c cl (m + 1))
  hasG : ∀ m, g cl m ∈ S.alive → rR.inverse ∈ S.erole (g cl m)
  lat : ∀ u v, S.lat u v = ∅
  neq : S.neq = ∅

variable {cl}
variable {n : Nat} {S : NS}

theorem V.c_alive (hV : V cl n S) {m : Nat} (hm : m ≤ n) : c cl m ∈ S.alive := by
  rcases Nat.lt_or_ge m n with h | h
  · cases m with
    | zero => exact hV.c0
    | succ m => exact (hV.done m (by omega)).1
  · rw [show m = n by omega]; exact hV.cn

theorem V.not_neq (hV : V cl n S) {y z : QNode} : ¬ S.Neq y z := by
  rintro (h | h) <;> simp [hV.neq] at h

theorem V.not_clash (hV : V cl n S) : ¬ S.Clash tW.rias := by
  rintro ⟨x, -, h⟩
  have hp : ∀ c : XC, (⟨c, true⟩ : XS) ∉ S.label x := fun c hc => by
    have := ok_pos (hV.lab x _ hc); simp at this
  rcases h with ⟨c, -, h⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, -⟩ | ⟨s, hs, n, r, c, hp', ys, hnd, hlen, hne, -⟩
  · exact hp _ h
  · rcases hV.lab x _ h with h | h | h | h | h | h | h <;> simp [sN, sC, sF, sG, sEx, sEG, sAM] at h
  · exact hp _ h
  · exact hp _ h
  · simp [hV.neq] at h
  · exact hp _ h
  · obtain ⟨-, rfl, -, -⟩ := ok_atMost (hV.lab x s hs) hp'
    match ys, hlen with
    | [y, z], _ =>
      exact hV.not_neq (hne y (by simp) z (by simp) (fun h => by simp [h] at hnd))

/-- The neighbours of a chain node. -/
theorem V.nbr_c (hV : V cl n S) {m : Nat} {r : Role} {u : QNode} (h : S.Nbr tW.rias (c cl m) r u) :
    (u = c cl (m + 1) ∧ r = rR) ∨ (u = g cl m ∧ r = rR.inverse) ∨
      ∃ i, m = i + 1 ∧ u = c cl i ∧ r = rR.inverse := by
  obtain ⟨-, hu, h⟩ := h
  rcases h with ⟨k, rfl, r', hr', hsub⟩ | ⟨k, hk, r', hr', hsub⟩ | ⟨r', hr', -⟩ | ⟨-, r', hl, -⟩
  · rw [← sub_eq hsub]
    rcases hV.alive _ hu with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
    · obtain ⟨rfl, -⟩ := snoc_c cl hj
      rw [hj] at hr' ⊢
      exact Or.inl ⟨rfl, hV.erC _ _ hr'⟩
    · obtain ⟨rfl, -⟩ := snoc_g cl hj
      rw [hj] at hr' ⊢
      exact Or.inr (Or.inl ⟨rfl, hV.erG _ _ hr'⟩)
  · rw [← sub_eq hsub]
    rcases hV.alive _ hu with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · obtain ⟨rfl, rfl⟩ := snoc_c cl hk.symm
      exact Or.inr (Or.inr ⟨j, rfl, rfl, by rw [hV.erC _ _ hr']⟩)
    · exact (snoc_g_c cl hk.symm).elim
  · simp [hV.lat] at hr'
  · rcases hV.lab _ _ hl with h | h | h | h | h | h | h <;> simp [sN, sC, sF, sG, sEx, sEG, sAM] at h

/-- Konclude's test fails against every finished chain node. -/
theorem V.not_kdblk (hV : V cl n S) {j : Nat} (hj : j ≤ n) : ¬ S.KDBlk tW (c cl j) := by
  rintro ⟨w, hpre, hw2, -, -, h3⟩
  cases j with
  | zero => rw [dropLast_c0, List.prefix_nil] at hpre; subst hpre; simp at hw2
  | succ i =>
    rw [dropLast_c] at hpre
    rcases prefix_c cl hpre with rfl | ⟨m, hm, rfl⟩
    · simp at hw2
    have hm1 : 1 ≤ m := by rw [c_length] at hw2; omega
    obtain ⟨-, hga, -, -, -, hAM, -, -, hgF⟩ := hV.done m (by omega)
    have hr : rR ∈ S.erole (c cl (i + 1)) := hV.hasC i (hV.c_alive hj)
    have hsub : SubRole tW.rias rR.inverse rR.inverse := .refl _
    have hnF : (⟨.atom 1, true⟩ : XS) ∉ S.label (c cl (i + 1)).dropLast := fun h => by
      have := ok_pos (hV.lab _ _ h); simp at this
    rcases h3 with ⟨h3c, -⟩ | ⟨h3a, -⟩
    · exact hnF (h3c sAM hAM 1 rR.inverse (.atom 1) rfl rR hr hsub)
    · rcases h3a sAM hAM 1 rR.inverse (.atom 1) rfl rR hr hsub with h | h
      · exact hnF h
      · have := h [g cl m] (by simp) (fun z hz => by
          simp only [List.mem_singleton] at hz; subst hz
          refine ⟨⟨⟨hV.c_alive (by omega), hga, Or.inl ⟨pG cl, rfl, _, hV.hasG m hga, .refl _⟩⟩, ?_⟩,
            hgF⟩
          intro he; have := congrArg List.length he
          simp [g_length, c_length] at this)
        simp at this

theorem V.not_nbblk (hV : V cl n S) {j : Nat} (hj : j ≤ n) : ¬ NBBlk (nkB tW) S (c cl j) := by
  rintro ⟨z, hz, hd⟩
  rcases prefix_c cl hz with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨w, hpre, hw2, -⟩ := hd
    simp at hpre; subst hpre; simp at hw2
  · exact hV.not_kdblk (by omega) hd

theorem V.not_nbind_c (hV : V cl n S) {j : Nat} (hj : j ≤ n) : ¬ NBInd (nkB tW) S (c cl j) :=
  fun ⟨z, hz, _, hd⟩ => hV.not_nbblk hj ⟨z, hz, hd⟩

theorem V.not_nbind_g (hV : V cl n S) {m : Nat} (hm : m ≤ n) : ¬ NBInd (nkB tW) S (g cl m) := by
  rintro ⟨z, hz, hne, hd⟩
  rcases (List.prefix_concat_iff).1 (show z <+: c cl m ++ [pG cl] from hz) with h | h
  · exact hne h
  · exact hV.not_nbblk hm ⟨z, h, hd⟩

/-- Finished chain nodes are quiet up to their pending merge. -/
theorem V.quiet (hV : V cl n S) {m : Nat} (hm : m < n) : QuietNW (nkB tW) tW S (c cl m) := by
  obtain ⟨hca, hga, -, -, -, -, hC, hG, hgF⟩ := hV.done m hm
  refine ⟨fun s hs _ _ hf => by simp [ok_allFiller (hV.lab _ _ hs)] at hf,
    fun s hs _ _ hf => by simp [ok_allFiller (hV.lab _ _ hs)] at hf, ?_, ?_⟩
  · intro s hs n' R c' hp u hu
    obtain ⟨-, -, rfl, rfl⟩ := ok_atMost (hV.lab _ _ hs) hp
    left
    rcases hV.nbr_c hu with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨i, rfl, rfl, -⟩
    · simp [rR, Role.inverse] at h
    · exact hgF
    · exact (hV.done i (by omega)).2.2.1
  · rintro ⟨-, -, s, hs, n', r, f, hg, hreq⟩
    apply hreq
    rcases ok_gen (hV.lab _ _ hs) hg with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
    · refine ⟨[c cl (m + 1)], by simp, rfl, ?_, by simp⟩
      intro z hz; simp only [List.mem_singleton] at hz; subst hz
      exact ⟨⟨⟨hV.c_alive (by omega), hca, Or.inl ⟨pX cl, rfl, rR, hV.hasC m hca, .refl _⟩⟩,
        fun _ => Or.inr (dropLast_c cl m)⟩, hC⟩
    · refine ⟨[g cl m], by simp, rfl, ?_, by simp⟩
      intro z hz; simp only [List.mem_singleton] at hz; subst hz
      exact ⟨⟨⟨hV.c_alive (by omega), hga, Or.inl ⟨pG cl, rfl, _, hV.hasG m hga, .refl _⟩⟩,
        fun _ => Or.inr (by simp [g])⟩, hG⟩

theorem V.quiet_anc (hV : V cl n S) {v : QNode} (hv : v <+: c cl n) (hne : v ≠ c cl n)
    (h0 : v ≠ []) : QuietNW (nkB tW) tW S v := by
  rcases prefix_c cl hv with h | ⟨i, hi, rfl⟩
  · exact absurd h h0
  · have : i ≠ n := fun h => hne (h ▸ rfl)
    exact hV.quiet (by omega)

theorem V.addLabel (hV : V cl n S) {x : QNode} {s : XS} (hs : Ok s) (hG : s = sG → ∀ m, x ≠ c cl m) :
    V cl n (S.addLabel x s) := by
  have mono : ∀ {v t}, t ∈ S.label v → t ∈ (S.addLabel x s).label v := by
    intro v t ht
    by_cases hv : v = x
    · subst hv; simp [NS.addLabel, ht]
    · simp [NS.addLabel, Function.update_of_ne hv, ht]
  refine ⟨hV.alive, hV.created, fun m hm => ?_, hV.c0, hV.cn, ?_, ?_, hV.erC, hV.erG, hV.hasC,
    hV.hasG, hV.lat, hV.neq⟩
  · obtain ⟨a, b, c1, c2, c3, c4, c5, c6, c7⟩ := hV.done m hm
    exact ⟨a, b, mono c1, mono c2, mono c3, mono c4, mono c5, mono c6, mono c7⟩
  · intro v t ht
    by_cases hv : v = x
    · subst hv
      simp only [NS.addLabel, Function.update_self, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact hs
      · exact hV.lab _ _ ht
    · simp only [NS.addLabel, Function.update_of_ne hv] at ht; exact hV.lab _ _ ht
  · intro m ht
    by_cases hv : c cl m = x
    · subst hv
      simp only [NS.addLabel, Function.update_self, Finset.mem_insert] at ht
      rcases ht with ht | ht
      · exact hG ht.symm m rfl
      · exact hV.noG m ht
    · simp only [NS.addLabel, Function.update_of_ne hv] at ht; exact hV.noG m ht

theorem mkN_alive {x p v : QNode} {r : Role} {fl : XS} :
    v ∈ (S.mkN x r fl [p]).alive ↔ v ∈ S.alive ∨ v = p := by
  simp [NS.mkN, NS.mk0, NS.addE, or_comm]

theorem mkN_created {x p v : QNode} {r : Role} {fl : XS} :
    v ∈ (S.mkN x r fl [p]).created ↔ v ∈ S.created ∨ v = p := by
  simp [NS.mkN, NS.mk0, NS.addE, or_comm]

theorem mkN_label {x p v : QNode} {r : Role} {fl : XS} :
    (S.mkN x r fl [p]).label v = if v = p then {fl} else S.label v := by
  simp [NS.mkN, NS.mk0, NS.addE]

theorem mkN_erole {x p v : QNode} {r r' : Role} {fl : XS} :
    r' ∈ (S.mkN x r fl [p]).erole v ↔ r' ∈ S.erole v ∨ (v.dropLast = x ∧ v = p ∧ r' = r) ∨
      (v = x ∧ v.dropLast = p ∧ r' = r.inverse) := by
  simp only [NS.mkN, NS.mk0, NS.addE, NS.newE, Finset.mem_union, List.mem_singleton]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · split_ifs at h with h1
      · simp at h; exact Or.inr (Or.inl ⟨h1.1, h1.2, h⟩)
      · simp at h
    · split_ifs at h with h1
      · simp at h; exact Or.inr (Or.inr ⟨h1.1, h1.2, by rw [h]⟩)
      · simp at h
  · rintro (h | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by rw [if_pos ⟨h1, h2⟩]; simp))
    · exact Or.inr (by rw [if_pos ⟨h1, h2⟩]; simp)

theorem V.mkN (hV : V cl n S) {p : QNode} {r : Role} {fl : XS}
    (hcase : (p = c cl (n + 1) ∧ r = rR ∧ fl = sC) ∨ (p = g cl n ∧ r = rR.inverse ∧ fl = sG))
    (hp : p ∉ S.alive) : V cl n (S.mkN (c cl n) r fl [p]) := by
  have hpl : p.dropLast = c cl n := by
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact dropLast_c cl n
    · simp [g]
  have hlen : p.length = n + 2 := by
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [c_length]
    · simp [g_length]
  have hfl : Ok fl := by
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hne : ∀ v ∈ S.alive, v ≠ p := fun v hv h => hp (h ▸ hv)
  have lab_old : ∀ v ∈ S.alive, (S.mkN (c cl n) r fl [p]).label v = S.label v := fun v hv => by
    rw [mkN_label, if_neg (hne v hv)]
  have al : ∀ {v}, v ∈ S.alive → v ∈ (S.mkN (c cl n) r fl [p]).alive := fun h => mkN_alive.2 (Or.inl h)
  have no2 : ∀ v : QNode, v = c cl n → v.dropLast = p → False := by
    intro v h1 h2
    have := congrArg List.length h2; rw [h1, List.length_dropLast, c_length] at this; omega
  refine ⟨?_, ?_, ?_, al hV.c0, al hV.cn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases mkN_alive.1 hv with hv | rfl
    · rcases hV.alive v hv with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
      · exact Or.inl ⟨m, hm, h⟩
      · exact Or.inr ⟨m, hm, h⟩
    · rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl ⟨n + 1, le_rfl, rfl⟩
      · exact Or.inr ⟨n, le_rfl, rfl⟩
  · intro v; rw [mkN_created, mkN_alive, hV.created]
  · intro m hm
    obtain ⟨a, b, c1, c2, c3, c4, c5, c6, c7⟩ := hV.done m hm
    have hcm := hV.c_alive (n := n) (m := m) (by omega)
    refine ⟨al a, al b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [lab_old _ hcm]; assumption)
      | (rw [lab_old _ a]; assumption)
      | (rw [lab_old _ b]; assumption)
  · intro v t ht
    rw [mkN_label] at ht
    split_ifs at ht
    · simp at ht; subst ht; exact hfl
    · exact hV.lab v t ht
  · intro m ht
    rw [mkN_label] at ht
    split_ifs at ht with h
    · simp at ht
      rcases hcase with ⟨-, -, rfl⟩ | ⟨rfl, -, -⟩
      · simp [sC, sG] at ht
      · exact g_ne_c cl h.symm
    · exact hV.noG m ht
  · intro m r' hr'
    rcases mkN_erole.1 hr' with h | ⟨-, h2, rfl⟩ | ⟨h1, h2, -⟩
    · exact hV.erC m r' h
    · rcases hcase with ⟨-, rfl, -⟩ | ⟨rfl, -, -⟩
      · rfl
      · exact (g_ne_c cl h2.symm).elim
    · exact (no2 _ h1 h2).elim
  · intro m r' hr'
    rcases mkN_erole.1 hr' with h | ⟨-, h2, rfl⟩ | ⟨h1, h2, -⟩
    · exact hV.erG m r' h
    · rcases hcase with ⟨rfl, -, -⟩ | ⟨-, rfl, -⟩
      · exact (g_ne_c cl h2).elim
      · rfl
    · exact (g_ne_c cl h1).elim
  · intro m hm
    rcases mkN_alive.1 hm with hm | hm
    · exact mkN_erole.2 (Or.inl (hV.hasC m hm))
    · refine mkN_erole.2 (Or.inr (Or.inl ⟨?_, hm, ?_⟩))
      · rw [hm]; exact hpl
      · rcases hcase with ⟨-, rfl, -⟩ | ⟨rfl, -, -⟩
        · rfl
        · exact (g_ne_c cl hm.symm).elim
  · intro m hm
    rcases mkN_alive.1 hm with hm | hm
    · exact mkN_erole.2 (Or.inl (hV.hasG m hm))
    · refine mkN_erole.2 (Or.inr (Or.inl ⟨?_, hm, ?_⟩))
      · rw [hm]; exact hpl
      · rcases hcase with ⟨rfl, -, -⟩ | ⟨-, rfl, -⟩
        · exact (g_ne_c cl hm).elim
        · rfl
  · intro u v
    simp only [NS.mkN, NS.mk0, NS.addE, NS.newE, hV.lat]
    split_ifs with h1 h2 h3 <;> simp_all [TreeRel]
  · simp [NS.mkN, NS.mk0, NS.addE, hV.neq]

end

section Run
variable (cl : List XS)

/-- One step of the weak port search with Konclude's ancestor test. -/
def Nx (S S' : NS) : Prop := BNextC tW (KPStepNW (nkB tW) tW cl) S S'

/-- The states at which round `n` starts: the newest chain node `c n` has
only `C` (and the nominal at the root). -/
structure Ph (n : Nat) (S : NS) : Prop where
  v : V cl n S
  lc : ∀ s ∈ S.label (c cl n), s = sN ∨ s = sC
  hC : sC ∈ S.label (c cl n)
  nc : c cl (n + 1) ∉ S.alive
  ng : g cl n ∉ S.alive

variable {cl}

theorem lab_self {S : NS} {x : QNode} {s : XS} : (S.addLabel x s).label x = insert s (S.label x) := by
  simp [NS.addLabel]

theorem lab_ne {S : NS} {x y : QNode} {s : XS} (h : y ≠ x) : (S.addLabel x s).label y = S.label y := by
  simp [NS.addLabel, Function.update_of_ne h]

theorem lab_step {n : Nat} {S : NS} (hV : V cl n S) {x : QNode} (hx : x ∈ S.alive)
    (hb : ¬ NBInd (nkB tW) S x) {ρ : XLRule} (hρ : ρ ∈ tW.rules) (ht : ∀ t ∈ ρ.trig, t ∈ S.label x)
    (hn : ρ.cons ∉ S.label x) : Nx cl S (S.addLabel x ρ.cons) :=
  ⟨hV.not_clash, _, .lab hx hb (.rule hρ ht hn), List.mem_singleton_self _⟩

theorem V.succ {n : Nat} {S : NS} (hV : V cl n S) (h1 : c cl (n + 1) ∈ S.alive)
    (h2 : g cl n ∈ S.alive) (h3 : sF ∈ S.label (c cl n)) (h4 : sEx ∈ S.label (c cl n))
    (h5 : sEG ∈ S.label (c cl n)) (h6 : sAM ∈ S.label (c cl n)) (h7 : sC ∈ S.label (c cl (n + 1)))
    (h8 : sG ∈ S.label (g cl n)) (h9 : sF ∈ S.label (g cl n)) : V cl (n + 1) S := by
  refine ⟨fun v hv => ?_, hV.created, fun m hm => ?_, hV.c0, h1, hV.lab, hV.noG, hV.erC, hV.erG,
    hV.hasC, hV.hasG, hV.lat, hV.neq⟩
  · rcases hV.alive v hv with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact Or.inl ⟨m, by omega, h⟩
    · exact Or.inr ⟨m, by omega, h⟩
  · rcases Nat.lt_or_ge m n with h | h
    · exact hV.done m h
    · rw [show m = n by omega]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **One round** of the run. -/
theorem round {n : Nat} {S : NS} (hP : Ph cl n S) :
    ∃ S', Relation.TransGen (Nx cl) S S' ∧ Ph cl (n + 1) S' := by
  classical
  have hV := hP.v
  have hcn := hV.cn
  have hb := hV.not_nbind_c (le_refl n)
  have notin : ∀ t, t ≠ sN → t ≠ sC → t ∉ S.label (c cl n) := fun t h1 h2 ht =>
    (hP.lc t ht).elim h1 h2
  have hcg : c cl n ≠ g cl n := fun h => g_ne_c cl h.symm
  -- the four `C` rules at `c n`
  set S1 := S.addLabel (c cl n) sF
  have st1 : Nx cl S S1 := lab_step hV hcn hb (ρ := ⟨[sC], sF⟩) (by simp [tW])
    (by simpa using hP.hC) (notin _ (by decide) (by decide))
  have hV1 : V cl n S1 := hV.addLabel (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))
  set S2 := S1.addLabel (c cl n) sEx
  have st2 : Nx cl S1 S2 := lab_step hV1 hV1.cn (hV1.not_nbind_c (le_refl n)) (ρ := ⟨[sC], sEx⟩)
    (by simp [tW]) (by simp [S1, lab_self, hP.hC])
    (by simp only [S1, lab_self, Finset.mem_insert, not_or]
        exact ⟨by decide, notin _ (by decide) (by decide)⟩)
  have hV2 : V cl n S2 := hV1.addLabel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (fun h => absurd h (by decide))
  set S3 := S2.addLabel (c cl n) sEG
  have st3 : Nx cl S2 S3 := lab_step hV2 hV2.cn (hV2.not_nbind_c (le_refl n)) (ρ := ⟨[sC], sEG⟩)
    (by simp [tW]) (by simp [S2, S1, lab_self, hP.hC])
    (by simp only [S2, S1, lab_self, Finset.mem_insert, not_or]
        exact ⟨by decide, by decide, notin _ (by decide) (by decide)⟩)
  have hV3 : V cl n S3 :=
    hV2.addLabel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (fun h => absurd h (by decide))
  set S4 := S3.addLabel (c cl n) sAM
  have st4 : Nx cl S3 S4 := lab_step hV3 hV3.cn (hV3.not_nbind_c (le_refl n)) (ρ := ⟨[sC], sAM⟩)
    (by simp [tW]) (by simp [S3, S2, S1, lab_self, hP.hC])
    (by simp only [S3, S2, S1, lab_self, Finset.mem_insert, not_or]
        exact ⟨by decide, by decide, by decide, notin _ (by decide) (by decide)⟩)
  have hV4 : V cl n S4 :=
    hV3.addLabel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (fun h => absurd h (by decide))
  have l4 : S4.label (c cl n) = insert sAM (insert sEG (insert sEx (insert sF (S.label (c cl n))))) := by
    simp [S4, S3, S2, S1, lab_self]
  have a4 : S4.alive = S.alive := rfl
  -- the `∃R⁻.G` child
  have hpos5 : genPosG (c cl n) (cl.idxOf sEG) 1 1 = [g cl n] := by simp [genPosG, g, pG]
  set S5 := S4.mkN (c cl n) rR.inverse sG [g cl n]
  have st5 : Nx cl S4 S5 := by
    refine ⟨hV4.not_clash, _, ?_, List.mem_singleton_self S5⟩
    have := KPStepNW.gen (B := nkB tW) (T := tW) (cl := cl) (S := S4) (x := c cl n) (s := sEG)
      (n := 1) (r := rR.inverse) (f := sG) 1 hV4.not_clash (fun v h1 h2 h3 => hV4.quiet_anc h1 h2 h3)
      hV4.cn (hV4.not_nbblk (le_refl n)) (by rw [l4]; simp) rfl ?_ ?_
    · rw [hpos5] at this; exact this
    · rintro ⟨zs, -, hlen, hall, -⟩
      match zs, hlen with
      | [z], _ =>
        obtain ⟨⟨hn, -⟩, hzG⟩ := hall z (by simp)
        rcases hV4.nbr_c hn with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨i, -, rfl, -⟩
        · simp [rR, Role.inverse] at h
        · exact hP.ng (a4 ▸ hn.2.1)
        · exact hV4.noG i hzG
    · rw [hpos5]; intro v hv; simp at hv; subst hv
      rw [hV4.created]; exact hP.ng
  have hV5 : V cl n S5 := hV4.mkN (Or.inr ⟨rfl, rfl, rfl⟩) hP.ng
  have hg5 : g cl n ∈ S5.alive := mkN_alive.2 (Or.inr rfl)
  -- `G ⊑ F` at the new child
  set S6 := S5.addLabel (g cl n) sF
  have hl5g : S5.label (g cl n) = {sG} := by rw [mkN_label, if_pos rfl]
  have st6 : Nx cl S5 S6 := lab_step hV5 hg5 (hV5.not_nbind_g (le_refl n)) (ρ := ⟨[sG], sF⟩)
    (by simp [tW]) (by simp [hl5g]) (by rw [hl5g]; decide)
  have hV6 : V cl n S6 := hV5.addLabel (Or.inr (Or.inr (Or.inl rfl))) (fun h => absurd h (by decide))
  have l6 : S6.label (c cl n) = S4.label (c cl n) := by
    rw [lab_ne hcg, mkN_label, if_neg hcg]
  have hc6 : c cl (n + 1) ∉ S6.alive := by
    intro h
    rcases (mkN_alive (S := S4) (x := c cl n) (r := rR.inverse) (fl := sG)).1 h with h | h
    · exact hP.nc h
    · exact g_ne_c cl h.symm
  -- the `∃R.C` child
  have hpos7 : genPosG (c cl n) (cl.idxOf sEx) 0 1 = [c cl (n + 1)] := by simp [genPosG, c, pX]
  set S7 := S6.mkN (c cl n) rR sC [c cl (n + 1)]
  have st7 : Nx cl S6 S7 := by
    refine ⟨hV6.not_clash, _, ?_, List.mem_singleton_self S7⟩
    have := KPStepNW.gen (B := nkB tW) (T := tW) (cl := cl) (S := S6) (x := c cl n) (s := sEx)
      (n := 1) (r := rR) (f := sC) 0 hV6.not_clash (fun v h1 h2 h3 => hV6.quiet_anc h1 h2 h3)
      hV6.cn (hV6.not_nbblk (le_refl n)) (by rw [l6, l4]; simp) rfl ?_ ?_
    · rw [hpos7] at this; exact this
    · rintro ⟨zs, -, hlen, hall, -⟩
      match zs, hlen with
      | [z], _ =>
        obtain ⟨⟨hn, -⟩, -⟩ := hall z (by simp)
        rcases hV6.nbr_c hn with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨i, -, -, h⟩
        · exact hc6 hn.2.1
        · simp [rR, Role.inverse] at h
        · simp [rR, Role.inverse] at h
    · rw [hpos7]; intro v hv; simp at hv; subst hv
      rw [hV6.created]; exact hc6
  have hV7 : V cl n S7 := hV6.mkN (Or.inl ⟨rfl, rfl, rfl⟩) hc6
  have hcn1 : c cl (n + 1) ≠ c cl n := fun h => by have := c_inj cl h; omega
  have l7c : S7.label (c cl n) = S4.label (c cl n) := by
    rw [mkN_label, if_neg (Ne.symm hcn1), l6]
  have l7n : S7.label (c cl (n + 1)) = {sC} := by rw [mkN_label, if_pos rfl]
  have l7g : S7.label (g cl n) = insert sF {sG} := by
    rw [mkN_label, if_neg (fun h => g_ne_c cl h), lab_self, hl5g]
  have hV7' : V cl (n + 1) S7 := hV7.succ (mkN_alive.2 (Or.inr rfl))
    (mkN_alive.2 (Or.inl (show g cl n ∈ S6.alive from hg5)))
    (by rw [l7c, l4]; simp) (by rw [l7c, l4]; simp) (by rw [l7c, l4]; simp) (by rw [l7c, l4]; simp)
    (by rw [l7n]; simp) (by rw [l7g]; simp) (by rw [l7g]; simp)
  refine ⟨S7, ?_, ⟨hV7', ?_, by rw [l7n]; simp, ?_, ?_⟩⟩
  · exact .tail (.tail (.tail (.tail (.tail (.tail (.single st1) st2) st3) st4) st5) st6) st7
  · intro s hs; rw [l7n] at hs; simp at hs; exact Or.inr hs
  · intro h
    rcases hV7.alive _ h with ⟨m, hm, he⟩ | ⟨m, -, he⟩
    · have := c_inj cl he; omega
    · exact g_ne_c cl he.symm
  · intro h
    rcases hV7.alive _ h with ⟨m, -, he⟩ | ⟨m, hm, he⟩
    · exact g_ne_c cl he
    · have := g_inj cl he; omega

theorem start : Ph cl 0 (NS.init aW [0]) := by
  have ha : ∀ v, v ∈ (NS.init aW [0]).alive ↔ v = c cl 0 := by
    intro v; simp [NS.init, c, indPos]
  have hl : ∀ v, (NS.init aW [0]).label v = if v = c cl 0 then {sN, sC} else ∅ := by
    intro v
    by_cases h : v = c cl 0
    · subst h; simp [NS.init, aW, c, indPos, sN, sC]
    · rw [if_neg h]
      ext s; simp [NS.init, aW, c, indPos] at h ⊢
      exact ⟨fun h' => absurd h'.symm h, fun h' => absurd h'.symm h⟩
  have hc1 : ∀ m, c cl (m + 1) ∉ (NS.init aW [0]).alive := fun m h => by
    have := c_inj cl ((ha _).1 h); omega
  have hg : ∀ m, g cl m ∉ (NS.init aW [0]).alive := fun m h => g_ne_c cl ((ha _).1 h)
  refine ⟨⟨fun v hv => Or.inl ⟨0, by omega, (ha v).1 hv⟩, fun v => by simp [NS.init],
    fun m hm => absurd hm (by omega), (ha _).2 rfl, (ha _).2 rfl, ?_, ?_,
    fun m r hr => by simp [NS.init] at hr, fun m r hr => by simp [NS.init] at hr,
    fun m h => absurd h (hc1 m), fun m h => absurd h (hg m),
    fun u v => by simp [NS.init, aW], by simp [NS.init, aW]⟩, ?_, ?_, hc1 0, hg 0⟩
  · intro v s hs; rw [hl] at hs; split_ifs at hs
    · simp at hs; rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · simp at hs
  · intro m hs; rw [hl] at hs; split_ifs at hs
    · simp at hs; rcases hs with h | h <;> simp [sG, sN, sC] at h
    · simp at hs
  · intro s hs; rw [hl, if_pos rfl] at hs; simpa using hs
  · rw [hl, if_pos rfl]; simp

end Run

end KWeakEx

open KWeakEx

/-- **The weaker scheduler loses termination.**  With Konclude's ancestor
test as the blocking (`nkB`, which blocks at least what the test blocks,
`nkB_anc`), the port search whose generating rule only needs the ancestors
quiet up to pending `≤` merges has an infinite run from the initial state of
the ABox `a : C` for `C ⊑ F ⊓ ∃R.C ⊓ ∃R⁻.G ⊓ ≤1 R⁻.F`, `G ⊑ F`, for every
closure list. -/
theorem kportNW_not_acc (cl : List XS) :
    ¬ Acc (fun S' S => BNextC tW (KPStepNW (nkB tW) tW cl) S S') (NS.init aW [0]) := by
  suffices h : ∀ S, Acc (Relation.TransGen fun S' S => Nx cl S S') S → ∀ n, ¬ Ph cl n S by
    intro hA
    exact h _ hA.transGen 0 start
  intro S hA
  induction hA with
  | intro S _ ih =>
      intro n hP
      obtain ⟨S', hS', hP'⟩ := round hP
      exact ih S' (Relation.transGen_swap.2 hS') (n + 1) hP'

end ContextCalculus.KoncludeHT
