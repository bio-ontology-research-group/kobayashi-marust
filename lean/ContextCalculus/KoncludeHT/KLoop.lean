import ContextCalculus.KoncludeHT.QSearch

/-!
# A search that blocks only by Konclude's optimized test need not terminate

`KStep` is the SHIQ rule relation `QStep` with one change: a node is blocked
only when Konclude's optimized subset test (`KTest`, B1–B5) holds against a
proper ancestor; pairwise blocking is not used.  No rule priorities are
imposed.

The witness (the paper example, `tests/konclude-ht-blocking/b1.ofn`):
TBox `C ⊑ ≥2 R.C`, `C ⊑ ∃Q.C`, `Q ⊑ R`, root label `{C}`.  The run fires the
two terminology rules at every new node and then `∃Q.C`, never `≥2 R.C`.
Every node of the resulting `Q`-chain carries `≥2 R.C`, but `KTest` fails
for every ancestor candidate: the c-path at `KB5` (the predecessor has
`≥2 R.C` and the node is an `R`-neighbour with `C` and without `¬C`), the
a-path at `KB4` (the candidate has one `R`-child, not two, and the node's
edge `Q⁻` is not below `R`).  So no node is ever blocked and the run is
infinite (`kNext_not_acc`).

The port avoids this run by its priorities (`≥` before `∃` at a node); see
`KPrio.lean` for the priority-respecting search.
-/

namespace ContextCalculus.KoncludeHT

namespace QS

variable (S : QS)

/-- `y` is blocked by its proper ancestor `w` by Konclude's test only. -/
def KBlockedBy (T : XTerm) (y w : QNode) : Prop :=
  w <+: y.dropLast ∧ w ≠ [] ∧ y ≠ [] ∧ KTest T S.toQG0 y.dropLast (y.getLast?.getD 0) w

def KDBlk (T : XTerm) (y : QNode) : Prop := ∃ w, S.KBlockedBy T y w
def KBlk (T : XTerm) (y : QNode) : Prop := ∃ z, z <+: y ∧ S.KDBlk T z
def KInd (T : XTerm) (y : QNode) : Prop := ∃ z, z <+: y ∧ z ≠ y ∧ S.KDBlk T z

end QS

open QS

/-- The SHIQ rule relation with blocking by Konclude's optimized test only
(no pairwise blocking, no rule priorities). -/
inductive KStep (T : XTerm) (cl : List XS) (S : QS) : List QS → Prop
  | not {x s p} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x → s.notPart = some p →
      p ∉ S.label x → KStep T cl S [S.addLabel x p]
  | and {x s p q} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x → s.andParts = some (p, q) →
      p ∉ S.label x → KStep T cl S [S.addLabel x p]
  | and₂ {x s p q} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x → s.andParts = some (p, q) →
      q ∉ S.label x → KStep T cl S [S.addLabel x q]
  | or {x s p q} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x → s.orParts = some (p, q) →
      p ∉ S.label x → q ∉ S.label x → KStep T cl S [S.addLabel x p, S.addLabel x q]
  | all {x y s f r} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x → s.allFiller = some (r, f) →
      S.Nbr T.rias x r y → f ∉ S.label y → KStep T cl S [S.addLabel y f]
  | allTrans {x y s f R Q} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x →
      s.allFiller = some (Q, f) → R.name ∈ T.trans → SubRole T.rias R Q → S.Nbr T.rias x R y →
      s.retarget R ∉ S.label y → KStep T cl S [S.addLabel y (s.retarget R)]
  | rule {x} {ρ : XLRule} : x ∈ S.alive → ¬ S.KInd T x → ρ ∈ T.rules →
      (∀ t ∈ ρ.trig, t ∈ S.label x) → ρ.cons ∉ S.label x → KStep T cl S [S.addLabel x ρ.cons]
  | domain {x y} {δ : XDomainRule} : x ∈ S.alive → ¬ S.KInd T x → δ ∈ T.domains →
      S.Nbr T.rias x δ.role y → δ.cons ∉ S.label x → KStep T cl S [S.addLabel x δ.cons]
  | choose {x y s n r c} : x ∈ S.alive → ¬ S.KInd T x → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∉ S.label y →
      (⟨c, true⟩ : XS) ∉ S.label y →
      KStep T cl S [S.addLabel y ⟨c, false⟩, S.addLabel y ⟨c, true⟩]
  | gen {x s n r f} : x ∈ S.alive → ¬ S.KBlk T x → s ∈ S.label x → s.genPart = some (n, r, f) →
      ¬ S.Req T.rias x n r f → (∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) →
      KStep T cl S [S.gen x (cl.idxOf s) n r f]
  | merge {x s n r c} {ys : List QNode} {Gs : List QS} : x ∈ S.alive → ¬ S.KInd T x →
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z → (∃ k, y = x ++ [k]) →
        S.merge x y z ∈ Gs) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ (∃ k, y = x ++ [k]) ∧
        S' = S.merge x y z) →
      KStep T cl S Gs

/-- One step of some branch. -/
def KNext (T : XTerm) (cl : List XS) (S S' : QS) : Prop := ∃ Gs, KStep T cl S Gs ∧ S' ∈ Gs

namespace KLoopEx

/-- `R`, `Q` and `C`. -/
def rR : Role := ⟨0, false⟩
def rQ : Role := ⟨1, false⟩
def sC : XS := ⟨.atom 0, false⟩
def sGe : XS := ⟨.atLeast 2 rR (.atom 0), false⟩
def sEx : XS := ⟨.some rQ (.atom 0), false⟩
def sNC : XS := ⟨.atom 0, true⟩

/-- `C ⊑ ≥2 R.C`, `C ⊑ ∃Q.C`, `Q ⊑ R`. -/
def tK : XTerm := ⟨[⟨[sC], sGe⟩, ⟨[sC], sEx⟩], [], [⟨rQ, rR⟩], [], []⟩

theorem sub_QR : SubRole tK.rias rQ rR :=
  SubRole.step (SubRole.refl _) (Or.inl (by simp [tK]))

/-- From `Q⁻` the hierarchy reaches only `Q⁻` and `R⁻`. -/
theorem sub_Qinv {r t : Role} (h : SubRole tK.rias r t) (hr : r = rQ.inverse) :
    t = rQ.inverse ∨ t = rR.inverse := by
  induction h with
  | refl => exact Or.inl hr
  | @step s t _ hst ih =>
      rcases t with ⟨tn, ti⟩
      rcases ih with rfl | rfl <;> cases ti <;> simp [tK, rQ, rR, Role.inverse] at hst ⊢ <;> omega

theorem not_sub_QinvR : ¬ SubRole tK.rias rQ.inverse rR := by
  intro h; rcases sub_Qinv h rfl with h | h <;> simp [rQ, rR, Role.inverse] at h

theorem not_sub_QinvQ : ¬ SubRole tK.rias rQ.inverse rQ := by
  intro h; rcases sub_Qinv h rfl with h | h <;> simp [rQ, rR, Role.inverse] at h

section
variable (cl : List XS)

/-- The child index of the generated `Q`-successor. -/
def pK : Nat := Nat.pair (cl.idxOf sEx) 0

/-- The chain node at depth `m`. -/
def xs (m : Nat) : QNode := List.replicate m (pK cl)

theorem xs_length (m : Nat) : (xs cl m).length = m := by simp [xs]

theorem xs_succ (m : Nat) : xs cl (m + 1) = xs cl m ++ [pK cl] := by
  simp [xs, List.replicate_succ']

theorem xs_inj {a b : Nat} (h : xs cl a = xs cl b) : a = b := by
  have := congrArg List.length h; simpa [xs_length] using this

theorem prefix_xs {z : QNode} {m : Nat} (h : z <+: xs cl m) : z = xs cl z.length ∧ z.length ≤ m := by
  have hl := h.length_le
  rw [xs_length] at hl
  refine ⟨?_, hl⟩
  rw [List.prefix_iff_eq_take.1 h]
  simp [xs, List.take_replicate, Nat.min_eq_left hl]

/-- The invariant of the run's states with the chain up to depth `n`. -/
structure W (n : Nat) (S : QS) : Prop where
  alive : ∀ v, v ∈ S.alive ↔ ∃ m ≤ n, v = xs cl m
  ge : ∀ m < n, sGe ∈ S.label (xs cl m)
  noNC : ∀ v ∈ S.alive, sNC ∉ S.label v
  hasQ : ∀ v ∈ S.alive, v ≠ [] → rQ ∈ S.erole v
  onlyQ : ∀ v ∈ S.alive, ∀ r ∈ S.erole v, r = rQ

theorem len1 {ys : List QNode} {a : QNode} (hnd : ys.Nodup) (h : ∀ z ∈ ys, z = a) :
    ys.length ≤ 1 := by
  have := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [this] at hnd
  exact List.nodup_replicate.1 hnd

/-- In a state of the run, no alive node is blocked by Konclude's test. -/
theorem not_kdblk {n : Nat} {S : QS} (hW : W cl n S) {y : QNode} (hy : y ∈ S.alive) :
    ¬ S.KDBlk tK y := by
  rintro ⟨w, hpre, hw0, hy0, hB1, -, hpath⟩
  obtain ⟨i, hi, rfl⟩ := (hW.alive y).1 hy
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    cases i with
    | zero => exact absurd rfl hy0
    | succ i' => exact ⟨i', rfl⟩
  have hdl : (xs cl (i + 1)).dropLast = xs cl i := by rw [xs_succ]; simp
  have hlast : (xs cl (i + 1)).getLast?.getD 0 = pK cl := by rw [xs_succ]; simp
  rw [hdl, hlast] at hpath
  rw [hdl] at hpre
  obtain ⟨hw, hwl⟩ := prefix_xs cl hpre
  set j := w.length
  have hj0 : j ≠ 0 := fun h => hw0 (List.length_eq_zero_iff.1 h)
  have hxi : xs cl i ∈ S.alive := (hW.alive _).2 ⟨i, by omega, rfl⟩
  have hyi : xs cl i ++ [pK cl] ∈ S.alive := by rw [← xs_succ]; exact hy
  rcases hpath with ⟨-, h5⟩ | ⟨-, h4⟩
  · -- c-path: `KB5` at the predecessor
    have hnb : S.toQG0.Nbr tK.rias (xs cl i) rR (xs cl i ++ [pK cl]) :=
      ⟨hxi, hyi, Or.inl ⟨pK cl, rfl, rQ, hW.hasQ _ hyi (by simp), sub_QR⟩⟩
    have := h5 sGe (hW.ge i (by omega)) 2 rR sC (by rfl) le_rfl hnb
    exact hW.noNC _ hyi (by simpa [sC, sNC, XS.flip] using this)
  · -- a-path: `KB4` at the candidate
    have hwa : w ∈ S.alive := (hW.alive _).2 ⟨j, by omega, hw⟩
    rcases h4 sGe (by rw [hw]; exact hW.ge j (by omega)) 2 rR sC (by rfl) with
      ⟨r', hr', hsub, -⟩ | ⟨ys, hnd, hlen, hz⟩
    · rw [hW.onlyQ _ hyi r' hr'] at hsub; exact not_sub_QinvR hsub
    · have : ys.length ≤ 1 := by
        refine len1 hnd (a := xs cl (j + 1)) fun z hz' => ?_
        obtain ⟨⟨hzn, k, rfl, -⟩, -⟩ := hz z hz'
        obtain ⟨m, -, hm⟩ := (hW.alive _).1 hzn
        have hl := congrArg List.length hm
        simp only [List.length_append, xs_length, List.length_singleton] at hl
        rw [hm, ← hl]
      omega

theorem not_kblk {n : Nat} {S : QS} (hW : W cl n S) (_h0 : ∀ x k, x ++ [k] ∈ S.alive → x ∈ S.alive)
    {y : QNode} (hy : y ∈ S.alive) : ¬ S.KBlk tK y := by
  rintro ⟨z, hz, hd⟩
  obtain ⟨m, _, rfl⟩ := (hW.alive y).1 hy
  obtain ⟨hz', hl⟩ := prefix_xs cl hz
  have : z ∈ S.alive := by rw [hz']; exact (hW.alive _).2 ⟨_, by omega, rfl⟩
  exact not_kdblk cl hW this hd

theorem not_kind {n : Nat} {S : QS} (hW : W cl n S) (h0 : ∀ x k, x ++ [k] ∈ S.alive → x ∈ S.alive)
    {y : QNode} (hy : y ∈ S.alive) : ¬ S.KInd tK y :=
  fun ⟨z, hz, _, hd⟩ => not_kblk cl hW h0 hy ⟨z, hz, hd⟩

/-- The states at which the run fires `∃Q.C` at the deepest node `xs n`. -/
structure P (n : Nat) (S : QS) : Prop where
  alive : ∀ v, v ∈ S.alive ↔ ∃ m ≤ n, v = xs cl m
  created : ∀ v ∈ S.created, ∃ m ≤ n, v = xs cl m
  ge : ∀ m ≤ n, sGe ∈ S.label (xs cl m)
  ex : sEx ∈ S.label (xs cl n)
  noNC : ∀ v ∈ S.alive, sNC ∉ S.label v
  hasQ : ∀ v ∈ S.alive, v ≠ [] → rQ ∈ S.erole v
  onlyQ : ∀ v ∈ S.alive, ∀ r ∈ S.erole v, r = rQ

theorem tree_of {n : Nat} {S : QS} (h : ∀ v, v ∈ S.alive ↔ ∃ m ≤ n, v = xs cl m) :
    ∀ x k, x ++ [k] ∈ S.alive → x ∈ S.alive := by
  intro x k hx
  obtain ⟨m, hm, he⟩ := (h _).1 hx
  have hp : x <+: xs cl m := ⟨[k], he⟩
  obtain ⟨hx', hl⟩ := prefix_xs cl hp
  rw [hx']; exact (h _).2 ⟨_, by omega, rfl⟩

theorem P.toW {n : Nat} {S : QS} (h : P cl n S) : W cl n S :=
  ⟨h.alive, fun m hm => h.ge m (by omega), h.noNC, h.hasQ, h.onlyQ⟩

theorem sGe_ne : sGe ≠ sNC := by decide
theorem sEx_ne : sEx ≠ sNC := by decide
theorem sC_ne : sC ≠ sNC := by decide

theorem W.addLabel {n : Nat} {S : QS} (h : W cl n S) {x : QNode} {s : XS} (hs : s ≠ sNC) :
    W cl n (S.addLabel x s) := by
  refine ⟨h.alive, fun m hm => ?_, fun v hv => ?_, h.hasQ, h.onlyQ⟩
  · by_cases hv : xs cl m = x
    · subst hv; simp [QS.addLabel, h.ge m hm]
    · simp [QS.addLabel, Function.update_of_ne hv, h.ge m hm]
  · by_cases hvx : v = x
    · subst hvx; simp [QS.addLabel, Ne.symm hs, h.noNC v hv]
    · simp [QS.addLabel, Function.update_of_ne hvx, h.noNC v hv]

/-- One round: `∃Q.C` at the deepest node, then the two terminology rules at
the new node. -/
theorem round {n : Nat} {S : QS} (hP : P cl n S) :
    ∃ S', Relation.TransGen (KNext tK cl) S S' ∧ P cl (n + 1) S' := by
  classical
  have hW := hP.toW
  have htree := tree_of cl hP.alive
  have hxn : xs cl n ∈ S.alive := (hP.alive _).2 ⟨n, le_rfl, rfl⟩
  have hgp : QS.genPos (xs cl n) (cl.idxOf sEx) 1 = [xs cl (n + 1)] := by
    simp [QS.genPos, xs_succ, pK]
  have hfresh : xs cl (n + 1) ∉ S.created := by
    intro h; obtain ⟨m, hm, he⟩ := hP.created _ h; have := xs_inj cl he; omega
  -- the generating step
  set S1 := S.gen (xs cl n) (cl.idxOf sEx) 1 rQ sC
  have hnreq : ¬ S.Req tK.rias (xs cl n) 1 rQ sC := by
    rintro ⟨zs, -, hlen, hz, -⟩
    obtain ⟨z, hzm⟩ : ∃ z, z ∈ zs := List.exists_mem_of_length_pos (by omega)
    obtain ⟨⟨-, hza, ⟨k, rfl, -⟩ | ⟨k, he, r', hr', hsub⟩⟩, -⟩ := hz z hzm
    · obtain ⟨m, hm, he⟩ := (hP.alive _).1 hza
      have := congrArg List.length he
      simp [xs_length] at this; omega
    · rw [hP.onlyQ _ hxn r' hr'] at hsub; exact not_sub_QinvQ hsub
  have hgen : KStep tK cl S [S1] := by
    have := KStep.gen (T := tK) (cl := cl) (S := S) (x := xs cl n) (s := sEx) (n := 1)
      (r := rQ) (f := sC) hxn (not_kblk cl hW htree hxn) hP.ex (by rfl) hnreq
      (by rw [hgp]; simpa using hfresh)
    exact this
  have hmem1 : ∀ v, v ∈ QS.genPos (xs cl n) (cl.idxOf sEx) 1 ↔ v = xs cl (n + 1) := by
    intro v; rw [hgp]; simp
  have a1 : ∀ v, v ∈ S1.alive ↔ ∃ m ≤ n + 1, v = xs cl m := by
    intro v
    simp only [S1, QS.gen, Finset.mem_union, List.mem_toFinset, hmem1, hP.alive]
    constructor
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact Or.inl ⟨m, by omega, rfl⟩
      · exact Or.inr (by rw [show m = n + 1 by omega])
  have hne : ∀ m ≤ n, xs cl m ≠ xs cl (n + 1) := fun m hm h => by have := xs_inj cl h; omega
  have l1 : ∀ m ≤ n, S1.label (xs cl m) = S.label (xs cl m) := by
    intro m hm; simp [S1, QS.gen, hmem1, hne m hm]
  have l1n : S1.label (xs cl (n + 1)) = {sC} := by simp [S1, QS.gen, hmem1]
  have e1 : ∀ m ≤ n, S1.erole (xs cl m) = S.erole (xs cl m) := by
    intro m hm; simp [S1, QS.gen, hmem1, hne m hm]
  have e1n : S1.erole (xs cl (n + 1)) = {rQ} := by simp [S1, QS.gen, hmem1]
  have c1 : ∀ v ∈ S1.created, ∃ m ≤ n + 1, v = xs cl m := by
    intro v hv
    simp only [S1, QS.gen, Finset.mem_union, List.mem_toFinset, hmem1] at hv
    rcases hv with hv | rfl
    · obtain ⟨m, hm, rfl⟩ := hP.created v hv; exact ⟨m, by omega, rfl⟩
    · exact ⟨n + 1, le_rfl, rfl⟩
  have hW1 : W cl (n + 1) S1 := by
    refine ⟨a1, fun m hm => by rw [l1 m (by omega)]; exact hP.ge m (by omega), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨m, hm, rfl⟩ := (a1 v).1 hv
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · rw [l1 m (by omega)]; exact hP.noNC _ ((hP.alive _).2 ⟨m, by omega, rfl⟩)
      · rw [show m = n + 1 by omega, l1n]; simp [sC, sNC]
    · intro v hv hv0
      obtain ⟨m, hm, rfl⟩ := (a1 v).1 hv
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · rw [e1 m (by omega)]; exact hP.hasQ _ ((hP.alive _).2 ⟨m, by omega, rfl⟩) hv0
      · rw [show m = n + 1 by omega, e1n]; simp
    · intro v hv r hr
      obtain ⟨m, hm, rfl⟩ := (a1 v).1 hv
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · rw [e1 m (by omega)] at hr; exact hP.onlyQ _ ((hP.alive _).2 ⟨m, by omega, rfl⟩) r hr
      · rw [show m = n + 1 by omega, e1n] at hr; simpa using hr
  have htree1 := tree_of cl a1
  have hy1 : xs cl (n + 1) ∈ S1.alive := (a1 _).2 ⟨n + 1, le_rfl, rfl⟩
  -- the two terminology rules at the new node
  set S2 := S1.addLabel (xs cl (n + 1)) sGe
  have hS2 : KStep tK cl S1 [S2] :=
    KStep.rule (ρ := ⟨[sC], sGe⟩) hy1 (not_kind cl hW1 htree1 hy1) (by simp [tK])
      (by simp [l1n]) (by rw [l1n]; decide)
  have hW2 : W cl (n + 1) S2 := hW1.addLabel cl sGe_ne
  have hy2 : xs cl (n + 1) ∈ S2.alive := hy1
  have l2n : S2.label (xs cl (n + 1)) = {sGe, sC} := by simp [S2, QS.addLabel, l1n]
  set S3 := S2.addLabel (xs cl (n + 1)) sEx
  have hS3 : KStep tK cl S2 [S3] :=
    KStep.rule (ρ := ⟨[sC], sEx⟩) hy2 (not_kind cl hW2 (tree_of cl hW2.alive) hy2)
      (by simp [tK]) (by simp [l2n]) (by rw [l2n]; decide)
  have hW3 : W cl (n + 1) S3 := hW2.addLabel cl sEx_ne
  have l3n : S3.label (xs cl (n + 1)) = {sEx, sGe, sC} := by simp [S3, QS.addLabel, l2n]
  refine ⟨S3, ?_, ?_⟩
  · exact Relation.TransGen.tail (Relation.TransGen.tail
      (Relation.TransGen.single ⟨_, hgen, List.mem_singleton_self _⟩)
      ⟨_, hS2, List.mem_singleton_self _⟩) ⟨_, hS3, List.mem_singleton_self _⟩
  · refine ⟨hW3.alive, c1, fun m hm => ?_, by rw [l3n]; simp, hW3.noNC, hW3.hasQ, hW3.onlyQ⟩
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · exact hW3.ge m h
    · rw [show m = n + 1 by omega, l3n]; simp

/-- The first two steps: the terminology rules at the root. -/
theorem start : ∃ S', Relation.TransGen (KNext tK cl) (QS.init {sC}) S' ∧ P cl 0 S' := by
  classical
  set S0 := QS.init {sC}
  have a0 : ∀ v, v ∈ S0.alive ↔ ∃ m ≤ 0, v = xs cl m := by
    intro v; simp [S0, QS.init, xs]
  have hW0 : W cl 0 S0 :=
    ⟨a0, fun m hm => absurd hm (by omega), by
      intro v hv; rw [(by simpa [S0, QS.init] using hv : v = [])]; simp [S0, QS.init, sC, sNC],
      fun v hv hv0 => absurd (by simpa [S0, QS.init] using hv) hv0,
      fun v _ r hr => by simp [S0, QS.init] at hr⟩
  have hr : ([] : QNode) ∈ S0.alive := by simp [S0, QS.init]
  have l0 : S0.label [] = {sC} := by simp [S0, QS.init]
  set S1 := S0.addLabel [] sGe
  have hS1 : KStep tK cl S0 [S1] :=
    KStep.rule (ρ := ⟨[sC], sGe⟩) hr (not_kind cl hW0 (tree_of cl a0) hr) (by simp [tK])
      (by simp [l0]) (by rw [l0]; decide)
  have hW1 : W cl 0 S1 := hW0.addLabel cl sGe_ne
  have l1 : S1.label [] = {sGe, sC} := by simp [S1, QS.addLabel, l0]
  set S2 := S1.addLabel [] sEx
  have hS2 : KStep tK cl S1 [S2] :=
    KStep.rule (ρ := ⟨[sC], sEx⟩) hr (not_kind cl hW1 (tree_of cl hW1.alive) hr)
      (by simp [tK]) (by simp [l1]) (by rw [l1]; decide)
  have hW2 : W cl 0 S2 := hW1.addLabel cl sEx_ne
  have l2 : S2.label [] = {sEx, sGe, sC} := by simp [S2, QS.addLabel, l1]
  refine ⟨S2, Relation.TransGen.tail (Relation.TransGen.single ⟨_, hS1, List.mem_singleton_self _⟩)
    ⟨_, hS2, List.mem_singleton_self _⟩, hW2.alive, ?_, ?_, ?_, hW2.noNC, hW2.hasQ, hW2.onlyQ⟩
  · intro v hv
    have : v = [] := by simpa [S2, S1, S0, QS.addLabel, QS.init] using hv
    exact ⟨0, le_rfl, by simp [this, xs]⟩
  · intro m hm
    rw [show m = 0 by omega, show xs cl 0 = [] from rfl, l2]; simp
  · rw [show xs cl 0 = [] from rfl, l2]; simp

end

end KLoopEx

open KLoopEx

/-- **A search that blocks only by Konclude's optimized test, without rule
priorities, has an infinite run** on `C ⊑ ≥2 R.C ⊓ ∃Q.C`, `Q ⊑ R` from the
root label `{C}`, for every closure list. -/
theorem kNext_not_acc (cl : List XS) :
    ¬ Acc (fun S' S => KNext tK cl S S') (QS.init {sC}) := by
  suffices h : ∀ S, Acc (Relation.TransGen fun S' S => KNext tK cl S S') S → ∀ n, ¬ P cl n S by
    intro hA
    obtain ⟨S', hS', hP⟩ := start cl
    exact h S' (hA.transGen.inv (Relation.transGen_swap.2 hS')) 0 hP
  intro S hA
  induction hA with
  | intro S _ ih =>
      intro n hP
      obtain ⟨S', hS', hP'⟩ := round cl hP
      exact ih S' (Relation.transGen_swap.2 hS') (n + 1) hP'

end ContextCalculus.KoncludeHT
