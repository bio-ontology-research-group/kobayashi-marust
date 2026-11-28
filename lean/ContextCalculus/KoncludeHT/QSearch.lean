import ContextCalculus.KoncludeHT.QClassify
import ContextCalculus.KoncludeHT.QKTest
import Mathlib.Data.Nat.Pairing

/-!
# The SHIQ search: rules with merging and pruning

States are completion trees over path-named positions.  `alive` are the
current nodes; `created` are all positions ever used.  A generating rule
(`∃` or `≥ n`) at `x` for the descriptor with closure index `k` creates the
positions `x ++ [pair k i]`, `i < n`; positions are never reused, so a
merged-away or pruned node never comes back.  The `≤` rule merges a child
`y` of `x` into another `R`-neighbour `z` (a sibling, or the parent of `x`),
moving labels, incoming edge roles and inequalities, and prunes the subtree
of `y` (`applyATMOSTRule`/`mergeIndividualNodes` of the port).  Blocking is
pairwise ancestor blocking computed from labels.

This file: the state, the rules, blocking, and soundness of refutation.
-/

namespace ContextCalculus.KoncludeHT

structure QS where
  alive : Finset QNode
  created : Finset QNode
  label : QNode → Finset XS
  erole : QNode → Finset Role
  neq : Finset (QNode × QNode)

namespace QS

variable (H : List RIA) (S : QS)

def Nbr (x : QNode) (r : Role) (y : QNode) : Prop :=
  x ∈ S.alive ∧ y ∈ S.alive ∧
    ((∃ k, y = x ++ [k] ∧ ∃ r' ∈ S.erole y, SubRole H r' r) ∨
     (∃ k, x = y ++ [k] ∧ ∃ r' ∈ S.erole x, SubRole H r'.inverse r))

def Neq (y z : QNode) : Prop := (y, z) ∈ S.neq ∨ (z, y) ∈ S.neq

/-- The graph view of a state used by the blocking test. -/
def toQG0 : QGraph := ⟨S.alive, S.label, S.erole, fun _ => False, id⟩

/-- `y` is directly blocked by its proper ancestor `w`: pairwise blocking, or
Konclude's optimized blocking test (`KTest`) on the current state. -/
def BlockedBy (T : XTerm) (y w : QNode) : Prop :=
  w <+: y.dropLast ∧ w ≠ [] ∧ y ≠ [] ∧
    ((S.label w = S.label y ∧ S.label w.dropLast = S.label y.dropLast ∧ S.erole w = S.erole y) ∨
      KTest T S.toQG0 y.dropLast (y.getLast?.getD 0) w)

def DBlk (T : XTerm) (y : QNode) : Prop := ∃ w, S.BlockedBy T y w
def Blk (T : XTerm) (y : QNode) : Prop := ∃ z, z <+: y ∧ S.DBlk T z
def Ind (T : XTerm) (y : QNode) : Prop := ∃ z, z <+: y ∧ z ≠ y ∧ S.DBlk T z

noncomputable def rep (T : XTerm) (y : QNode) : QNode := by
  classical
  exact if h : S.DBlk T y then Classical.choose h else y

/-- The requirement of a generating descriptor: `n` pairwise unequal
`r`-neighbours carrying `f`. -/
def Req (x : QNode) (n : Nat) (r : Role) (f : XS) : Prop :=
  ∃ zs : List QNode, zs.Nodup ∧ zs.length = n ∧ (∀ z ∈ zs, S.Nbr H x r z ∧ f ∈ S.label z) ∧
    ∀ y ∈ zs, ∀ z ∈ zs, y ≠ z → S.Neq y z

def Clash : Prop :=
  ∃ x ∈ S.alive,
    (∃ c, (⟨c, false⟩ : XS) ∈ S.label x ∧ (⟨c, true⟩ : XS) ∈ S.label x) ∨
    (⟨.bottom, false⟩ : XS) ∈ S.label x ∨ (⟨.top, true⟩ : XS) ∈ S.label x ∨
    (∃ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∈ S.label x) ∨ (x, x) ∈ S.neq ∨
    (∃ s ∈ S.label x, ∃ n r c, s.atMostPart = some (n, r, c) ∧ ∃ ys : List QNode, ys.Nodup ∧
      ys.length = n + 1 ∧ (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → S.Neq y z) ∧
      ∀ y ∈ ys, S.Nbr H x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y)

def addLabel (x : QNode) (s : XS) : QS :=
  { S with label := Function.update S.label x (insert s (S.label x)) }

/-- Generated positions. -/
def genPos (x : QNode) (k n : Nat) : List QNode := (List.range n).map fun i => x ++ [Nat.pair k i]

def gen (x : QNode) (k n : Nat) (r : Role) (f : XS) : QS where
  alive := S.alive ∪ (genPos x k n).toFinset
  created := S.created ∪ (genPos x k n).toFinset
  label v := if v ∈ genPos x k n then {f} else S.label v
  erole v := if v ∈ genPos x k n then {r} else S.erole v
  neq := S.neq ∪ ((genPos x k n).toFinset ×ˢ (genPos x k n).toFinset).filter (fun p => p.1 ≠ p.2)

/-- Merge the child `y` of `w` into `z` (a sibling, or the parent of `w`) and
prune the subtree of `y`. -/
def merge (w y z : QNode) : QS where
  alive := S.alive.filter fun v => ¬ y <+: v
  created := S.created
  label := Function.update S.label z (S.label z ∪ S.label y)
  erole := if z.dropLast = w then Function.update S.erole z (S.erole z ∪ S.erole y)
    else Function.update S.erole w (S.erole w ∪ (S.erole y).image Role.inverse)
  neq := S.neq ∪ (S.neq.filter (·.1 = y)).image (fun p => (z, p.2)) ∪
    (S.neq.filter (·.2 = y)).image (fun p => (p.1, z))

end QS


open QS

/-- The SHIQ rule relation.  Generating rules need an unblocked node, the
others a node that is not indirectly blocked. -/
inductive QStep (T : XTerm) (cl : List XS) (S : QS) : List QS → Prop
  | not {x s p} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x → s.notPart = some p →
      p ∉ S.label x → QStep T cl S [S.addLabel x p]
  | and {x s p q} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x → s.andParts = some (p, q) →
      p ∉ S.label x → QStep T cl S [S.addLabel x p]
  | and₂ {x s p q} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x → s.andParts = some (p, q) →
      q ∉ S.label x → QStep T cl S [S.addLabel x q]
  | or {x s p q} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x → s.orParts = some (p, q) →
      p ∉ S.label x → q ∉ S.label x → QStep T cl S [S.addLabel x p, S.addLabel x q]
  | all {x y s f r} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x → s.allFiller = some (r, f) →
      S.Nbr T.rias x r y → f ∉ S.label y → QStep T cl S [S.addLabel y f]
  | allTrans {x y s f R Q} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x →
      s.allFiller = some (Q, f) → R.name ∈ T.trans → SubRole T.rias R Q → S.Nbr T.rias x R y →
      s.retarget R ∉ S.label y → QStep T cl S [S.addLabel y (s.retarget R)]
  | rule {x} {ρ : XLRule} : x ∈ S.alive → ¬ S.Ind T x → ρ ∈ T.rules →
      (∀ t ∈ ρ.trig, t ∈ S.label x) → ρ.cons ∉ S.label x → QStep T cl S [S.addLabel x ρ.cons]
  | domain {x y} {δ : XDomainRule} : x ∈ S.alive → ¬ S.Ind T x → δ ∈ T.domains →
      S.Nbr T.rias x δ.role y → δ.cons ∉ S.label x → QStep T cl S [S.addLabel x δ.cons]
  | choose {x y s n r c} : x ∈ S.alive → ¬ S.Ind T x → s ∈ S.label x →
      s.atMostPart = some (n, r, c) → S.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∉ S.label y →
      (⟨c, true⟩ : XS) ∉ S.label y →
      QStep T cl S [S.addLabel y ⟨c, false⟩, S.addLabel y ⟨c, true⟩]
  | gen {x s n r f} : x ∈ S.alive → ¬ S.Blk T x → s ∈ S.label x → s.genPart = some (n, r, f) →
      ¬ S.Req T.rias x n r f → (∀ v ∈ QS.genPos x (cl.idxOf s) n, v ∉ S.created) →
      QStep T cl S [S.gen x (cl.idxOf s) n r f]
  | merge {x s n r c} {ys : List QNode} {Gs : List QS} : x ∈ S.alive → ¬ S.Ind T x →
      s ∈ S.label x → s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, S.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ S.label y) →
      (∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ S.Neq y z → (∃ k, y = x ++ [k]) →
        S.merge x y z ∈ Gs) →
      (∀ S' ∈ Gs, ∃ y ∈ ys, ∃ z ∈ ys, y ≠ z ∧ ¬ S.Neq y z ∧ (∃ k, y = x ++ [k]) ∧
        S' = S.merge x y z) →
      QStep T cl S Gs

inductive QCloses (T : XTerm) (cl : List XS) : QS → Prop
  | clash {S : QS} : S.Clash T.rias → QCloses T cl S
  | step {S : QS} {Gs : List QS} : QStep T cl S Gs → (∀ S' ∈ Gs, QCloses T cl S') →
      QCloses T cl S

def QS.init (L : Finset XS) : QS where
  alive := {[]}
  created := {[]}
  label v := if v = [] then L else ∅
  erole _ := ∅
  neq := ∅

/-! ## Soundness -/

namespace QS

theorem genPos_mem {x v : QNode} {k n : Nat} :
    v ∈ genPos x k n ↔ ∃ i < n, v = x ++ [Nat.pair k i] := by
  simp [genPos, eq_comm]

theorem genPos_nodup (x : QNode) (k n : Nat) : (genPos x k n).Nodup := by
  apply List.Nodup.map _ (List.nodup_range)
  intro i j h
  simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at h
  exact (Nat.pair_eq_pair.1 h).2

theorem genPos_length (x : QNode) (k n : Nat) : (genPos x k n).length = n := by simp [genPos]

theorem not_mem_genPos_self (x : QNode) (k n : Nat) : x ∉ genPos x k n := by
  rw [genPos_mem]; rintro ⟨i, _, h⟩; have := congrArg List.length h; simp at this

/-- The base invariant of every reachable state. -/
structure Inv0 (S : QS) : Prop where
  root : [] ∈ S.alive
  tree : ∀ x k, x ++ [k] ∈ S.alive → x ∈ S.alive
  aliveC : S.alive ⊆ S.created
  emptyL : ∀ v, v ∉ S.created → S.label v = ∅
  emptyE : ∀ v, v ∉ S.created → S.erole v = ∅
  neqC : ∀ p ∈ S.neq, p.1 ∈ S.created ∧ p.2 ∈ S.created

variable {D : Type}

def Realizes (S : QS) (I : XInterp D) (f : QNode → D) : Prop :=
  (∀ x ∈ S.alive, ∀ s ∈ S.label x, I.satS s (f x)) ∧
  (∀ x k, x ++ [k] ∈ S.alive → ∀ r ∈ S.erole (x ++ [k]), I.rel r (f x) (f (x ++ [k]))) ∧
  (∀ p ∈ S.neq, p.1 ∈ S.alive → p.2 ∈ S.alive → f p.1 ≠ f p.2)

variable {S : QS} {I : XInterp D} {f : QNode → D}

theorem Realizes.addLabel (hR : S.Realizes I f) {x : QNode} {s : XS} (hs : I.satS s (f x)) :
    (S.addLabel x s).Realizes I f := by
  refine ⟨?_, hR.2.1, hR.2.2⟩
  intro y hy t ht
  by_cases h : y = x
  · subst h
    simp only [QS.addLabel, Function.update_self, Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact hs
    · exact hR.1 y hy t ht
  · simp only [QS.addLabel, Function.update_of_ne h] at ht
    exact hR.1 y hy t ht

theorem Realizes.nbr {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a) (hR : S.Realizes I f)
    {x y : QNode} {r : Role} (h : S.Nbr H x r y) : I.rel r (f x) (f y) := by
  rcases h with ⟨_, hy, ⟨k, rfl, r', hr', hsub⟩ | ⟨k, rfl, r', hr', hsub⟩⟩
  · exact I.subRole_sound hH hsub _ _ (hR.2.1 x k hy r' hr')
  · rename_i hx
    exact I.subRole_sound hH hsub _ _ ((I.rel_inverse r' _ _).2 (hR.2.1 y k hx r' hr'))

theorem Realizes.gen (hR : S.Realizes I f) (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive)
    {k n : Nat} {r : Role} {fl : XS} (hfresh : ∀ v ∈ genPos x k n, v ∉ S.created)
    {ws : List D} (hws : ws.Nodup) (hlen : ws.length = n)
    (hw : ∀ w ∈ ws, I.rel r (f x) w ∧ I.satS fl w) :
    ∃ f', (S.gen x k n r fl).Realizes I f' ∧ ∀ v ∈ S.created, f' v = f v := by
  classical
  set ys := genPos x k n with hys
  have hyl : ws.length = ys.length := by rw [hlen, hys, genPos_length]
  let f' : QNode → D := fun v => if v ∈ ys then (ws[ys.idxOf v]?).getD (f x) else f v
  have hval : ∀ v (hv : v ∈ ys), f' v = ws[ys.idxOf v]'(hyl ▸ List.idxOf_lt_length_iff.2 hv) := by
    intro v hv
    simp only [f', if_pos hv, List.getElem?_eq_getElem (hyl ▸ List.idxOf_lt_length_iff.2 hv),
      Option.getD_some]
  have hmem : ∀ v ∈ ys, f' v ∈ ws := fun v hv => by rw [hval v hv]; exact List.getElem_mem _
  have hinj : ∀ v ∈ ys, ∀ v' ∈ ys, f' v = f' v' → v = v' := by
    intro v hv v' hv' heq
    rw [hval v hv, hval v' hv'] at heq
    have hidx := (List.Nodup.getElem_inj_iff hws).1 heq
    have h1 := List.getElem?_idxOf hv
    have h2 := List.getElem?_idxOf hv'
    rw [hidx, h2] at h1
    exact (Option.some.inj h1).symm
  have hold : ∀ v ∈ S.created, f' v = f v := by
    intro v hv
    have : v ∉ ys := fun h => hfresh v h hv
    simp [f', this]
  have hfx : f' x = f x := hold x (h0.aliveC hx)
  refine ⟨f', ⟨?_, ?_, ?_⟩, hold⟩
  · intro v hv t ht
    simp only [QS.gen] at hv ht
    by_cases hvy : v ∈ ys
    · rw [if_pos hvy, Finset.mem_singleton] at ht; subst ht
      exact (hw _ (hmem v hvy)).2
    · rw [if_neg hvy] at ht
      have hva : v ∈ S.alive := by
        rcases Finset.mem_union.1 hv with h | h
        · exact h
        · exact absurd (List.mem_toFinset.1 h) hvy
      rw [hold v (h0.aliveC hva)]
      exact hR.1 v hva t ht
  · intro u j hv t ht
    simp only [QS.gen] at hv ht
    by_cases hvy : u ++ [j] ∈ ys
    · rw [if_pos hvy, Finset.mem_singleton] at ht; subst ht
      obtain ⟨i, _, hi⟩ := genPos_mem.1 hvy
      have hu : u = x := (List.append_inj' hi rfl).1
      subst hu
      rw [hfx]; exact (hw _ (hmem _ hvy)).1
    · rw [if_neg hvy] at ht
      have hva : u ++ [j] ∈ S.alive := by
        rcases Finset.mem_union.1 hv with h | h
        · exact h
        · exact absurd (List.mem_toFinset.1 h) hvy
      rw [hold _ (h0.aliveC hva), hold _ (h0.aliveC (h0.tree u j hva))]
      exact hR.2.1 u j hva t ht
  · intro p hp h1 h2
    simp only [QS.gen, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset] at hp h1 h2
    rcases hp with hp | ⟨⟨a, b⟩, hne⟩
    · have hc := h0.neqC p hp
      rw [hold _ hc.1, hold _ hc.2]
      have a1 : p.1 ∈ S.alive := h1.resolve_right (fun h => hfresh _ h hc.1)
      have a2 : p.2 ∈ S.alive := h2.resolve_right (fun h => hfresh _ h hc.2)
      exact hR.2.2 p hp a1 a2
    · exact fun heq => hne (hinj _ a _ b heq)

theorem Realizes.merge (hR : S.Realizes I f) {w y z : QNode} {j : Nat} (hyw : y = w ++ [j])
    (hz : (∃ j', z = w ++ [j']) ∨ ∃ j', w = z ++ [j']) (hya : y ∈ S.alive) (hza : z ∈ S.alive)
    (hwa : w ∈ S.alive) (hyz : f y = f z) : (S.merge w y z).Realizes I f := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v hv t ht
    simp only [QS.merge, Finset.mem_filter] at hv ht
    by_cases hvz : v = z
    · subst hvz
      simp only [Function.update_self, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact hR.1 v hv.1 t ht
      · rw [← hyz]; exact hR.1 y hya t ht
    · rw [Function.update_of_ne hvz] at ht
      exact hR.1 v hv.1 t ht
  · intro u k hv t ht
    simp only [QS.merge, Finset.mem_filter] at hv ht
    split_ifs at ht with hc
    · by_cases hvz : u ++ [k] = z
      · rw [hvz, Function.update_self, Finset.mem_union] at ht
        have hu : u = w := by rw [← hc, ← hvz]; simp
        subst hu
        rcases ht with ht | ht
        · rw [← hvz] at ht; exact hR.2.1 u k hv.1 t ht
        · rw [hvz, ← hyz, hyw]
          exact hR.2.1 u j (hyw ▸ hya) t (hyw ▸ ht)
      · rw [Function.update_of_ne hvz] at ht
        exact hR.2.1 u k hv.1 t ht
    · by_cases hvw : u ++ [k] = w
      · rw [hvw, Function.update_self, Finset.mem_union] at ht
        have hzw : ∃ j', w = z ++ [j'] := by
          rcases hz with ⟨j', hj'⟩ | h
          · exact absurd (by rw [hj']; simp) hc
          · exact h
        obtain ⟨j', hj'⟩ := hzw
        have hu : u = z := by rw [hj'] at hvw; exact (List.append_inj' hvw rfl).1
        subst hu
        rcases ht with ht | ht
        · rw [← hvw] at ht; exact hR.2.1 u k hv.1 t ht
        · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 ht
          have h1 := hR.2.1 w j (hyw ▸ hya) r' (hyw ▸ hr')
          rw [← hyw, hyz] at h1
          rw [hvw]
          exact (I.rel_inverse r' _ _).2 h1
      · rw [Function.update_of_ne hvw] at ht
        exact hR.2.1 u k hv.1 t ht
  · intro p hp h1 h2
    simp only [QS.merge, Finset.mem_filter] at h1 h2
    simp only [QS.merge, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with (hp | ⟨q, ⟨hq, hq1⟩, rfl⟩) | ⟨q, ⟨hq, hq2⟩, rfl⟩
    · exact hR.2.2 p hp h1.1 h2.1
    · simp only
      rw [← hyz]
      have := hR.2.2 q hq (hq1 ▸ hya) h2.1
      rwa [hq1] at this
    · simp only
      rw [← hyz]
      have := hR.2.2 q hq h1.1 (hq2 ▸ hya)
      rwa [hq2] at this

theorem Inv0.addLabel (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive) (s : XS) :
    (S.addLabel x s).Inv0 where
  root := h0.root
  tree := h0.tree
  aliveC := h0.aliveC
  emptyL := by
    intro v hv
    have : v ≠ x := fun h => hv (by rw [h]; exact h0.aliveC hx)
    simp only [QS.addLabel, Function.update_of_ne this]; exact h0.emptyL v hv
  emptyE := h0.emptyE
  neqC := h0.neqC

theorem Inv0.gen (h0 : S.Inv0) {x : QNode} (hx : x ∈ S.alive) (k n : Nat) (r : Role) (fl : XS) :
    (S.gen x k n r fl).Inv0 where
  root := Finset.mem_union_left _ h0.root
  tree := by
    intro u j hv
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl (h0.tree u j hv)
    · obtain ⟨i, _, hi⟩ := genPos_mem.1 hv
      rw [(List.append_inj' hi rfl).1]; exact Or.inl hx
  aliveC := Finset.union_subset_union h0.aliveC (Finset.Subset.refl _)
  emptyL := by
    intro v hv
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset, not_or] at hv ⊢
    rw [if_neg hv.2]; exact h0.emptyL v hv.1
  emptyE := by
    intro v hv
    simp only [QS.gen, Finset.mem_union, List.mem_toFinset, not_or] at hv ⊢
    rw [if_neg hv.2]; exact h0.emptyE v hv.1
  neqC := by
    intro p hp
    simp only [QS.gen, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset] at hp ⊢
    rcases hp with hp | ⟨⟨a, b⟩, _⟩
    · exact ⟨Or.inl (h0.neqC p hp).1, Or.inl (h0.neqC p hp).2⟩
    · exact ⟨Or.inr a, Or.inr b⟩

theorem Inv0.merge (h0 : S.Inv0) {w y z : QNode} {j : Nat} (hyw : y = w ++ [j])
    (hza : z ∈ S.alive) (hwa : w ∈ S.alive) : (S.merge w y z).Inv0 where
  root := by
    simp only [QS.merge, Finset.mem_filter]
    refine ⟨h0.root, fun h => ?_⟩
    rw [List.prefix_nil] at h; rw [h] at hyw; simp at hyw
  tree := by
    intro u k hv
    simp only [QS.merge, Finset.mem_filter] at hv ⊢
    exact ⟨h0.tree u k hv.1, fun h => hv.2 (h.trans (List.prefix_append _ _))⟩
  aliveC := fun v hv => h0.aliveC (Finset.mem_filter.1 hv).1
  emptyL := by
    intro v hv
    have : v ≠ z := fun h => hv (by rw [h]; exact h0.aliveC hza)
    simp only [QS.merge, Function.update_of_ne this]; exact h0.emptyL v hv
  emptyE := by
    intro v hv
    have h1 : v ≠ z := fun h => hv (by rw [h]; exact h0.aliveC hza)
    have h2 : v ≠ w := fun h => hv (by rw [h]; exact h0.aliveC hwa)
    simp only [QS.merge]
    split_ifs
    · rw [Function.update_of_ne h1]; exact h0.emptyE v hv
    · rw [Function.update_of_ne h2]; exact h0.emptyE v hv
  neqC := by
    intro p hp
    simp only [QS.merge, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hp
    rcases hp with (hp | ⟨q, ⟨hq, _⟩, rfl⟩) | ⟨q, ⟨hq, _⟩, rfl⟩
    · exact h0.neqC p hp
    · exact ⟨h0.aliveC hza, (h0.neqC q hq).2⟩
    · exact ⟨(h0.neqC q hq).1, h0.aliveC hza⟩

theorem Inv0.init (L : Finset XS) : (QS.init L).Inv0 where
  root := by simp [QS.init]
  tree := by intro u k h; simp [QS.init] at h
  aliveC := Finset.Subset.refl _
  emptyL := by intro v hv; simp [QS.init] at hv ⊢; intro h; exact absurd h hv
  emptyE := by intro v _; rfl
  neqC := by intro p hp; simp [QS.init] at hp

end QS

open QS

variable {D : Type}

/-- Neighbour of a node in a tree: child or parent. -/
theorem QS.Nbr.shape {H : List RIA} {S : QS} {x y : QNode} {r : Role} (h : S.Nbr H x r y) :
    (∃ k, y = x ++ [k]) ∨ ∃ k, x = y ++ [k] := by
  rcases h with ⟨_, _, ⟨k, h, _⟩ | ⟨k, h, _⟩⟩
  · exact Or.inl ⟨k, h⟩
  · exact Or.inr ⟨k, h⟩

theorem QStep.inv0 {T : XTerm} {cl : List XS} {S : QS} {Gs : List QS} (h : QStep T cl S Gs)
    (h0 : S.Inv0) : ∀ S' ∈ Gs, S'.Inv0 := by
  intro S' hS'
  cases h with
  | or hx =>
      simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel hx _
  | choose _ _ _ _ hn =>
      simp at hS'; rcases hS' with rfl | rfl <;> exact h0.addLabel hn.2.1 _
  | all _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel hn.2.1 _
  | allTrans _ _ _ _ _ _ hn => simp at hS'; subst hS'; exact h0.addLabel hn.2.1 _
  | gen hx => simp at hS'; subst hS'; exact h0.gen hx _ _ _ _
  | merge hx _ _ _ _ _ hall _ _ honly =>
      obtain ⟨y, hy, z, hz, _, _, ⟨k, hk⟩, rfl⟩ := honly S' hS'
      exact h0.merge hk (hall z hz).1.2.1 hx
  | not hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | and hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | and₂ hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | rule hx => simp at hS'; subst hS'; exact h0.addLabel hx _
  | domain hx => simp at hS'; subst hS'; exact h0.addLabel hx _

theorem XS.genPart_sound (I : XInterp D) {s f : XS} {n : Nat} {r : Role}
    (h : s.genPart = some (n, r, f)) {x : D} (hs : I.satS s x) :
    ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.rel r x y ∧ I.satS f y := by
  unfold XS.genPart at h
  split at h
  · rename_i r' f' he
    cases h
    obtain ⟨y, hy, hfy⟩ := XS.exFiller_sound I he hs
    exact ⟨[y], by simp, rfl, by simp [hy, hfy]⟩
  · exact XS.atLeastPart_sound I h hs

theorem QStep.sound {T : XTerm} {cl : List XS} {S : QS} {Gs : List QS} (h : QStep T cl S Gs)
    (h0 : S.Inv0) (I : XInterp D) (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    ∃ S' ∈ Gs, ∃ f' : QNode → D, S'.Realizes I f' ∧ f' [] = f [] := by
  have hH := hI.2.2.1
  cases h with
  | not hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.notPart_sound I hp (hR.1 _ hx _ hs)), rfl⟩
  | and hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).1, rfl⟩
  | and₂ hx _ hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ hx _ hs)).2, rfl⟩
  | or hx _ hs hp =>
      rcases XS.orParts_sound I hp (hR.1 _ hx _ hs) with h | h
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
      · exact ⟨_, by simp, f, hR.addLabel h, rfl⟩
  | all hx _ hs hf hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.allFiller_sound I hf (hR.1 _ hx _ hs) (hR.nbr hH hn)), rfl⟩
  | allTrans hx _ hs hf htr hsub hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.retarget_sound I hH hf (hI.2.2.2.1 _ htr) hsub (hR.1 _ hx _ hs) (hR.nbr hH hn)), rfl⟩
  | rule hx _ hρ htrig => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.1 _ hρ _ fun t ht => hR.1 _ hx _ (htrig t ht)), rfl⟩
  | domain hx _ hδ hn => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.2.1 _ hδ _ _ (hR.nbr hH hn)), rfl⟩
  | @choose x y s n r c hx _ _ _ hn _ _ =>
      by_cases h : I.sat c (f y)
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, false⟩) ((XInterp.satS_pos I c _).2 h), rfl⟩
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, true⟩) ((XInterp.satS_neg I c _).2 h), rfl⟩
  | gen hx _ hs hp _ hfresh =>
      obtain ⟨l, hl, hll, hall⟩ := XS.genPart_sound I hp (hR.1 _ hx _ hs)
      obtain ⟨f', hR', hold⟩ := hR.gen h0 hx hfresh hl hll hall
      exact ⟨_, List.mem_singleton_self _, f', hR', hold _ (h0.aliveC h0.root)⟩
  | @merge x s n r c ys Gs hx _ hs hp hys hlen hall _ hcover _ =>
      have hbound := XS.atMostPart_sound I hp (hR.1 _ hx _ hs)
      have hnd : ¬ (ys.map f).Nodup := by
        intro hnd
        have := hbound (ys.map f) hnd (by
          intro w hw
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
          exact ⟨hR.nbr hH (hall y hy).1, by simpa using hR.1 _ (hall y hy).1.2.1 _ (hall y hy).2⟩)
        simp [hlen] at this
      rw [List.nodup_map_iff_inj_on hys] at hnd
      push Not at hnd
      obtain ⟨y, hy, z, hz, hfyz, hne⟩ := hnd
      have hya := (hall y hy).1.2.1
      have hza := (hall z hz).1.2.1
      have hnq : ∀ a b, (a = y ∧ b = z ∨ a = z ∧ b = y) → ¬ S.Neq a b := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h | h)
        · exact hR.2.2 _ h hya hza hfyz
        · exact hR.2.2 _ h hza hya hfyz.symm
        · exact hR.2.2 _ h hza hya hfyz.symm
        · exact hR.2.2 _ h hya hza hfyz
      rcases (hall y hy).1.shape with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hm := hcover y hy z hz hne (hnq y z (Or.inl ⟨rfl, rfl⟩)) ⟨k, hk⟩
        refine ⟨_, hm, f, hR.merge hk ?_ hya hza hx hfyz, rfl⟩
        rcases (hall z hz).1.shape with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · exact Or.inl ⟨k', hk'⟩
        · exact Or.inr ⟨k', hk'⟩
      · rcases (hall z hz).1.shape with ⟨k', hk'⟩ | ⟨k', hk'⟩
        · have hm := hcover z hz y hy (Ne.symm hne) (hnq z y (Or.inr ⟨rfl, rfl⟩)) ⟨k', hk'⟩
          exact ⟨_, hm, f, hR.merge hk' (Or.inr ⟨k, hk⟩) hza hya hx hfyz.symm, rfl⟩
        · exfalso; apply hne
          rw [hk] at hk'; exact (List.append_inj' hk' rfl).1

theorem QS.Realizes.not_clash {H : List RIA} {S : QS} {I : XInterp D} {f : QNode → D}
    (hH : ∀ a ∈ H, I.modelsRIA a) (hR : S.Realizes I f) : ¬ S.Clash H := by
  rintro ⟨x, hx, ⟨c, h1, h2⟩ | h | h | ⟨r, c, h⟩ | h | ⟨s, hs, n, r, c, hp, ys, hys, hlen,
    hneq, hall⟩⟩
  · have a := hR.1 _ hx _ h1; have b := hR.1 _ hx _ h2; simp at a b; exact b a
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · have := hR.1 _ hx _ h; simp [XInterp.sat] at this
  · exact hR.2.2 _ h hx hx rfl
  · have hbound := XS.atMostPart_sound I hp (hR.1 _ hx _ hs)
    have hnd : (ys.map f).Nodup := by
      rw [List.nodup_map_iff_inj_on hys]
      intro y hy z hz hfyz
      by_contra hne
      rcases hneq y hy z hz hne with h | h
      · exact hR.2.2 _ h (hall y hy).1.2.1 (hall z hz).1.2.1 hfyz
      · exact hR.2.2 _ h (hall z hz).1.2.1 (hall y hy).1.2.1 hfyz.symm
    have := hbound (ys.map f) hnd (by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      exact ⟨hR.nbr hH (hall y hy).1, by simpa using hR.1 _ (hall y hy).1.2.1 _ (hall y hy).2⟩)
    simp [hlen] at this

theorem QCloses.no_realization {T : XTerm} {cl : List XS} {S : QS} (h : QCloses T cl S)
    (h0 : S.Inv0) (I : XInterp D) (hI : I.modelsTerm T) (f : QNode → D) : ¬ S.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI.2.2.1 hc
  | step hs _ ih =>
      intro hR
      obtain ⟨S', hS', f', hR', -⟩ := hs.sound h0 I hI hR
      exact ih S' hS' (hs.inv0 h0 S' hS') f' hR'

/-- **Soundness of the SHIQ search.** -/
theorem q_unsat_of_closes {T : XTerm} {O : XTBox} (hT : XSound T O) {cl : List XS} {L : Finset XS}
    (h : QCloses T cl (QS.init L)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ L, I.satS s x := by
  rintro ⟨D, I, hO, x, hx⟩
  apply h.no_realization (Inv0.init L) I (hT D I hO) (fun _ => x)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv t ht
    simp [QS.init] at hv; subst hv
    simp [QS.init] at ht; exact hx t ht
  · intro u k hv; simp [QS.init] at hv
  · intro p hp; simp [QS.init] at hp

end ContextCalculus.KoncludeHT