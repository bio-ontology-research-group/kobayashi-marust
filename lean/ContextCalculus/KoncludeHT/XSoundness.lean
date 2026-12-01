import ContextCalculus.KoncludeHT.XSyntax
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

/-!
# Soundness of refutation for the full admitted object language

The completion rules of the port over general completion graphs (node ids,
labels, directed edge role sets, an inequality relation), including the
rules that need merging:

* `atLeast` — `applyATLEASTRule`: `n` fresh successors, pairwise unequal;
* `choose` — the choose rule of `applyATMOSTRule`/`CCATMOST` processing;
* `merge` — the at-most merge (`mergeIndividualNodes`): the alternatives
  cover every non-unequal pair of `n+1` candidate neighbours;
* `nomMerge` — nominal merging (`applyNOMINALRule`);
* `self` — `applySELFRule`;
* `chainStart`, `allwStep`, `allwNil` — role-automaton propagation for role
  chains (`CCAQALL`, `apply_automat_*`);
* `prune` — removal of nodes (pruning of merged subtrees);

plus the SHI rules.  No rule has a blocking precondition here: soundness of
refutation never depends on blocking, so every port step that has the
effect of one of these steps is covered whatever its blocking status.

Main results: `XStep.sound`, `XCloses.no_realization`, and
`xunsat_of_closes`, which justifies every positive answer the bridge
publishes for TBoxes and ABoxes in this language: unsatisfiable classes,
subsumptions (`A ⊓ ¬B` closes) and inconsistency.
-/

namespace ContextCalculus.KoncludeHT

structure XGraph where
  nodes : Finset Nat
  label : Nat → Finset XS
  edge : Nat → Nat → Finset Role
  neq : Finset (Nat × Nat)

namespace XS

def notPart : XS → Option XS
  | ⟨.not c, b⟩ => some ⟨c, !b⟩
  | _ => none

def andParts : XS → Option (XS × XS)
  | ⟨.and c d, false⟩ => some (⟨c, false⟩, ⟨d, false⟩)
  | ⟨.or c d, true⟩ => some (⟨c, true⟩, ⟨d, true⟩)
  | _ => none

def orParts : XS → Option (XS × XS)
  | ⟨.or c d, false⟩ => some (⟨c, false⟩, ⟨d, false⟩)
  | ⟨.and c d, true⟩ => some (⟨c, true⟩, ⟨d, true⟩)
  | _ => none

def exFiller : XS → Option (Role × XS)
  | ⟨.some r c, false⟩ => some (r, ⟨c, false⟩)
  | ⟨.all r c, true⟩ => some (r, ⟨c, true⟩)
  | _ => none

def allFiller : XS → Option (Role × XS)
  | ⟨.all r c, false⟩ => some (r, ⟨c, false⟩)
  | ⟨.some r c, true⟩ => some (r, ⟨c, true⟩)
  | _ => none

/-- `≥ n R.C` and `¬ ≤ m R.C` (`n = m + 1`). -/
def atLeastPart : XS → Option (Nat × Role × XS)
  | ⟨.atLeast n r c, false⟩ => some (n, r, ⟨c, false⟩)
  | ⟨.atMost m r c, true⟩ => some (m + 1, r, ⟨c, false⟩)
  | _ => none

/-- `≤ n R.C` and `¬ ≥ (n+1) R.C`. -/
def atMostPart : XS → Option (Nat × Role × XC)
  | ⟨.atMost n r c, false⟩ => some (n, r, c)
  | ⟨.atLeast (n + 1) r c, true⟩ => some (n, r, c)
  | _ => none

def retarget : XS → Role → XS
  | ⟨.all _ c, false⟩, R => ⟨.all R c, false⟩
  | ⟨.some _ c, true⟩, R => ⟨.some R c, true⟩
  | s, _ => s

/-- The filler of a universal as a positive concept. -/
def toC (f : XS) : XC := if f.neg then .not f.c else f.c

end XS

namespace XGraph

def addLabel (G : XGraph) (x : Nat) (s : XS) : XGraph :=
  { G with label := Function.update G.label x (insert s (G.label x)) }

def addEdge (G : XGraph) (x y : Nat) (r : Role) : XGraph :=
  { G with edge := Function.update G.edge x (Function.update (G.edge x) y (insert r (G.edge x y))) }

/-- Fresh successors `ys` of `x` over `R` with label `{f}`, pairwise unequal. -/
def mkSucc (G : XGraph) (x : Nat) (R : Role) (f : XS) (ys : List Nat) : XGraph where
  nodes := G.nodes ∪ ys.toFinset
  label v := if v ∈ ys then {f} else G.label v
  edge u v := if u ∈ ys ∨ v ∈ ys then (if u = x ∧ v ∈ ys then {R} else ∅) else G.edge u v
  neq := G.neq.filter (fun p => p.1 ∉ ys ∧ p.2 ∉ ys) ∪
    (ys.toFinset ×ˢ ys.toFinset).filter (fun p => p.1 ≠ p.2)

/-- Merge `y` into `z`. -/
def merge (G : XGraph) (y z : Nat) : XGraph where
  nodes := G.nodes.erase y
  label w := if w = z then G.label z ∪ G.label y else G.label w
  edge u v := if u = y ∨ v = y then ∅ else
    G.edge u v ∪ (if u = z then G.edge y v else ∅) ∪ (if v = z then G.edge u y else ∅) ∪
      (if u = z ∧ v = z then G.edge y y else ∅)
  neq := G.neq.image fun p => (if p.1 = y then z else p.1, if p.2 = y then z else p.2)

def prune (G : XGraph) (P : Finset Nat) : XGraph := { G with nodes := G.nodes \ P }

def Nbr (H : List RIA) (G : XGraph) (x : Nat) (r : Role) (y : Nat) : Prop :=
  x ∈ G.nodes ∧ y ∈ G.nodes ∧
    ((∃ r' ∈ G.edge x y, SubRole H r' r) ∨ (∃ r' ∈ G.edge y x, SubRole H r'.inverse r))

/-- The inequality relation, read symmetrically. -/
def Neq (G : XGraph) (y z : Nat) : Prop := (y, z) ∈ G.neq ∨ (z, y) ∈ G.neq

def Clash (H : List RIA) (G : XGraph) : Prop :=
  ∃ x ∈ G.nodes,
    (∃ c, (⟨c, false⟩ : XS) ∈ G.label x ∧ (⟨c, true⟩ : XS) ∈ G.label x) ∨
    (⟨.bottom, false⟩ : XS) ∈ G.label x ∨ (⟨.top, true⟩ : XS) ∈ G.label x ∨
    (∃ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∈ G.label x) ∨
    (x, x) ∈ G.neq ∨
    (∃ r, (⟨.self r, true⟩ : XS) ∈ G.label x ∧ G.Nbr H x r x) ∨
    (∃ s ∈ G.label x, ∃ n r c, s.atMostPart = some (n, r, c) ∧ ∃ ys : List Nat, ys.Nodup ∧
      ys.length = n + 1 ∧ (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → G.Neq y z) ∧
      ∀ y ∈ ys, G.Nbr H x r y ∧ (⟨c, false⟩ : XS) ∈ G.label y)

end XGraph

open XGraph

/-- One rule application with its alternatives (no blocking conditions). -/
inductive XStep (T : XTerm) (G : XGraph) : List XGraph → Prop
  | not {x s p} : x ∈ G.nodes → s ∈ G.label x → s.notPart = some p → XStep T G [G.addLabel x p]
  | and {x s p q} : x ∈ G.nodes → s ∈ G.label x → s.andParts = some (p, q) →
      XStep T G [G.addLabel x p]
  | and₂ {x s p q} : x ∈ G.nodes → s ∈ G.label x → s.andParts = some (p, q) →
      XStep T G [G.addLabel x q]
  | or {x s p q} : x ∈ G.nodes → s ∈ G.label x → s.orParts = some (p, q) →
      XStep T G [G.addLabel x p, G.addLabel x q]
  | some {x y s f r} : x ∈ G.nodes → s ∈ G.label x → s.exFiller = some (r, f) → y ≠ x →
      XStep T G [G.mkSucc x r f [y]]
  | atLeast {x s f r n} {ys : List Nat} : x ∈ G.nodes → s ∈ G.label x →
      s.atLeastPart = some (n, r, f) → ys.Nodup → ys.length = n → x ∉ ys →
      XStep T G [G.mkSucc x r f ys]
  | all {x y s f r} : x ∈ G.nodes → s ∈ G.label x → s.allFiller = some (r, f) →
      G.Nbr T.rias x r y → XStep T G [G.addLabel y f]
  | allTrans {x y s f S R} : x ∈ G.nodes → s ∈ G.label x → s.allFiller = some (S, f) →
      R.name ∈ T.trans → SubRole T.rias R S → G.Nbr T.rias x R y →
      XStep T G [G.addLabel y (s.retarget R)]
  | chainStart {x s f S} {ch : Chain} : x ∈ G.nodes → s ∈ G.label x →
      s.allFiller = some (S, f) → ch ∈ T.chains → SubRole T.rias ch.sup S →
      XStep T G [G.addLabel x ⟨.allw ch.word f.toC, false⟩]
  | allwStep {x y r w c} : x ∈ G.nodes → (⟨.allw (r :: w) c, false⟩ : XS) ∈ G.label x →
      G.Nbr T.rias x r y → XStep T G [G.addLabel y ⟨.allw w c, false⟩]
  | allwNil {x c} : x ∈ G.nodes → (⟨.allw [] c, false⟩ : XS) ∈ G.label x →
      XStep T G [G.addLabel x ⟨c, false⟩]
  | choose {y} (c : XC) : XStep T G [G.addLabel y ⟨c, false⟩, G.addLabel y ⟨c, true⟩]
  | merge {x s n r c} {ys : List Nat} {Gs : List XGraph} : x ∈ G.nodes → s ∈ G.label x →
      s.atMostPart = some (n, r, c) → ys.Nodup → ys.length = n + 1 →
      (∀ y ∈ ys, G.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) →
      (∀ y ∈ ys, ∀ z ∈ ys, y ≠ z → ¬ G.Neq y z → G.merge y z ∈ Gs ∨ G.merge z y ∈ Gs) →
      XStep T G Gs
  | nomMerge {y z i} : (⟨.nom i, false⟩ : XS) ∈ G.label y → (⟨.nom i, false⟩ : XS) ∈ G.label z →
      XStep T G [G.merge y z]
  | self {x r} : x ∈ G.nodes → (⟨.self r, false⟩ : XS) ∈ G.label x → XStep T G [G.addEdge x x r]
  | rule {x} {ρ : XLRule} : x ∈ G.nodes → ρ ∈ T.rules → (∀ t ∈ ρ.trig, t ∈ G.label x) →
      XStep T G [G.addLabel x ρ.cons]
  | domain {x y} {δ : XDomainRule} : x ∈ G.nodes → δ ∈ T.domains → G.Nbr T.rias x δ.role y →
      XStep T G [G.addLabel x δ.cons]
  | prune (P : Finset Nat) : XStep T G [G.prune P]
  /-- The NN rule (Horrocks–Sattler): at `x` with `≤n R.C` and an
  `R`-neighbour carrying `C`, guess `1 ≤ m ≤ n`, create `m` pairwise unequal
  `R`-successors with `C` and add `≤m R.C` (`applyNOMINALNEWRule`-style). -/
  | nn {x y s n r c} {Gs : List XGraph} : x ∈ G.nodes → s ∈ G.label x →
      s.atMostPart = some (n, r, c) → G.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∈ G.label y →
      (∀ m, 1 ≤ m → m ≤ n → ∃ ys : List Nat, ys.Nodup ∧ ys.length = m ∧ x ∉ ys ∧
        (G.mkSucc x r ⟨c, false⟩ ys).addLabel x ⟨.atMost m r c, false⟩ ∈ Gs) →
      XStep T G Gs

inductive XCloses (T : XTerm) : XGraph → Prop
  | clash {G : XGraph} : G.Clash T.rias → XCloses T G
  | step {G : XGraph} {Gs : List XGraph} : XStep T G Gs → (∀ G' ∈ Gs, XCloses T G') →
      XCloses T G

/-! ## Realizations -/

variable {D : Type}

namespace XGraph

def Realizes (G : XGraph) (I : XInterp D) (f : Nat → D) : Prop :=
  (∀ x, ∀ s ∈ G.label x, I.satS s (f x)) ∧
  (∀ x y, ∀ r ∈ G.edge x y, I.rel r (f x) (f y)) ∧
  (∀ p ∈ G.neq, f p.1 ≠ f p.2)

variable {G : XGraph} {I : XInterp D} {f : Nat → D}

theorem Realizes.addLabel (hR : G.Realizes I f) {x : Nat} {s : XS} (hs : I.satS s (f x)) :
    (G.addLabel x s).Realizes I f := by
  refine ⟨?_, hR.2.1, hR.2.2⟩
  intro y t ht
  by_cases h : y = x
  · subst h
    simp only [XGraph.addLabel, Function.update_self, Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact hs
    · exact hR.1 y t ht
  · simp only [XGraph.addLabel, Function.update_of_ne h] at ht
    exact hR.1 y t ht

theorem Realizes.addEdge (hR : G.Realizes I f) {x y : Nat} {r : Role}
    (hr : I.rel r (f x) (f y)) : (G.addEdge x y r).Realizes I f := by
  refine ⟨hR.1, ?_, hR.2.2⟩
  intro u v t ht
  by_cases hu : u = x
  · subst hu
    by_cases hv : v = y
    · subst hv
      simp only [XGraph.addEdge, Function.update_self, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact hr
      · exact hR.2.1 u v t ht
    · simp only [XGraph.addEdge, Function.update_self, Function.update_of_ne hv] at ht
      exact hR.2.1 u v t ht
  · simp only [XGraph.addEdge, Function.update_of_ne hu] at ht
    exact hR.2.1 u v t ht

theorem Realizes.prune (hR : G.Realizes I f) (P : Finset Nat) : (G.prune P).Realizes I f := hR

theorem Realizes.nbr {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a) (hR : G.Realizes I f)
    {x y : Nat} {r : Role} (h : G.Nbr H x r y) : I.rel r (f x) (f y) := by
  rcases h with ⟨_, _, ⟨r', hr', hsub⟩ | ⟨r', hr', hsub⟩⟩
  · exact I.subRole_sound hH hsub _ _ (hR.2.1 x y r' hr')
  · exact I.subRole_sound hH hsub _ _ ((I.rel_inverse r' _ _).2 (hR.2.1 y x r' hr'))

/-- Merging two nodes with the same value keeps the realization. -/
theorem Realizes.merge (hR : G.Realizes I f) {y z : Nat} (hyz : f y = f z) :
    (G.merge y z).Realizes I f := by
  refine ⟨?_, ?_, ?_⟩
  · intro w t ht
    simp only [XGraph.merge] at ht
    split_ifs at ht with h
    · subst h
      rcases Finset.mem_union.1 ht with ht | ht
      · exact hR.1 w t ht
      · rw [← hyz]; exact hR.1 y t ht
    · exact hR.1 w t ht
  · intro u v t ht
    simp only [XGraph.merge] at ht
    by_cases h1 : u = y ∨ v = y
    · rw [if_pos h1] at ht; simp at ht
    rw [if_neg h1] at ht
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, t ∈ G.edge a b ∧ f a = f u ∧ f b = f v := by
      simp only [Finset.mem_union] at ht
      rcases ht with ((h | h) | h) | h
      · exact ⟨u, v, h, rfl, rfl⟩
      · by_cases hu : u = z
        · rw [if_pos hu] at h; subst hu; exact ⟨y, v, h, hyz, rfl⟩
        · rw [if_neg hu] at h; simp at h
      · by_cases hv : v = z
        · rw [if_pos hv] at h; subst hv; exact ⟨u, y, h, rfl, hyz⟩
        · rw [if_neg hv] at h; simp at h
      · by_cases huv : u = z ∧ v = z
        · rw [if_pos huv] at h; obtain ⟨rfl, rfl⟩ := huv; exact ⟨y, y, h, hyz, hyz⟩
        · rw [if_neg huv] at h; simp at h
    rw [← ha, ← hb]; exact hR.2.1 a b t hab
  · have hσ : ∀ w, f (if w = y then z else w) = f w := by
      intro w; split_ifs with h
      · subst h; exact hyz.symm
      · rfl
    intro p hp
    simp only [XGraph.merge, Finset.mem_image] at hp
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
    simp only [hσ]
    exact hR.2.2 _ hab

/-- Fresh successors realized by a list of distinct witnesses. -/
theorem Realizes.mkSucc (hR : G.Realizes I f) {x : Nat} {R : Role} {fl : XS} {ys : List Nat}
    (hx : x ∉ ys) (_hys : ys.Nodup) {ws : List D} (hws : ws.Nodup) (hlen : ws.length = ys.length)
    (hw : ∀ w ∈ ws, I.rel R (f x) w ∧ I.satS fl w) :
    ∃ f', (G.mkSucc x R fl ys).Realizes I f' ∧ f' x = f x := by
  classical
  let f' : Nat → D := fun v => if v ∈ ys then (ws[ys.idxOf v]?).getD (f x) else f v
  have hval : ∀ v (hv : v ∈ ys), f' v = ws[ys.idxOf v]'(hlen ▸ List.idxOf_lt_length_iff.2 hv) := by
    intro v hv
    simp only [f', if_pos hv, List.getElem?_eq_getElem (hlen ▸ List.idxOf_lt_length_iff.2 hv),
      Option.getD_some]
  have hmem : ∀ v ∈ ys, f' v ∈ ws := by
    intro v hv
    rw [hval v hv]
    exact List.getElem_mem _
  have hinj : ∀ v ∈ ys, ∀ v' ∈ ys, f' v = f' v' → v = v' := by
    intro v hv v' hv' heq
    rw [hval v hv, hval v' hv'] at heq
    have hidx := (List.Nodup.getElem_inj_iff hws).1 heq
    have h1 := List.getElem?_idxOf hv
    have h2 := List.getElem?_idxOf hv'
    rw [hidx, h2] at h1
    exact (Option.some.inj h1).symm
  have hfx : f' x = f x := by simp [f', hx]
  refine ⟨f', ⟨?_, ?_, ?_⟩, hfx⟩
  · intro v t ht
    simp only [XGraph.mkSucc] at ht
    by_cases hv : v ∈ ys
    · rw [if_pos hv, Finset.mem_singleton] at ht; subst ht
      exact (hw _ (hmem v hv)).2
    · rw [if_neg hv] at ht
      simp only [f', if_neg hv]
      exact hR.1 v t ht
  · intro u v t ht
    simp only [XGraph.mkSucc] at ht
    by_cases h : u ∈ ys ∨ v ∈ ys
    · rw [if_pos h] at ht
      by_cases h2 : u = x ∧ v ∈ ys
      · rw [if_pos h2, Finset.mem_singleton] at ht; subst ht
        obtain ⟨rfl, hv⟩ := h2
        rw [hfx]; exact (hw _ (hmem v hv)).1
      · rw [if_neg h2] at ht; simp at ht
    · rw [if_neg h] at ht
      push Not at h
      simp only [f', if_neg h.1, if_neg h.2]
      exact hR.2.1 u v t ht
  · intro p hp
    simp only [XGraph.mkSucc, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      List.mem_toFinset] at hp
    rcases hp with ⟨hp, h1, h2⟩ | ⟨⟨h1, h2⟩, hne⟩
    · simp only [f', if_neg h1, if_neg h2]
      exact hR.2.2 p hp
    · exact fun heq => hne (hinj _ h1 _ h2 heq)

end XGraph

namespace XS

theorem notPart_sound (I : XInterp D) {s p : XS} (h : s.notPart = some p) {x : D}
    (hs : I.satS s x) : I.satS p x := by
  rcases s with ⟨c, b⟩
  cases c <;> simp [XS.notPart] at h
  subst h
  cases b <;> simp_all [XInterp.sat]

theorem andParts_sound (I : XInterp D) {s p q : XS} (h : s.andParts = some (p, q)) {x : D}
    (hs : I.satS s x) : I.satS p x ∧ I.satS q x := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.andParts] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [XInterp.sat, not_or]

theorem orParts_sound (I : XInterp D) {s p q : XS} (h : s.orParts = some (p, q)) {x : D}
    (hs : I.satS s x) : I.satS p x ∨ I.satS q x := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.orParts] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    (simp_all [XInterp.sat]; try tauto)

theorem exFiller_sound (I : XInterp D) {s f : XS} {r : Role} (h : s.exFiller = some (r, f))
    {x : D} (hs : I.satS s x) : ∃ y, I.rel r x y ∧ I.satS f y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.exFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [XInterp.sat]

theorem allFiller_sound (I : XInterp D) {s f : XS} {r : Role} (h : s.allFiller = some (r, f))
    {x y : D} (hs : I.satS s x) (hxy : I.rel r x y) : I.satS f y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp_all [XInterp.sat]

theorem retarget_sound (I : XInterp D) {H : List RIA} (hH : ∀ a ∈ H, I.modelsRIA a)
    {s f : XS} {S R : Role} (h : s.allFiller = some (S, f)) (htr : I.TransRole R.name)
    (hsub : SubRole H R S) {x y : D} (hs : I.satS s x) (hxy : I.rel R x y) :
    I.satS (s.retarget R) y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [XS.retarget, XInterp.satS, XInterp.sat, if_true, if_false,
      Bool.false_eq_true] at hs ⊢
  · rintro ⟨z, hz, hc⟩
    exact hs ⟨z, I.subRole_sound hH hsub _ _ (I.rel_trans htr hxy hz), hc⟩
  · intro z hz
    exact hs z (I.subRole_sound hH hsub _ _ (I.rel_trans htr hxy hz))

theorem allFiller_retarget {s f : XS} {S : Role} (h : s.allFiller = some (S, f)) (R : Role) :
    (s.retarget R).allFiller = some (R, f) := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.allFiller] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [XS.retarget, XS.allFiller]

theorem retarget_retarget {s f : XS} {S : Role} (h : s.allFiller = some (S, f)) (R R' : Role) :
    (s.retarget R).retarget R' = s.retarget R' := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.allFiller] at h <;> simp [XS.retarget]

theorem toC_sat (I : XInterp D) (f : XS) (y : D) : I.sat f.toC y ↔ I.satS f y := by
  rcases f with ⟨c, b⟩; cases b <;> simp [XS.toC, XInterp.sat]

theorem atLeastPart_sound (I : XInterp D) {s f : XS} {n : Nat} {r : Role}
    (h : s.atLeastPart = some (n, r, f)) {x : D} (hs : I.satS s x) :
    ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.rel r x y ∧ I.satS f y := by
  rcases s with ⟨c, b⟩
  cases c <;> cases b <;> simp [XS.atLeastPart] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simpa [XInterp.sat] using hs
  · rename_i m r' c'
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [XInterp.satS_neg, XInterp.sat, not_forall] at hs
    obtain ⟨l, hnd, hall, hlen⟩ := hs
    refine ⟨l.take (m + 1), hnd.sublist (List.take_sublist _ _), ?_, ?_⟩
    · simp only [List.length_take]; omega
    · intro y hy
      simpa using hall y (List.mem_of_mem_take hy)

theorem atMostPart_sound (I : XInterp D) {s : XS} {n : Nat} {r : Role} {c : XC}
    (h : s.atMostPart = some (n, r, c)) {x : D} (hs : I.satS s x) :
    ∀ l : List D, l.Nodup → (∀ y ∈ l, I.rel r x y ∧ I.sat c y) → l.length ≤ n := by
  rcases s with ⟨c', b⟩
  cases c' <;> cases b <;> simp [XS.atMostPart] at h
  · rename_i m _ _
    cases m with
    | zero => simp at h
    | succ m =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        intro l hl hall
        simp only [XInterp.satS_neg, XInterp.sat, not_exists, not_and] at hs
        by_contra hlen
        push Not at hlen
        exact hs (l.take (m + 1)) (hl.sublist (List.take_sublist _ _))
          (by simp only [List.length_take]; omega)
          (fun y hy => hall y (List.mem_of_mem_take hy))
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simpa [XInterp.sat] using hs

end XS

open XGraph in
/-- **Local soundness of every rule of the full object language.** -/
theorem XStep.sound {T : XTerm} {G : XGraph} {Gs : List XGraph} (h : XStep T G Gs)
    (I : XInterp D) (hI : I.modelsTerm T) {f : Nat → D} (hR : G.Realizes I f) :
    ∃ G' ∈ Gs, ∃ f' : Nat → D, G'.Realizes I f' := by
  have hH := hI.2.2.1
  cases h with
  | not hx hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.notPart_sound I hp (hR.1 _ _ hs))⟩
  | and hx hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ _ hs)).1⟩
  | and₂ hx hs hp => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.andParts_sound I hp (hR.1 _ _ hs)).2⟩
  | or hx hs hp =>
      rcases XS.orParts_sound I hp (hR.1 _ _ hs) with h | h
      · exact ⟨_, by simp, f, hR.addLabel h⟩
      · exact ⟨_, by simp, f, hR.addLabel h⟩
  | some hx hs hf hyx =>
      rename_i x y s fl r
      obtain ⟨w, hw, hfw⟩ := XS.exFiller_sound I hf (hR.1 _ _ hs)
      obtain ⟨f', hR', _⟩ := hR.mkSucc (R := r) (fl := fl) (ys := [y]) (ws := [w]) (by simpa using hyx.symm)
        (by simp) (by simp) rfl (by simp [hw, hfw])
      exact ⟨_, List.mem_singleton_self _, f', hR'⟩
  | atLeast hx hs hp hys hlen hxys =>
      obtain ⟨l, hl, hll, hall⟩ := XS.atLeastPart_sound I hp (hR.1 _ _ hs)
      obtain ⟨f', hR', _⟩ := hR.mkSucc hxys hys hl (by rw [hll, hlen]) hall
      exact ⟨_, List.mem_singleton_self _, f', hR'⟩
  | all hx hs hf hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.allFiller_sound I hf (hR.1 _ _ hs) (hR.nbr hH hn))⟩
  | allTrans hx hs hf htr hsub hn => exact ⟨_, List.mem_singleton_self _, f, hR.addLabel
      (XS.retarget_sound I hH hf (hI.2.2.2.1 _ htr) hsub (hR.1 _ _ hs) (hR.nbr hH hn))⟩
  | chainStart hx hs hf hch hsub =>
      refine ⟨_, List.mem_singleton_self _, f, hR.addLabel ?_⟩
      simp only [XInterp.satS_pos, XInterp.sat]
      intro y hy
      rw [XS.toC_sat]
      exact XS.allFiller_sound I hf (hR.1 _ _ hs)
        (I.subRole_sound hH hsub _ _ (hI.2.2.2.2 _ hch _ _ hy))
  | allwStep hx hs hn =>
      rename_i x y r w c
      refine ⟨_, List.mem_singleton_self _, f, hR.addLabel ?_⟩
      have := hR.1 _ _ hs
      simp only [XInterp.satS_pos, XInterp.sat] at this ⊢
      intro z hz
      exact this z ⟨_, hR.nbr hH hn, hz⟩
  | nn hx hs hp hn hc halt =>
      rename_i x y s n r c
      classical
      have hb := XS.atMostPart_sound I hp (hR.1 _ _ hs)
      let P : Nat → Prop := fun k => ∃ l : List D, l.Nodup ∧ l.length = k ∧
        ∀ d ∈ l, I.rel r (f x) d ∧ I.sat c d
      have hP1 : P 1 := ⟨[f y], by simp, rfl, by
        intro d hd; simp at hd; subst hd
        exact ⟨hR.nbr hH hn, by simpa using hR.1 _ _ hc⟩⟩
      have hn1 : 1 ≤ n := by
        obtain ⟨l, hl, hll, hall⟩ := hP1; have := hb l hl hall; omega
      set k := Nat.findGreatest P n with hk
      have hk1 : 1 ≤ k := Nat.le_findGreatest hn1 hP1
      have hkn : k ≤ n := Nat.findGreatest_le n
      obtain ⟨l, hl, hll, hall⟩ : P k := Nat.findGreatest_spec (P := P) hn1 hP1
      obtain ⟨ys, hys, hlen, hxys, hmem⟩ := halt k hk1 hkn
      obtain ⟨f', hR', hfx⟩ := hR.mkSucc (R := r) (fl := ⟨c, false⟩) hxys hys hl
        (by rw [hll, hlen]) (by intro w hw; simpa using hall w hw)
      refine ⟨_, hmem, f', hR'.addLabel ?_⟩
      simp only [XInterp.satS_pos, XInterp.sat]
      intro l' hl' hall'
      rw [hfx] at hall'
      exact Nat.le_findGreatest (hb l' hl' hall') ⟨l', hl', rfl, hall'⟩
  | allwNil hx hs =>
      refine ⟨_, List.mem_singleton_self _, f, hR.addLabel ?_⟩
      have := hR.1 _ _ hs
      simp only [XInterp.satS_pos, XInterp.sat] at this ⊢
      exact this _ rfl
  | choose c =>
      rename_i y
      by_cases h : I.sat c (f y)
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, false⟩) ((XInterp.satS_pos I c _).2 h)⟩
      · exact ⟨_, by simp, f, hR.addLabel (s := ⟨c, true⟩) ((XInterp.satS_neg I c _).2 h)⟩
  | merge hx hs hp hys hlen hall hcover =>
      rename_i x s n r c ys
      have hbound := XS.atMostPart_sound I hp (hR.1 _ _ hs)
      have hnd : ¬ (ys.map f).Nodup := by
        intro hnd
        have := hbound (ys.map f) hnd (by
          intro w hw
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
          exact ⟨hR.nbr hH (hall y hy).1, by simpa using hR.1 _ _ (hall y hy).2⟩)
        simp [hlen] at this; omega
      rw [List.nodup_map_iff_inj_on hys] at hnd
      push Not at hnd
      obtain ⟨y, hy, z, hz, hfyz, hne⟩ := hnd
      have hnq : ¬ G.Neq y z := by
        rintro (h | h)
        · exact hR.2.2 _ h hfyz
        · exact hR.2.2 _ h hfyz.symm
      rcases hcover y hy z hz hne hnq with h | h
      · exact ⟨_, h, f, hR.merge hfyz⟩
      · exact ⟨_, h, f, hR.merge hfyz.symm⟩
  | nomMerge hy hz =>
      have a := hR.1 _ _ hy
      have b := hR.1 _ _ hz
      simp only [XInterp.satS_pos, XInterp.sat] at a b
      exact ⟨_, List.mem_singleton_self _, f, hR.merge (a.trans b.symm)⟩
  | self hx hs =>
      have := hR.1 _ _ hs
      simp only [XInterp.satS_pos, XInterp.sat] at this
      exact ⟨_, List.mem_singleton_self _, f, hR.addEdge this⟩
  | rule hx hρ htrig => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.1 _ hρ _ fun t ht => hR.1 _ _ (htrig t ht))⟩
  | domain hx hδ hn => exact ⟨_, List.mem_singleton_self _, f,
      hR.addLabel (hI.2.1 _ hδ _ _ (hR.nbr hH hn))⟩
  | prune P => exact ⟨_, List.mem_singleton_self _, f, hR.prune P⟩

theorem XGraph.Realizes.not_clash {T : XTerm} {G : XGraph} {I : XInterp D} {f : Nat → D}
    (hI : I.modelsTerm T) (hR : G.Realizes I f) : ¬ G.Clash T.rias := by
  rintro ⟨x, hx, ⟨c, h1, h2⟩ | h | h | ⟨r, c, h⟩ | h | ⟨r, h, hn⟩ | ⟨s, hs, n, r, c, hp, ys,
    hys, hlen, hneq, hall⟩⟩
  · have a := hR.1 _ _ h1; have b := hR.1 _ _ h2; simp at a b; exact b a
  · have := hR.1 _ _ h; simp [XInterp.sat] at this
  · have := hR.1 _ _ h; simp [XInterp.sat] at this
  · have := hR.1 _ _ h; simp [XInterp.sat] at this
  · exact hR.2.2 _ h rfl
  · have := hR.1 _ _ h; simp only [XInterp.satS_neg, XInterp.sat] at this
    exact this (hR.nbr hI.2.2.1 hn)
  · have hbound := XS.atMostPart_sound I hp (hR.1 _ _ hs)
    have hnd : (ys.map f).Nodup := by
      rw [List.nodup_map_iff_inj_on hys]
      intro y hy z hz hfyz
      by_contra hne
      rcases hneq y hy z hz hne with h | h
      · exact hR.2.2 _ h hfyz
      · exact hR.2.2 _ h hfyz.symm
    have := hbound (ys.map f) hnd (by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      exact ⟨hR.nbr hI.2.2.1 (hall y hy).1, by simpa using hR.1 _ _ (hall y hy).2⟩)
    simp [hlen] at this; omega

/-- **Soundness of refutation for the full object language.** -/
theorem XCloses.no_realization {T : XTerm} {G : XGraph} (h : XCloses T G) (I : XInterp D)
    (hI : I.modelsTerm T) (f : Nat → D) : ¬ G.Realizes I f := by
  induction h generalizing f with
  | clash hc => exact fun hR => hR.not_clash hI hc
  | step hs _ ih =>
      intro hR
      obtain ⟨G', hG', f', hR'⟩ := hs.sound I hI hR
      exact ih G' hG' f' hR'

/-- The initial graph of a test: the ABox individuals (node `i` for
individual `i`, labelled with its nominal and its asserted types, role and
inequality assertions as edges and inequalities) and a test root `root`
labelled `S`. -/
def XGraph.initA (A : XABox) (root : Nat) (S : Finset XS) : XGraph where
  nodes := insert root ((A.types.map (·.1) ++ A.roles.flatMap (fun p => [p.2.1, p.2.2]) ++
    A.diff.flatMap (fun p => [p.1, p.2])).toFinset)
  label v := if v = root then S else
    insert ⟨.nom v, false⟩ ((A.types.filter (·.1 = v)).map (fun p => (⟨p.2, false⟩ : XS))).toFinset
  edge u v := ((A.roles.filter (fun p => p.2.1 = u ∧ p.2.2 = v)).map (·.1)).toFinset
  neq := A.diff.toFinset

/-- The test root is not an individual of the ABox. -/
def XABox.Fresh (A : XABox) (root : Nat) : Prop :=
  (∀ p ∈ A.types, p.1 ≠ root) ∧ (∀ p ∈ A.roles, p.2.1 ≠ root ∧ p.2.2 ≠ root) ∧
    (∀ p ∈ A.diff, p.1 ≠ root ∧ p.2 ≠ root)

theorem XGraph.initA_realizes {A : XABox} {root : Nat} {S : Finset XS} (hfr : A.Fresh root)
    {I : XInterp D} (hA : I.modelsABox A) {x : D} (hx : ∀ s ∈ S, I.satS s x) :
    (XGraph.initA A root S).Realizes I (fun v => if v = root then x else I.ind v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v t ht
    simp only [XGraph.initA] at ht
    by_cases hv : v = root
    · rw [if_pos hv] at ht; simp only [hv, if_true]; exact hx t ht
    · rw [if_neg hv] at ht
      simp only [hv, if_false]
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp [XInterp.sat]
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
        obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := ht
        simpa using hA.1 p hp
  · intro u v t ht
    simp only [XGraph.initA, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at ht
    obtain ⟨p, ⟨hp, rfl, rfl⟩, rfl⟩ := ht
    have := (hfr.2.1 p hp)
    simp only [this.1, this.2, if_false]
    exact hA.2.1 p hp
  · intro p hp
    simp only [XGraph.initA, List.mem_toFinset] at hp
    have := hfr.2.2 p hp
    simp only [this.1, this.2, if_false]
    exact hA.2.2 p hp

/-- **Soundness of every positive answer.**  If the search closes the test
graph for root label `S` over the ABox `A`, then no model of the TBox and
the ABox has an element satisfying `S`.  With `A` empty this justifies
published unsatisfiable classes (`S = {A}`) and subsumptions
(`S = {A, ¬B}`); with `S = ∅` it justifies published inconsistency. -/
theorem xunsat_of_closes {T : XTerm} {O : XTBox} (hT : XSound T O) {A : XABox} {root : Nat}
    (hfr : A.Fresh root) {S : Finset XS} (h : XCloses T (XGraph.initA A root S)) :
    ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∃ x, ∀ s ∈ S, I.satS s x := by
  rintro ⟨D, I, hO, hA, x, hx⟩
  exact h.no_realization I (hT D I hO) _ (XGraph.initA_realizes hfr hA hx)

end ContextCalculus.KoncludeHT
