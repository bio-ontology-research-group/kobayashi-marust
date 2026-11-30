import ContextCalculus.CBAlg.GroundEqForest
import ContextCalculus.CBAlg.EqLocalSat

/-!
# H5, step 3, third part: the joined model

The ground context's merged model (`GroundEqC`) and the trees of ordinary
contexts below its unmerged Skolem terms (`GroundEqForest`) form one
interpretation (docs/CB-ALGORITHM-PROOF.md section 4.56).

* Addresses `(o, none)` (the individual `o`) and `(o, some (k, w))` (the
  path `w` of the tree below `f_k(o)`; `w = []` is `f_k(o)` itself); an
  address is alive when it is an individual, or `f_k(o)` is irreducible with
  a true atom and the path is a node (`AliveA`).
* `jI`: concepts of individuals from the ground valuation, of tree nodes
  from their local model; roles between individuals from the ground
  valuation, between `o` and `f_k(o)` and inside a tree from the child's
  atoms over `y`; `f_i` of an individual is its normal form, `f_i` of a tree
  node the node its local normal form denotes (`tden`: `y` at `f_k(o)` is
  `o`).
* **`tree_sat`**: every ontology clause holds at every tree node
  (`EqGlobal.local_sat` with the node's facts, `ground_tree_facts`).
-/

namespace ContextCalculus.CBAlg.GroundEqModel

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The data of the joined model. -/
structure GD (F Con Rol Ind Ctx : Type) where
  st : EqGlobal.CS F Con Rol Ctx
  fr : F → ℕ
  lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ
  gsucc : Ind → F → Option Ctx
  tr : GT F Ind → ℕ
  lrG : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  nf : GT F Ind → GT F Ind
  J : GP Con Rol Ind → GT F Ind → Prop

/-- The hypotheses: KM's closed ground state, its successors, and the merged
model `(nf, J)` of `km_ground_eq_modelC`. -/
structure JOK (g : GD F Con Rol Ind Ctx) (O : List (OClauseE F Con Rol))
    (KS : Finset (KC F Con Rol Ind)) : Prop where
  ord : EqPred.OrdOK g.tr g.lrG
  low : IndLow g.tr
  shape : KShape g.tr KS
  forest : KForestClosed g.tr g.lrG g.st g.gsucc KS
  shapeF : EqGlobal.ShapeF g.st g.fr g.lrC
  closedE : EqGlobal.ClosedE O g.st g.fr g.lrC
  fix : ∀ o, g.nf (.i o) = .i o
  idem : ∀ u, g.nf (g.nf u) = g.nf u
  sat : ∀ c ∈ KS.image (encCl g.tr), c.sat (valC (cnG g.tr) g.nf g.J)
  supp : ∀ q u, g.nf u = u → g.J q u → SuppC (cnG g.tr) g.lrG (KS.image (encCl g.tr)) g.nf g.J q u

abbrev Addr (F Ind : Type) := Ind × Option (F × List F)

section Defs

variable (g : GD F Con Rol Ind Ctx)

/-- The start node of the tree below `f_k(o)`. -/
noncomputable def start (o : Ind) (k : F) (v : Ctx) : EqGlobal.Node F Con Rol Ctx :=
  (v, EqGlobal.localM g.st g.fr g.lrC v 2 (gJ0 g.tr g.nf g.J o k))

/-- The node at a path of the tree below `f_k(o)`. -/
noncomputable def treeNode (o : Ind) (k : F) (w : List F) : Option (EqGlobal.Node F Con Rol Ctx) :=
  match g.gsucc o k with
  | none => none
  | some v => EqGlobal.nodeFrom g.st g.fr g.lrC (start g o k v) w

/-- `f_k(o)` is an element: irreducible with a true atom. -/
def SkAlive (o : Ind) (k : F) : Prop := g.nf (.f k o) = .f k o ∧ ∃ q, g.J q (.f k o)

def AliveA : Addr F Ind → Prop
  | (_, none) => True
  | (o, some (k, w)) => SkAlive g o k ∧ (treeNode g o k w).isSome = true

def DJ := {p : Addr F Ind // AliveA g p}

noncomputable def nodeJ (o : Ind) (k : F) (w : List F) :
    EqGlobal.PS Con Rol → EqGlobal.LT F → Prop :=
  match treeNode g o k w with
  | some (_, _, J') => J'
  | none => fun _ _ => False

noncomputable def nodeNF (o : Ind) (k : F) (w : List F) : EqGlobal.LT F → EqGlobal.LT F :=
  match treeNode g o k w with
  | some (_, nf', _) => nf'
  | none => id

/-- The address a local term at a tree node denotes. -/
def tden (o : Ind) (k : F) (w : List F) : EqGlobal.LT F → Addr F Ind
  | none => (o, some (k, w))
  | some .y => match w with
    | [] => (o, none)
    | _ :: p => (o, some (k, p))
  | some (.f j) => (o, some (k, j :: w))

/-- The address of a ground term. -/
def gelt : GT F Ind → Addr F Ind
  | .i a => (a, none)
  | .f j o' => (o', some (j, []))

open Classical in
noncomputable def toD (p : Addr F Ind) (dflt : DJ g) : DJ g :=
  if h : AliveA g p then ⟨p, h⟩ else dflt

/-- Roles between addresses. -/
def roleJ (R : Rol) : Addr F Ind → Addr F Ind → Prop
  | (o, none), (o', none) => g.J (cnG (Con := Con) g.tr (.out R o) (.i o')).1
      (cnG (Con := Con) g.tr (.out R o) (.i o')).2
  | (o, none), (o', some (k, w')) => w' = [] ∧ o' = o ∧ nodeJ g o k [] (.i R) (some .y)
  | (o, some (k, w)), (o', none) => w = [] ∧ o' = o ∧ nodeJ g o k [] (.o R) (some .y)
  | (o, some (k, w)), (o', some (k', w')) => o' = o ∧ k' = k ∧
      ((∃ i, w = i :: w' ∧ nodeJ g o k w (.o R) (some .y)) ∨
        (∃ i, w' = i :: w ∧ nodeJ g o k w' (.i R) (some .y)))

/-- **The joined interpretation.** -/
noncomputable def jI : Interp F Con Rol (DJ g) where
  conc B d := match d.1 with
    | (o, none) => g.J (.c B) (.i o)
    | (o, some (k, w)) => nodeJ g o k w (.c B) none
  role R d e := roleJ g R d.1 e.1
  fn i d := match d.1 with
    | (o, none) => toD g (gelt (g.nf (.f i o))) d
    | (o, some (k, w)) => toD g (tden o k w (nodeNF g o k w (some (.f i)))) d

end Defs

/-! ## Lookups -/

section Lookups

variable {g : GD F Con Rol Ind Ctx}

theorem toD_val {p : Addr F Ind} {dflt : DJ g} (h : AliveA g p) : (toD g p dflt).1 = p := by
  classical
  unfold toD; rw [dif_pos h]

theorem treeNode_some {o : Ind} {k : F} {w : List F} {v' : Ctx} {nf' : EqGlobal.LT F → EqGlobal.LT F}
    {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (h : treeNode g o k w = some (v', nf', J')) :
    ∃ v, g.gsucc o k = some v ∧
      EqGlobal.nodeFrom g.st g.fr g.lrC (start g o k v) w = some (v', nf', J') := by
  unfold treeNode at h
  rcases hv : g.gsucc o k with _ | v
  · rw [hv] at h; cases h
  · rw [hv] at h; exact ⟨v, rfl, h⟩

theorem nodeJ_of {o : Ind} {k : F} {w : List F} {v' : Ctx} {nf' : EqGlobal.LT F → EqGlobal.LT F}
    {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (h : treeNode g o k w = some (v', nf', J')) : nodeJ g o k w = J' := by
  unfold nodeJ; rw [h]

theorem nodeNF_of {o : Ind} {k : F} {w : List F} {v' : Ctx} {nf' : EqGlobal.LT F → EqGlobal.LT F}
    {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (h : treeNode g o k w = some (v', nf', J')) : nodeNF g o k w = nf' := by
  unfold nodeNF; rw [h]

theorem treeNode_iff {o : Ind} {k : F} {w : List F} :
    (treeNode g o k w).isSome = true ↔ ∃ v' nf' J', treeNode g o k w = some (v', nf', J') := by
  constructor
  · intro h
    rcases hn : treeNode g o k w with _ | ⟨v, nf', J'⟩
    · rw [hn] at h; simp at h
    · exact ⟨v, nf', J', rfl⟩
  · rintro ⟨v, nf', J', h⟩; rw [h]; rfl

theorem treeNode_cons {o : Ind} {k : F} {i : F} {w : List F} {v' : Ctx}
    {nf' : EqGlobal.LT F → EqGlobal.LT F} {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (h : treeNode g o k (i :: w) = some (v', nf', J')) :
    ∃ u nfp Jp, treeNode g o k w = some (u, nfp, Jp) ∧ nfp (some (.f i)) = some (.f i) ∧
      (∃ q', Jp q' (some (.f i))) ∧ g.st.succ u i = some v' ∧
      (nf', J') = EqGlobal.localM g.st g.fr g.lrC v' 2 (EqGlobal.childJ i nfp Jp) := by
  obtain ⟨v, hv, h⟩ := treeNode_some h
  obtain ⟨u, nfp, Jp, hp, h1, h2, h3, h4⟩ := EqGlobal.nodeFrom_cons_eq g.st g.fr g.lrC h
  refine ⟨u, nfp, Jp, ?_, h1, h2, h3, h4⟩
  unfold treeNode; rw [hv]; exact hp

theorem treeNode_nil {o : Ind} {k : F} {v : Ctx} (hv : g.gsucc o k = some v) :
    treeNode g o k [] = some (start g o k v) := by
  unfold treeNode; rw [hv]; rfl

end Lookups

/-! ## Facts at the tree nodes -/

section Facts

variable [Fintype F] {g : GD F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {KS : Finset (KC F Con Rol Ind)} (h : JOK g O KS)

include h in
theorem facts_at {o : Ind} {k : F} (hk : SkAlive g o k) {w : List F} {v' : Ctx}
    {nf' : EqGlobal.LT F → EqGlobal.LT F} {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (hn : treeNode g o k w = some (v', nf', J')) :
    ∃ v, g.gsucc o k = some v ∧ EqGlobal.FactsF g.st g.fr g.lrC (start g o k v) w v' nf' J' := by
  obtain ⟨v, hv, hn'⟩ := treeNode_some hn
  exact ⟨v, hv, ground_tree_facts h.ord h.low h.shape h.forest h.shapeF h.fix h.sat h.supp
    h.closedE hv hk.1 w v' nf' J' hn'⟩

include h in
/-- The start node agrees with the ground interface on the atoms over `x`
and `y`. -/
theorem root_jint {o : Ind} {k : F} (hk : SkAlive g o k) {v : Ctx} (hv : g.gsucc o k = some v)
    (q : EqGlobal.PS Con Rol) (t : EqGlobal.LT F) (ht : EqGlobal.trk g.fr t < 2) :
    (start g o k v).2.2 q t ↔ gJ0 g.tr g.nf g.J o k q t := by
  obtain ⟨hint, -⟩ := ground_start h.ord h.low h.shape h.forest h.shapeF h.fix h.sat h.supp hv hk.1
  have hex : ∃ nf J, EqGlobal.LocalOK g.st g.fr g.lrC v 2 (gJ0 g.tr g.nf g.J o k) nf J :=
    EqPred.pred_model (h.shapeF.ord v) (fun c hc a b hab => (h.shapeF.eqF v c hc a b hab).2.2)
      (fun c hc q' t ht => by
        have := h.shapeF.bodyI v c hc q' t ht
        rcases t with _ | _ | j
        · show 1 < 2; omega
        · show 0 < 2; omega
        · exact this.elim) (h.closedE.eq v) hint
  obtain ⟨-, -, -, hj, -⟩ := EqGlobal.localM_spec g.st g.fr g.lrC hex
  exact hj q t ht

end Facts

/-! ## Every ontology clause at every tree node -/

section Tree

variable [Fintype F] {g : GD F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {KS : Finset (KC F Con Rol Ind)} (h : JOK g O KS)

theorem tden_inj (o : Ind) (k : F) (w : List F) {a b : EqGlobal.LT F}
    (hab : tden o k w a = tden o k w b) : a = b := by
  have l1 : ∀ (p : List F) (i : F), p ≠ i :: p := fun p i => EqGlobal.lne1 p i
  have l2 : ∀ (p : List F) (i j : F), p ≠ j :: i :: p := fun p i j => EqGlobal.lne2 p j i
  rcases a with _ | _ | i <;> rcases b with _ | _ | j <;> rcases w with _ | ⟨i', p⟩ <;>
    simp only [tden, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and, and_true,
      List.cons.injEq, false_and, and_false] at hab ⊢
  all_goals first
    | rfl
    | (subst hab; rfl)
    | exact hab
    | exact hab.1
    | exact absurd hab (l1 _ _)
    | exact absurd hab.symm (l1 _ _)
    | exact absurd hab (l2 _ _ _)
    | exact absurd hab.symm (l2 _ _ _)
    | exact absurd hab.2 (l1 _ _)
    | exact absurd hab.2.symm (l1 _ _)
    | skip

/-- The element a local term denotes, if it is alive. -/
noncomputable def dlt (g : GD F Con Rol Ind Ctx) (o : Ind) (k : F) (w : List F) (n : EqGlobal.LT F) :
    Option (DJ g) :=
  open Classical in if hA : AliveA g (tden o k w n) then some ⟨_, hA⟩ else none

theorem dlt_eq {o : Ind} {k : F} {w : List F} {n : EqGlobal.LT F} {e : DJ g}
    (he : dlt g o k w n = some e) : ∃ hA, e = ⟨tden o k w n, hA⟩ := by
  classical
  unfold dlt at he
  split_ifs at he with hA
  · cases he; exact ⟨hA, rfl⟩

theorem dlt_of {o : Ind} {k : F} {w : List F} {n : EqGlobal.LT F} (hA : AliveA g (tden o k w n)) :
    dlt g o k w n = some ⟨_, hA⟩ := by
  classical
  unfold dlt; rw [dif_pos hA]

include h in
/-- The interface of a child node with its parent. -/
theorem iface_tree {o : Ind} {k : F} (hk : SkAlive g o k) {i : F} {p : List F} {v' u : Ctx}
    {nf' nfp : EqGlobal.LT F → EqGlobal.LT F} {J' Jp : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (hc : treeNode g o k (i :: p) = some (v', nf', J')) (hp : treeNode g o k p = some (u, nfp, Jp))
    (q : EqGlobal.PS Con Rol) (t : EqGlobal.LT F) (ht : EqGlobal.trk g.fr t < 2) :
    J' q t ↔ EqGlobal.childJ i nfp Jp q t := by
  obtain ⟨v, hv, hf⟩ := facts_at h hk hc
  obtain ⟨v₂, hv₂, hp'⟩ := treeNode_some hp
  rw [hv] at hv₂; cases hv₂
  exact hf.iface i p rfl u nfp Jp hp' q t ht

include h in
/-- **Local and global values agree at a tree node.** -/
theorem tree_agree {o : Ind} {k : F} (hk : SkAlive g o k) {w : List F} {v' : Ctx}
    {nf' : EqGlobal.LT F → EqGlobal.LT F} {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (hnode : treeNode g o k w = some (v', nf', J')) (hd : AliveA g (o, some (k, w)))
    {q : EqGlobal.PS Con Rol} {n : EqGlobal.LT F} (hnn : nf' n = n) (hA : AliveA g (tden o k w n))
    (hns : ¬ EqGlobal.SelfP q n) :
    J' q n ↔ EqGlobal.gq (jI g) ⟨(o, some (k, w)), hd⟩ ⟨tden o k w n, hA⟩ q := by
  rcases n with _ | _ | j
  · rcases q with B | R | R
    · show J' _ _ ↔ nodeJ g o k w (.c B) none
      rw [nodeJ_of hnode]
    · exact absurd trivial hns
    · exact absurd trivial hns
  · rcases w with _ | ⟨i, p⟩
    · obtain ⟨v, hv, -⟩ := facts_at h hk hnode
      have h2 : start g o k v = (v', nf', J') := by
        rw [treeNode_nil hv] at hnode; exact Option.some.inj hnode
      have hJ : J' = (start g o k v).2.2 := by rw [h2]
      rcases q with B | R | R
      · show J' _ _ ↔ g.J (.c B) (.i o)
        rw [hJ, root_jint h hk hv (.c B) (some .y) (by show 0 < 2; omega)]
        show (IfaceA _ ∧ valC (cnG g.tr) g.nf g.J (canonC g.tr (.a (.c B (.i o))))) ↔ _
        simp only [canonC, encC, encA, cnG_c, valC, h.fix]
        exact ⟨fun h' => h'.2, fun h' => ⟨⟨trivial, fun q t he => by
          simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩, h'⟩⟩
      · show J' _ _ ↔ ([] = ([] : List F) ∧ o = o ∧ nodeJ g o k [] (.o R) (some .y))
        rw [nodeJ_of hnode]; simp
      · show J' _ _ ↔ ([] = ([] : List F) ∧ o = o ∧ nodeJ g o k [] (.i R) (some .y))
        rw [nodeJ_of hnode]; simp
    · obtain ⟨u, nfp, Jp, hp, -⟩ := treeNode_cons hnode
      have hif := iface_tree h hk hnode hp
      obtain ⟨_, _, hfp⟩ := facts_at h hk hp
      rcases q with B | R | R
      · show J' _ _ ↔ nodeJ g o k p (.c B) none
        rw [nodeJ_of hp, hif (.c B) (some .y) (by show 0 < 2; omega)]
        show Jp (.c B) (nfp none) ↔ _
        rw [hfp.nfx]
      · show J' _ _ ↔ (o = o ∧ k = k ∧ ((∃ i', i :: p = i' :: p ∧ nodeJ g o k (i :: p) (.o R) (some .y)) ∨
          (∃ i', p = i' :: i :: p ∧ nodeJ g o k p (.i R) (some .y))))
        rw [nodeJ_of hnode]
        constructor
        · intro hJ; exact ⟨rfl, rfl, Or.inl ⟨i, rfl, hJ⟩⟩
        · rintro ⟨-, -, ⟨i', -, hJ⟩ | ⟨i', hi', -⟩⟩
          · exact hJ
          · exact absurd hi' (EqGlobal.lne2 p i' i)
      · show J' _ _ ↔ (o = o ∧ k = k ∧ ((∃ i', p = i' :: i :: p ∧ nodeJ g o k p (.o R) (some .y)) ∨
          (∃ i', i :: p = i' :: p ∧ nodeJ g o k (i :: p) (.i R) (some .y))))
        rw [nodeJ_of hnode]
        constructor
        · intro hJ; exact ⟨rfl, rfl, Or.inr ⟨i, rfl, hJ⟩⟩
        · rintro ⟨-, -, ⟨i', hi', -⟩ | ⟨i', -, hJ⟩⟩
          · exact absurd hi' (EqGlobal.lne2 p i' i)
          · exact hJ
  · obtain ⟨-, hc⟩ := hA
    obtain ⟨vc, nfc, Jc, hc⟩ := treeNode_iff.1 hc
    have hif := iface_tree h hk hc hnode
    rcases q with B | R | R
    · show J' _ _ ↔ nodeJ g o k (j :: w) (.c B) none
      rw [nodeJ_of hc, hif (.c B) none (by show 1 < 2; omega)]
      show J' (.c B) _ ↔ J' (.c B) (nf' (some (.f j)))
      rw [hnn]
    · show J' _ _ ↔ (o = o ∧ k = k ∧ ((∃ i', w = i' :: j :: w ∧ nodeJ g o k w (.o R) (some .y)) ∨
          (∃ i', j :: w = i' :: w ∧ nodeJ g o k (j :: w) (.i R) (some .y))))
      rw [nodeJ_of hc, hif (.i R) (some .y) (by show 0 < 2; omega)]
      show J' (.o R) _ ↔ (_ ∧ _ ∧ (_ ∨ (∃ i', j :: w = i' :: w ∧ J' (.o R) (nf' (some (.f j))))))
      rw [hnn]
      constructor
      · intro hJ; exact ⟨rfl, rfl, Or.inr ⟨j, rfl, hJ⟩⟩
      · rintro ⟨-, -, ⟨i', hi', -⟩ | ⟨i', -, hJ⟩⟩
        · exact absurd hi' (EqGlobal.lne2 w i' j)
        · exact hJ
    · show J' _ _ ↔ (o = o ∧ k = k ∧ ((∃ i', j :: w = i' :: w ∧ nodeJ g o k (j :: w) (.o R) (some .y)) ∨
          (∃ i', w = i' :: j :: w ∧ nodeJ g o k w (.i R) (some .y))))
      rw [nodeJ_of hc, hif (.o R) (some .y) (by show 0 < 2; omega)]
      show J' (.i R) _ ↔ (_ ∧ _ ∧ ((∃ i', j :: w = i' :: w ∧ J' (.i R) (nf' (some (.f j)))) ∨ _))
      rw [hnn]
      constructor
      · intro hJ; exact ⟨rfl, rfl, Or.inl ⟨j, rfl, hJ⟩⟩
      · rintro ⟨-, -, ⟨i', -, hJ⟩ | ⟨i', hi', -⟩⟩
        · exact hJ
        · exact absurd hi' (EqGlobal.lne2 w i' j)

include h in
/-- A true atom over an irreducible Skolem term makes its child a node. -/
theorem tree_child {o : Ind} {k : F} (hk : SkAlive g o k) {w : List F} {v' : Ctx}
    {nf' : EqGlobal.LT F → EqGlobal.LT F} {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (hnode : treeNode g o k w = some (v', nf', J')) {j : F} (hirr : nf' (some (.f j)) = some (.f j))
    {q : EqGlobal.PS Con Rol} (hJ : J' q (some (.f j))) : (treeNode g o k (j :: w)).isSome = true := by
  classical
  obtain ⟨v, hv, hf⟩ := facts_at h hk hnode
  obtain ⟨v₂, hv₂, hn'⟩ := treeNode_some hnode
  rw [hv] at hv₂; cases hv₂
  obtain ⟨c, hc, hpm, -, -⟩ := hf.supp q _ hirr (EqGlobal.selfP_some _ _) hJ
  obtain ⟨v'', hv'', -⟩ := h.closedE.succ v' c hc j q hpm
  have hcond : nf' (some (.f j)) = some (.f j) ∧ ∃ q', J' q' (some (.f j)) := ⟨hirr, q, hJ⟩
  unfold treeNode
  rw [hv]
  simp only [EqGlobal.nodeFrom, hn', if_pos hcond, hv'', Option.isSome_some]

include h in
/-- **Every ontology clause holds at every tree node of the joined model.** -/
theorem tree_sat (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hineq : EqGlobal.IneqOK O) {o : Ind} {k : F}
    {w : List F} (hd : AliveA g (o, some (k, w))) :
    ∀ oc ∈ O, ∀ e : ℕ → DJ g, (∀ a ∈ oc.body, holdsO (jI g) ⟨_, hd⟩ e a) →
      (∃ a ∈ oc.head, holdsO (jI g) ⟨_, hd⟩ e a) ∨
      (∃ q ∈ oc.heq, evalO (jI g) ⟨_, hd⟩ e q.1 = evalO (jI g) ⟨_, hd⟩ e q.2) ∨
      (∃ q ∈ oc.hne, evalO (jI g) ⟨_, hd⟩ e q.1 ≠ evalO (jI g) ⟨_, hd⟩ e q.2) := by
  classical
  have hk : SkAlive g o k := hd.1
  obtain ⟨v', nf', J', hnode⟩ := treeNode_iff.1 hd.2
  obtain ⟨v, hv, hf⟩ := facts_at h hk hnode
  refine EqGlobal.local_sat h.closedE hg hineq (jI g) ⟨_, hd⟩ hf.sat hf.supp hf.idem hf.nfx hf.nfy
    hf.nfF (dlt g o k w) (fun n => toD g (tden o k w n) ⟨_, hd⟩) (dlt_of hd) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n e he
    obtain ⟨hA, rfl⟩ := dlt_eq he
    apply Subtype.ext; exact toD_val hA
  · intro i
    show toD g (tden o k w (nodeNF g o k w (some (.f i)))) _ = _
    rw [nodeNF_of hnode]
  · intro q n e hnn he hns
    obtain ⟨hA, rfl⟩ := dlt_eq he
    exact tree_agree h hk hnode hd hnn hA hns
  · intro q n hnn hJ
    have hA : AliveA g (tden o k w n) := by
      rcases n with _ | _ | j
      · exact hd
      · rcases w with _ | ⟨i, p⟩
        · trivial
        · obtain ⟨u, nfp, Jp, hp, -⟩ := treeNode_cons hnode
          exact ⟨hk, treeNode_iff.2 ⟨u, nfp, Jp, hp⟩⟩
      · exact ⟨hk, tree_child h hk hnode hnn hJ⟩
    rw [dlt_of hA]; simp
  · intro e' ⟨R, hR⟩
    obtain ⟨⟨o', x⟩, he'⟩ := e'
    have key : ∀ n : NT F, nf' (some n) = some n → tden o k w (some n) = (o', x) →
        ∃ n : NT F, nf' (some n) = some n ∧ dlt g o k w (some n) = some ⟨(o', x), he'⟩ := by
      intro n hn ht
      refine ⟨n, hn, ?_⟩
      have hA : AliveA g (tden o k w (some n)) := by rw [ht]; exact he'
      rw [dlt_of hA]
      congr 1; exact Subtype.ext ht
    rcases x with _ | ⟨k', w'⟩
    · -- the individual: only the parent of `f_k(o)`
      have : w = [] ∧ o' = o := by
        rcases hR with hR | hR
        · exact ⟨hR.1, hR.2.1⟩
        · exact ⟨hR.1, hR.2.1.symm⟩
      obtain ⟨rfl, rfl⟩ := this
      exact key .y hf.nfy rfl
    · have hrel : o' = o ∧ k' = k ∧ ((∃ i, w = i :: w') ∨ (∃ i, w' = i :: w)) := by
        rcases hR with ⟨h1, h2, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩ | ⟨h1, h2, ⟨i, hi, -⟩ | ⟨i, hi, -⟩⟩
        · exact ⟨h1, h2, Or.inl ⟨i, hi⟩⟩
        · exact ⟨h1, h2, Or.inr ⟨i, hi⟩⟩
        · exact ⟨h1.symm, h2.symm, Or.inr ⟨i, hi⟩⟩
        · exact ⟨h1.symm, h2.symm, Or.inl ⟨i, hi⟩⟩
      obtain ⟨rfl, rfl, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ := hrel
      · exact key .y hf.nfy rfl
      · obtain ⟨vc, nfc, Jc, hc⟩ := treeNode_iff.1 he'.2
        obtain ⟨u, nfp, Jp, hp, hirr, -⟩ := treeNode_cons hc
        rw [hnode] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl, -⟩ := hp
        exact key (.f i) hirr rfl
  · intro a b _ _ hne hab
    obtain ⟨e, hea⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨_, he1⟩ := dlt_eq hea
    obtain ⟨_, he2⟩ := dlt_eq (hab.symm.trans hea)
    exact tden_inj o k w ((congrArg Subtype.val he1).symm.trans (congrArg Subtype.val he2))

end Tree

end ContextCalculus.CBAlg.GroundEqModel
