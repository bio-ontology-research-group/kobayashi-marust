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

/-! ## Every ontology clause at every individual -/

/-- A role atom with a Skolem term `f_k(o)` has `o` as its individual end
(KM's ground context: Hyper at `o` creates `f_k(o)` next to `o`, Eq never
rewrites an individual, guarded clauses add role atoms only between
neighbours). -/
def LocalAtom : GA F Con Rol Ind → Prop
  | .r _ (.i o') (.f _ o) => o' = o
  | .r _ (.f _ o) (.i o') => o' = o
  | _ => True

def KLocal (KS : Finset (KC F Con Rol Ind)) : Prop :=
  ∀ c ∈ KS, ∀ x, KA.a x ∈ c.neg ∪ c.pos → LocalAtom x

section Ind

variable [Fintype F] {g : GD F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {KS : Finset (KC F Con Rol Ind)} (h : JOK g O KS) (hloc : KLocal KS)

include h in
/-- A true valuation atom over a normal form comes from a KM atom of the
state, maximal in a productive clause. -/
theorem atom_of_true {q : GP Con Rol Ind} {u : GT F Ind} (hu : g.nf u = u) (hJ : g.J q u) :
    ∃ x kc, kc ∈ KS ∧ KA.a x ∈ kc.pos ∧ GAOK x ∧ encC g.tr x = .p q u ∧
      IsMaxKC g.tr g.lrG kc (true, .a x) := by
  obtain ⟨c, hc, hsm, -, -⟩ := h.supp q u hu hJ
  obtain ⟨kc, hk, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨y, hy, hye⟩ := mem_encCl_pos.1 hsm.1
  rcases y with x | ⟨a, b⟩
  · have hok : GAOK x := h.shape.ok kc hk x (Finset.mem_union_right _ hy)
    have hcan := can_encC h.low x hok
    have hxe : encC g.tr x = .p q u := hye
    have hnfx : ∀ q' u', encC g.tr x = .p q' u' → g.nf u' = u' := by
      intro q' u' he; rw [hxe] at he; cases he; exact hu
    have hv : VK g.tr g.nf g.J (.a x) := by
      show valC (cnG g.tr) g.nf g.J (encC g.tr x)
      rw [hxe]; rw [hxe] at hcan
      show g.J (cnG g.tr q (g.nf u)).1 (cnG g.tr q (g.nf u)).2
      rw [hu]; have hc' : cnG g.tr q u = (q, u) := hcan
      rw [hc']; exact hJ
    obtain ⟨kc', hk', hsm', -, -⟩ := prodK h.low h.shape h.supp hok hnfx hv
    exact ⟨x, kc', hk', hsm'.1, hok, hxe, isMaxKC_of h.ord h.shape hk' hsm'⟩
  · simp [canonC] at hye

include h hloc in
/-- **An irreducible Skolem term with a true atom has a successor context.** -/
theorem gsucc_of {o : Ind} {k : F} (hk : SkAlive g o k) : ∃ v, g.gsucc o k = some v := by
  obtain ⟨q, hq⟩ := hk.2
  obtain ⟨x, kc, hk', hx, hok, hxe, hM⟩ := atom_of_true h hk.1 hq
  have hO : OverF o k x := by
    have hlx := hloc kc hk' x (Finset.mem_union_right _ hx)
    rcases x with ⟨B, t⟩ | ⟨R, s, t⟩
    · rcases t with o' | ⟨k', o'⟩
      · simp [encC, encA, cnG_c] at hxe
      · simp only [encC, encA, cnG_c, MA.p.injEq, GT.f.injEq] at hxe
        exact ⟨hxe.2.1, hxe.2.2⟩
    · rcases s with o₁ | ⟨k₁, o₁⟩ <;> rcases t with o₂ | ⟨k₂, o₂⟩
      · obtain ⟨o'', ho''⟩ := cnG_ind (tr := g.tr) (GP.out R o₁ : GP Con Rol Ind) o₂
        have : (cnG g.tr (GP.out R o₁ : GP Con Rol Ind) (.i o₂)).2 = .f k o := by
          have := congrArg (fun m => match m with | MA.p _ u => u | MA.e s _ => s) hxe
          simpa [encC, encA] using this
        rw [ho''] at this; cases this
      · simp only [encC, encA, cnG_skolem, MA.p.injEq, GT.f.injEq] at hxe
        obtain ⟨-, rfl, rfl⟩ := hxe
        exact ⟨hlx, rfl, rfl⟩
      · simp only [encC, encA, cnG_skolem, MA.p.injEq, GT.f.injEq] at hxe
        obtain ⟨-, rfl, rfl⟩ := hxe
        exact ⟨rfl, rfl, hlx⟩
      · exact hok.elim
  obtain ⟨v, hv, -⟩ := h.forest.succ kc hk' o k x hM hO
  exact ⟨v, hv⟩

include h hloc in
theorem alive_root {o : Ind} {k : F} (hk : SkAlive g o k) : AliveA g (o, some (k, [])) := by
  obtain ⟨v, hv⟩ := gsucc_of h hloc hk
  exact ⟨hk, by rw [treeNode_nil hv]; rfl⟩

include h hloc in
/-- A ground role atom `R(o, f_k(o'))` or `R(f_k(o'), o)` is true only for
`o' = o`. -/
theorem local_out {R : Rol} {o o' : Ind} {k : F} (hu : g.nf (.f k o') = .f k o')
    (hJ : g.J (.out R o) (.f k o')) : o = o' := by
  obtain ⟨x, kc, hk', hx, hok, hxe, -⟩ := atom_of_true h hu hJ
  have hdec := dec_encC (tr := g.tr) x hok
  rw [hxe] at hdec
  simp only [dec, Option.some.injEq] at hdec
  subst hdec
  exact hloc kc hk' _ (Finset.mem_union_right _ hx)

include h hloc in
theorem local_inn {R : Rol} {o o' : Ind} {k : F} (hu : g.nf (.f k o') = .f k o')
    (hJ : g.J (.inn R o) (.f k o')) : o = o' := by
  obtain ⟨x, kc, hk', hx, hok, hxe, -⟩ := atom_of_true h hu hJ
  have hdec := dec_encC (tr := g.tr) x hok
  rw [hxe] at hdec
  simp only [dec, Option.some.injEq] at hdec
  subst hdec
  exact hloc kc hk' _ (Finset.mem_union_right _ hx)

/-- The individual `o` as an element. -/
def dI (g : GD F Con Rol Ind Ctx) (o : Ind) : DJ g := ⟨(o, none), trivial⟩

/-- A ground normal form as an address is alive when it is an individual or
an irreducible Skolem term with a true atom. -/
def GAl (g : GD F Con Rol Ind Ctx) (u : GT F Ind) : Prop := AliveA g (gelt u)

include h in
/-- **Concepts of ground elements are read from the ground valuation.** -/
theorem conc_gelt {u : GT F Ind} (hu : g.nf u = u) (hA : GAl g u) (B : Con) :
    (jI g).conc B ⟨gelt u, hA⟩ ↔ g.J (.c B) u := by
  rcases u with a | ⟨k, o'⟩
  · exact Iff.rfl
  · show nodeJ g o' k [] (.c B) none ↔ _
    have hk : SkAlive g o' k := hA.1
    obtain ⟨v', nf', J', hn⟩ := treeNode_iff.1 hA.2
    obtain ⟨v, hv, -⟩ := treeNode_some hn
    have h2 : start g o' k v = (v', nf', J') := by
      rw [treeNode_nil hv] at hn; exact Option.some.inj hn
    rw [nodeJ_of hn, show J' = (start g o' k v).2.2 by rw [h2],
      root_jint h hk hv (.c B) none (by show 1 < 2; omega)]
    show (IfaceA _ ∧ valC (cnG g.tr) g.nf g.J (canonC g.tr (.a (.c B (.f k o'))))) ↔ _
    simp only [canonC, encC, encA, cnG_c, valC, hu]
    exact ⟨fun h' => h'.2, fun h' => ⟨⟨trivial, fun q t he => by
      simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩, h'⟩⟩

include h hloc in
/-- **Roles between an individual and a ground element are read from the
ground valuation.** -/
theorem role_gelt (o : Ind) {u : GT F Ind} (hu : g.nf u = u) (hA : GAl g u) (R : Rol) :
    ((jI g).role R (dI g o) ⟨gelt u, hA⟩ ↔
      (gIC g.tr g.J h.idem).role R (gind h.fix o) ⟨u, hu⟩) ∧
    ((jI g).role R ⟨gelt u, hA⟩ (dI g o) ↔
      (gIC g.tr g.J h.idem).role R ⟨u, hu⟩ (gind h.fix o)) := by
  rcases u with a | ⟨k, o'⟩
  · constructor
    · show g.J _ _ ↔ (∃ o1 : Ind, (GT.i o : GT F Ind) = .i o1 ∧ _) ∨ (∃ o2 : Ind, (GT.i a : GT F Ind) = .i o2 ∧ _)
      constructor
      · intro hJ; exact Or.inl ⟨o, rfl, hJ⟩
      · rintro (⟨o1, h1, h2⟩ | ⟨o2, h1, h2⟩)
        · cases h1; exact h2
        · cases h1; simp only [gind] at h2; rw [cnG_swap] at h2; exact h2
    · show g.J _ _ ↔ (∃ o1 : Ind, (GT.i a : GT F Ind) = .i o1 ∧ _) ∨ (∃ o2 : Ind, (GT.i o : GT F Ind) = .i o2 ∧ _)
      constructor
      · intro hJ; exact Or.inl ⟨a, rfl, hJ⟩
      · rintro (⟨o1, h1, h2⟩ | ⟨o2, h1, h2⟩)
        · cases h1; exact h2
        · cases h1; simp only [gind] at h2; rw [cnG_swap] at h2; exact h2
  · have hk : SkAlive g o' k := hA.1
    obtain ⟨v', nf', J', hn⟩ := treeNode_iff.1 hA.2
    obtain ⟨v, hv, -⟩ := treeNode_some hn
    have h2 : start g o' k v = (v', nf', J') := by
      rw [treeNode_nil hv] at hn; exact Option.some.inj hn
    have hJ' : nodeJ g o' k [] = (start g o' k v).2.2 := by rw [nodeJ_of hn, h2]
    have hgo : ∀ (q : EqGlobal.PS Con Rol) (x : GA F Con Rol Ind),
        upE o' k (.p q (some .y)) = .a x → (∀ q' t, (MA.p q (some NT.y) : EqGlobal.GA F Con Rol) = .p q' t →
          ¬ EqGlobal.SelfP q' t) →
        (nodeJ g o' k [] q (some .y) ↔ valC (cnG g.tr) g.nf g.J (encC g.tr x)) := by
      intro q x hx hns
      rw [hJ', root_jint h hk hv q (some .y) (by show 0 < 2; omega)]
      show (IfaceA _ ∧ valC (cnG g.tr) g.nf g.J (canonC g.tr (upE o' k (.p q (some .y))))) ↔ _
      rw [hx]
      exact ⟨fun h' => h'.2, fun h' => ⟨⟨trivial, hns⟩, h'⟩⟩
    have hns : ∀ (q : EqGlobal.PS Con Rol) q' t, (MA.p q (some NT.y) : EqGlobal.GA F Con Rol) = .p q' t →
        ¬ EqGlobal.SelfP q' t := by
      intro q q' t he; simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact EqGlobal.selfP_some _ _
    constructor
    · show ([] = ([] : List F) ∧ o' = o ∧ nodeJ g o k [] (.i R) (some .y)) ↔
        (∃ o1 : Ind, (GT.i o : GT F Ind) = .i o1 ∧ _) ∨ (∃ o2 : Ind, (GT.f k o' : GT F Ind) = .i o2 ∧ _)
      constructor
      · rintro ⟨-, rfl, hJ⟩
        rw [hgo (.i R) (.r R (.i o') (.f k o')) rfl (hns _)] at hJ
        simp only [encC, encA, cnG_skolem, valC, hu] at hJ
        exact Or.inl ⟨o', rfl, by rw [cnG_skolem]; exact hJ⟩
      · rintro (⟨o1, h1, h2⟩ | ⟨o2, h1, -⟩)
        · cases h1; rw [cnG_skolem] at h2
          obtain rfl := local_out h hloc hu h2
          refine ⟨rfl, rfl, ?_⟩
          rw [hgo (.i R) _ rfl (hns _)]
          simp only [encC, encA, cnG_skolem, valC, hu]; exact h2
        · cases h1
    · show ([] = ([] : List F) ∧ o = o' ∧ nodeJ g o' k [] (.o R) (some .y)) ↔
        (∃ o1 : Ind, (GT.f k o' : GT F Ind) = .i o1 ∧ _) ∨ (∃ o2 : Ind, (GT.i o : GT F Ind) = .i o2 ∧ _)
      rw [hgo (.o R) (.r R (.f k o') (.i o')) rfl (hns _)]
      simp only [encC, encA, cnG_skolem, valC, hu]
      constructor
      · rintro ⟨-, rfl, hJ⟩; exact Or.inr ⟨o, rfl, hJ⟩
      · rintro (⟨o1, h1, -⟩ | ⟨o2, h1, h2⟩)
        · cases h1
        · cases h1
          have h2' : g.J (.inn R o) (.f k o') := by simpa [gind, cnG_skolem] using h2
          obtain rfl := local_inn h hloc hu h2'
          exact ⟨trivial, rfl, h2'⟩

/-- The ground normal form of an element (tree nodes below the root go to
their root; only used at ground elements). -/
def ιg (g : GD F Con Rol Ind Ctx) (hfix : ∀ o, g.nf (.i o) = .i o) : DJ g → NF g.nf
  | ⟨(o', none), _⟩ => ⟨.i o', hfix o'⟩
  | ⟨(o', some (k, _)), hA⟩ => ⟨.f k o', hA.1.1⟩

include h hloc in
theorem galive {u : GT F Ind} (hu : g.nf u = u) (hJ : (∃ a, u = .i a) ∨ ∃ q, g.J q u) : GAl g u := by
  rcases u with a | ⟨k, o'⟩
  · trivial
  · rcases hJ with ⟨a, ha⟩ | hJ
    · cases ha
    · exact alive_root h hloc ⟨hu, hJ⟩

/-- An element next to an individual is a ground element. -/
theorem adj_ground {o : Ind} {e' : DJ g} {R : Rol}
    (hR : (jI g).role R (dI g o) e' ∨ (jI g).role R e' (dI g o)) (hfix : ∀ o, g.nf (.i o) = .i o) :
    ∃ (u : GT F Ind) (hA : GAl g u), e' = ⟨gelt u, hA⟩ ∧ (ιg g hfix e').1 = u := by
  obtain ⟨⟨o', x⟩, hA⟩ := e'
  rcases x with _ | ⟨k, w⟩
  · exact ⟨.i o', hA, rfl, rfl⟩
  · have hw : w = [] := by
      rcases hR with hR | hR
      · exact hR.1
      · exact hR.1
    subst hw
    exact ⟨.f k o', hA, rfl, rfl⟩

include h hloc in
/-- **Every ontology clause holds at every individual of the joined
model** (`km_geq_hyper`'s ground model, read through the ground
elements). -/
theorem ind_sat (hH : KHypClosed g.tr g.lrG O KS) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) (o : Ind) :
    ∀ oc ∈ O, ∀ e : ℕ → DJ g, (∀ a ∈ oc.body, holdsO (jI g) (dI g o) e a) →
      (∃ a ∈ oc.head, holdsO (jI g) (dI g o) e a) ∨
      (∃ q ∈ oc.heq, evalO (jI g) (dI g o) e q.1 = evalO (jI g) (dI g o) e q.2) ∨
      (∃ q ∈ oc.hne, evalO (jI g) (dI g o) e q.1 ≠ evalO (jI g) (dI g o) e q.2) := by
  classical
  intro oc hoc e hbody
  obtain ⟨hnoF, hguard, hguardE⟩ := hg oc hoc
  set gI := gIC g.tr g.J h.idem
  set e' : ℕ → NF g.nf := fun j => ιg g h.fix (e j)
  have hhyp := km_hypClosed h.shape hH
  have hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false := fun oc hoc => (hg oc hoc).1
  have geq := fun oc₁ (hoc₁ : oc₁ ∈ O) (hb : ∀ a ∈ oc₁.body, holdsO gI (gind h.fix o) e' a) =>
    geq_hyperC h.idem h.fix h.low h.sat h.supp hhyp hbf o oc₁ hoc₁ e' hb
  -- guarded neighbours are ground elements
  have hgr : ∀ j, (∃ gd ∈ oc.body, gd.guards j) →
      ∃ (u : GT F Ind) (hA : GAl g u), e j = ⟨gelt u, hA⟩ ∧ (e' j).1 = u := by
    rintro j ⟨gd, hgd, hgj⟩
    have hh := hbody gd hgd
    have hR : ∃ R, (jI g).role R (dI g o) (e j) ∨ (jI g).role R (e j) (dI g o) := by
      cases gd with
      | cx _ => exact hgj.elim
      | cn _ _ => exact hgj.elim
      | out R t =>
        cases t with
        | f _ => exact hgj.elim
        | z k => have hk : k = j := hgj; subst hk; exact ⟨R, Or.inl hh⟩
      | inn R t =>
        cases t with
        | f _ => exact hgj.elim
        | z k => have hk : k = j := hgj; subst hk; exact ⟨R, Or.inr hh⟩
    obtain ⟨R, hR⟩ := hR
    obtain ⟨u, hA, he, hι⟩ := adj_ground hR h.fix
    exact ⟨u, hA, he, hι⟩
  -- atoms whose neighbour (if any) is a ground element, and the Skolem value alive
  have hatom : ∀ a ∈ oc.body ++ oc.head,
      (∀ i, a.term? = some (.f i) → GAl g (g.nf (.f i o))) →
      (holdsO (jI g) (dI g o) e a ↔ holdsO gI (gind h.fix o) e' a) := by
    intro a ha hF
    have hval : ∀ t : OT F, a.term? = some t →
        ∃ (u : GT F Ind) (hu : g.nf u = u) (hA : GAl g u),
          evalO (jI g) (dI g o) e t = ⟨gelt u, hA⟩ ∧ evalO gI (gind h.fix o) e' t = ⟨u, hu⟩ := by
      intro t ht
      cases t with
      | z j =>
        obtain ⟨u, hA, he, hu⟩ := hgr j (hguard a ha j ht)
        refine ⟨u, by rw [← hu]; exact (e' j).2, hA, he, ?_⟩
        apply Subtype.ext; exact hu
      | f i =>
        have hA := hF i ht
        refine ⟨g.nf (.f i o), h.idem _, hA, ?_, rfl⟩
        apply Subtype.ext
        exact toD_val hA
    cases a with
    | cx B => exact Iff.rfl
    | cn B t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).conc B (evalO (jI g) (dI g o) e t) ↔ gI.conc B (evalO gI (gind h.fix o) e' t)
      rw [h1, h2, conc_gelt h hu hA]; exact Iff.rfl
    | out R t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).role R (dI g o) (evalO (jI g) (dI g o) e t) ↔
        gI.role R (gind h.fix o) (evalO gI (gind h.fix o) e' t)
      rw [h1, h2]; exact (role_gelt h hloc o hu hA R).1
    | inn R t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).role R (evalO (jI g) (dI g o) e t) (dI g o) ↔
        gI.role R (evalO gI (gind h.fix o) e' t) (gind h.fix o)
      rw [h1, h2]; exact (role_gelt h hloc o hu hA R).2
  have hbodyF : ∀ a ∈ oc.body, ∀ i, a.term? ≠ some (.f i) := by
    intro a ha i hi
    have := hnoF a ha
    simp [OA.hasF, hi] at this
  -- a true ground atom over a Skolem value makes it alive
  have hskol : ∀ a ∈ oc.body ++ oc.head, ∀ i, a.term? = some (.f i) →
      holdsO gI (gind h.fix o) e' a → GAl g (g.nf (.f i o)) := by
    intro a ha i hi hh
    have hu : g.nf (g.nf (.f i o)) = g.nf (.f i o) := h.idem _
    refine galive h hloc hu ?_
    rcases hv : g.nf (.f i o) with a' | ⟨k, o'⟩
    · exact Or.inl ⟨a', rfl⟩
    right
    cases a with
    | cx _ => cases hi
    | cn B t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      have : g.J (.c B) (g.nf (.f i o)) := hh
      rw [hv] at this; exact ⟨_, this⟩
    | out R t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      have : gI.role R (gind h.fix o) ⟨g.nf (.f i o), hu⟩ := hh
      rcases this with ⟨o1, -, h2⟩ | ⟨o2, h1, -⟩
      · simp only [hv, cnG_skolem] at h2; exact ⟨_, h2⟩
      · simp only [hv] at h1; cases h1
    | inn R t =>
      simp only [OA.term?, Option.some.injEq] at hi; subst hi
      have : gI.role R ⟨g.nf (.f i o), hu⟩ (gind h.fix o) := hh
      rcases this with ⟨o1, h1, -⟩ | ⟨o2, -, h2⟩
      · simp only [hv] at h1; cases h1
      · simp only [hv, cnG_skolem] at h2; exact ⟨_, h2⟩
  have hbodyG : ∀ a ∈ oc.body, holdsO gI (gind h.fix o) e' a := fun a ha =>
    (hatom a (List.mem_append_left _ ha) (fun i hi => absurd hi (hbodyF a ha i))).1 (hbody a ha)
  -- values of equality terms
  have hterm : ∀ p ∈ oc.heq ++ oc.hne, ∀ t, (t = p.1 ∨ t = p.2) →
      (GAl g (evalO gI (gind h.fix o) e' t).1 →
        ∃ hA, evalO (jI g) (dI g o) e t = ⟨gelt (evalO gI (gind h.fix o) e' t).1, hA⟩) ∧
      (¬ GAl g (evalO gI (gind h.fix o) e' t).1 → evalO (jI g) (dI g o) e t = dI g o) := by
    intro p hp t ht
    cases t with
    | z j =>
      have hz : ∃ gd ∈ oc.body, gd.guards j := hguardE p hp j (ht.elim (fun h' => Or.inl h'.symm)
        (fun h' => Or.inr h'.symm))
      obtain ⟨u, hA, he, hu⟩ := hgr j hz
      have hv : (evalO gI (gind h.fix o) e' (.z j)).1 = u := hu
      refine ⟨fun _ => ⟨by rw [hv]; exact hA, ?_⟩, fun hn => absurd (hv ▸ hA) hn⟩
      show e j = _
      rw [he]; congr 1; exact (congrArg gelt hv).symm
    | f i =>
      have hv : (evalO gI (gind h.fix o) e' (.f i)).1 = g.nf (.f i o) := rfl
      refine ⟨fun hA => ⟨hA, ?_⟩, fun hn => ?_⟩
      · apply Subtype.ext; exact toD_val hA
      · show toD g (gelt (g.nf (.f i o))) (dI g o) = dI g o
        unfold toD; exact dif_neg hn
  rcases geq oc hoc hbodyG with ⟨a, ha, hh⟩ | ⟨p, hp, hpe⟩ | ⟨p, hp, hpn⟩
  · left
    refine ⟨a, ha, (hatom a (List.mem_append_right _ ha) (fun i hi =>
      hskol a (List.mem_append_right _ ha) i hi hh)).2 hh⟩
  · right; left
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_left _ hp
    have t1 := hterm p hp' p.1 (Or.inl rfl)
    have t2 := hterm p hp' p.2 (Or.inr rfl)
    by_cases hA : GAl g (evalO gI (gind h.fix o) e' p.1).1
    · obtain ⟨hA1, e1⟩ := t1.1 hA
      obtain ⟨hA2, e2⟩ := t2.1 (by rw [← hpe]; exact hA)
      rw [e1, e2]; congr 2; rw [hpe]
    · rw [t1.2 hA, t2.2 (by rw [← hpe]; exact hA)]
  · right; right
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_right _ hp
    have halive : ∀ t, (t = p.1 ∨ t = p.2) → GAl g (evalO gI (gind h.fix o) e' t).1 := by
      intro t ht
      have hcr : EqGlobal.Creates O oc t := by
        rcases ht with rfl | rfl
        · exact (hineq oc hoc p hp).1
        · exact (hineq oc hoc p hp).2
      cases t with
      | z j =>
        obtain ⟨u, hA, -, hu⟩ := hgr j (hguardE p hp' j (ht.elim (fun h' => Or.inl h'.symm)
          (fun h' => Or.inr h'.symm)))
        show GAl g (e' j).1
        rw [hu]; exact hA
      | f i =>
        obtain ⟨oc', hoc', hsub, hheq, hhne, a', hhead, hterm'⟩ := hcr
        rcases geq oc' hoc' (fun a ha => hbodyG a (hsub a ha)) with ⟨a, ha, hh⟩ | ⟨q, hq, -⟩ | ⟨q, hq, -⟩
        · rw [hhead, List.mem_singleton] at ha
          subst ha
          -- the head atom of `oc'` over `f_i` is true in the ground model
          have hu : g.nf (g.nf (.f i o)) = g.nf (.f i o) := h.idem _
          show GAl g (g.nf (.f i o))
          refine galive h hloc hu ?_
          rcases hv : g.nf (.f i o) with a'' | ⟨k, o'⟩
          · exact Or.inl ⟨a'', rfl⟩
          right
          cases a with
          | cx _ => cases hterm'
          | cn B t =>
            simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'
            have : g.J (.c B) (g.nf (.f i o)) := hh
            rw [hv] at this; exact ⟨_, this⟩
          | out R t =>
            simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'
            have : gI.role R (gind h.fix o) ⟨g.nf (.f i o), hu⟩ := hh
            rcases this with ⟨o1, -, h2⟩ | ⟨o2, h1, -⟩
            · simp only [hv, cnG_skolem] at h2; exact ⟨_, h2⟩
            · simp only [hv] at h1; cases h1
          | inn R t =>
            simp only [OA.term?, Option.some.injEq] at hterm'; subst hterm'
            have : gI.role R ⟨g.nf (.f i o), hu⟩ (gind h.fix o) := hh
            rcases this with ⟨o1, h1, -⟩ | ⟨o2, -, h2⟩
            · simp only [hv] at h1; cases h1
            · simp only [hv, cnG_skolem] at h2; exact ⟨_, h2⟩
        · rw [hheq] at hq; cases hq
        · rw [hhne] at hq; cases hq
    obtain ⟨hA1, e1⟩ := (hterm p hp' p.1 (Or.inl rfl)).1 (halive p.1 (Or.inl rfl))
    obtain ⟨hA2, e2⟩ := (hterm p hp' p.2 (Or.inr rfl)).1 (halive p.2 (Or.inr rfl))
    rw [e1, e2]
    intro heq
    have h3 := congrArg Subtype.val heq
    simp only at h3
    apply hpn
    apply Subtype.ext
    rcases hx1 : (evalO gI (gind h.fix o) e' p.1).1 with a1 | ⟨k1, o1⟩ <;>
    rcases hx2 : (evalO gI (gind h.fix o) e' p.2).1 with a2 | ⟨k2, o2⟩ <;>
    rw [hx1, hx2] at h3 <;> simp only [gelt, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, GT.i.injEq, GT.f.injEq, and_true, true_and, and_false, false_and] at h3 ⊢ <;> tauto

end Ind

/-! ## The model and KM's ground state -/

section Main

variable [Fintype F] {g : GD F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {KS : Finset (KC F Con Rol Ind)}

/-- **The joined interpretation is a model of the ontology.** -/
theorem jI_model (h : JOK g O KS) (hloc : KLocal KS) (hH : KHypClosed g.tr g.lrG O KS)
    (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hineq : EqGlobal.IneqOK O) : ModelE (jI g) O := by
  intro oc hoc d e hbody
  obtain ⟨⟨o, x⟩, hd⟩ := d
  rcases x with _ | ⟨k, w⟩
  · exact ind_sat h hloc hH hg hineq o oc hoc e hbody
  · exact tree_sat h hg hineq hd oc hoc e hbody

/-- Facts between individuals. -/
def IndFact : GA F Con Rol Ind → Prop
  | .c _ (.i _) => True
  | .r _ (.i _) (.i _) => True
  | _ => False

/-- **A fact of KM's state between individuals holds in the joined model.** -/
theorem jI_fact (h : JOK g O KS) {x : GA F Con Rol Ind} (hx : IndFact x)
    (hsub : SubsumedK ⟨∅, {.a x}⟩ KS) : holdsG (jI g) (dI g) x := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  obtain ⟨b, hb, hbt⟩ := satK h.sat hd (fun b hb => by have := hdn hb; simp at this)
  have hbx : b = .a x := by simpa using hdp hb
  subst hbx
  rcases x with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with a | ⟨k, o⟩
    · show g.J (.c B) (.i a)
      have : g.J (.c B) (g.nf (.i a)) := hbt
      rwa [h.fix] at this
    · exact hx.elim
  · rcases s with a | ⟨k, o⟩ <;> rcases t with b | ⟨k', o'⟩
    · show g.J (cnG g.tr (.out R a) (.i b)).1 (cnG g.tr (.out R a) (.i b)).2
      have : valC (cnG g.tr) g.nf g.J (encC g.tr (.r R (.i a) (.i b))) := hbt
      simp only [encC, encA, valC] at this
      obtain ⟨o'', ho⟩ := cnG_ind (tr := g.tr) (GP.out R a : GP Con Rol Ind) b
      rw [ho, h.fix, ← ho, (cnG_ok h.low).idem] at this
      exact this
    all_goals exact hx.elim

/-- **H5, completeness direction on KM's ground state**: a KM ground state
closed under Eq, Factor and Hyper at the individuals, with successor
contexts closed under the rules of `EqGlobal` and under KM's rules between
the ground context and its successors, of the right shape, without the empty
clause, has a model of the ontology in which every fact between individuals
of the state holds. -/
theorem km_eq_model [Fintype Ind] {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hK : KClosedC tr lr KS)
    (hH : KHypClosed tr lr O KS) (hsh : KShape tr KS) (hloc : KLocal KS)
    (hF : KForestClosed tr lr st gsucc KS) (hshF : EqGlobal.ShapeF st fr lrC)
    (hcl : EqGlobal.ClosedE O st fr lrC) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelE I O ∧
      ∀ x, IndFact x → SubsumedK ⟨∅, {.a x}⟩ KS → holdsG I ind x := by
  obtain ⟨nf, J, hid, -, hfix, hsat, hsupp, -⟩ := km_ground_eq_modelC hord hlow hK hsh
  let g : GD F Con Rol Ind Ctx := ⟨st, fr, lrC, gsucc, tr, lr, nf, J⟩
  have h : JOK g O KS := ⟨hord, hlow, hsh, hF, hshF, hcl, hfix, hid, hsat, hsupp⟩
  exact ⟨DJ g, jI g, dI g, jI_model h hloc hH hg hineq, fun x hx hs => jI_fact h hx hs⟩

end Main

end ContextCalculus.CBAlg.GroundEqModel
