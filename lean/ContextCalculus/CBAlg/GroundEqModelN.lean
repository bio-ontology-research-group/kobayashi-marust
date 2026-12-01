import ContextCalculus.CBAlg.GroundEqForestN
import ContextCalculus.CBAlg.GroundEqModel

/-!
# H5 (d), joined model with merges: `GroundEqModel` on the merged ground model

`GroundEqModel.km_eq_model` joins the ground model of `km_ground_eq_modelC`
(no merged individuals) with the trees of ordinary contexts below the
irreducible Skolem terms.  Here the same for the merged model of
`GroundEqN.model_n` (`valK nf J`, `J` on atoms over normal forms), built on a
body-free state `S` (KM's state with hypothesis clauses: `S = noBody KS`,
`GroundEqNBody`); docs/CB-ALGORITHM-PROOF.md section 4.56.

* Addresses `(b, none)` for **representatives** `b` (`nf (.i b) = .i b`) and
  `(b, some (k, w))` for the path `w` of the tree below `f_k(b)`, alive when
  `b` is a representative, `f_k(b)` is irreducible with a true atom over
  `f_k(b)` and `b` (`SkAliveN`), and the path is a node; the tree starts
  from `GroundEqForestN.gJ0N`.
* `jI`: concepts and roles of representatives from `J`; `f_i` of `(b, none)`
  is the element of `nf (f_i(b))` (an individual or a Skolem term of `b`:
  `owner`); trees as in `GroundEqModel`.
* **`tree_sat`** (every ontology clause at every tree node), **`ind_sat`**
  (at every representative: `GroundEqNHyp.geq_hyperN`, locality through
  `GroundEqNLoc.role_rep` in place of `KLocal`), **`jI_model`**,
  **`km_eq_modelN`**: KM's closed ground state, possibly with merged
  individuals and hypothesis clauses, has a model of the ontology in which
  every fact between individuals of the state holds.
-/

namespace ContextCalculus.CBAlg.GroundEqModelN

open ContextCalculus.PropRes ContextCalculus.CBAlg ContextCalculus.Exchange Ground EqPred EqPredC
  GroundEq GroundEqKM GroundEqC GroundEqForest GroundEqN GroundEqNK GroundEqNHyp GroundEqNLoc
  GroundEqJust GroundEqNBody GroundEqForestN
open ContextCalculus.CBAlg.GroundEqModel (Addr tden gelt tden_inj)

set_option linter.unusedSectionVars false

variable {F Con Rol Ind Ctx : Type} [DecidableEq F] [DecidableEq Con] [DecidableEq Rol]
  [DecidableEq Ind]

/-- The data of the joined model on the merged ground model. -/
structure GDN (F Con Rol Ind Ctx : Type) where
  st : EqGlobal.CS F Con Rol Ctx
  fr : F → ℕ
  lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ
  gsucc : Ind → F → Option Ctx
  tr : GT F Ind → ℕ
  lrG : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ
  nf : GT F Ind → GT F Ind
  J : GA F Con Rol Ind → Prop

/-- The hypotheses: a body-free closed ground state `S`, its successors, and
the merged model `(nf, J)` of `km_model_nH`, with owners kept. -/
structure JOKN (g : GDN F Con Rol Ind Ctx) (O : List (OClauseE F Con Rol))
    (S : Finset (KC F Con Rol Ind)) : Prop where
  ord : EqPred.OrdOK g.tr g.lrG
  shape : KShapeN g.tr S
  forest : KForestClosed g.tr g.lrG g.st g.gsucc S
  shapeF : EqGlobal.ShapeF g.st g.fr g.lrC
  closedE : EqGlobal.ClosedE O g.st g.fr g.lrC
  idem : ∀ u, g.nf (g.nf u) = g.nf u
  rep : ∀ o, ∃ b, g.nf (.i o) = .i b
  sat : ∀ c ∈ S, c.sat (valK g.nf g.J)
  supp : ∀ x, GAOK x → nfA g.nf x = x → g.J x → SuppN (lkC g.tr g.lrG) S g.nf g.J x
  jinv : JInv g.tr S
  owner : ∀ b, g.nf (.i b) = .i b → ∀ k j o, g.nf (.f k b) = .f j o → o = b

section Defs

variable (g : GDN F Con Rol Ind Ctx)

/-- The start node of the tree below `f_k(o)`. -/
noncomputable def start (o : Ind) (k : F) (v : Ctx) : EqGlobal.Node F Con Rol Ctx :=
  (v, EqGlobal.localM g.st g.fr g.lrC v 2 (gJ0N g.nf g.J o k))

/-- The node at a path of the tree below `f_k(o)`. -/
noncomputable def treeNode (o : Ind) (k : F) (w : List F) : Option (EqGlobal.Node F Con Rol Ctx) :=
  match g.gsucc o k with
  | none => none
  | some v => EqGlobal.nodeFrom g.st g.fr g.lrC (start g o k v) w

/-- `f_k(o)` is an element: `o` a representative, `f_k(o)` irreducible, with
a true atom over `f_k(o)` (and `o`). -/
def SkAliveN (o : Ind) (k : F) : Prop :=
  g.nf (.i o) = .i o ∧ g.nf (.f k o) = .f k o ∧ ∃ x, OverF o k x ∧ g.J x

def AliveA : Addr F Ind → Prop
  | (o, none) => g.nf (.i o) = .i o
  | (o, some (k, w)) => SkAliveN g o k ∧ (treeNode g o k w).isSome = true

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

open Classical in
noncomputable def toD (p : Addr F Ind) (dflt : DJ g) : DJ g :=
  if h : AliveA g p then ⟨p, h⟩ else dflt

/-- Roles between addresses. -/
def roleJ (R : Rol) : Addr F Ind → Addr F Ind → Prop
  | (o, none), (o', none) => g.J (.r R (.i o) (.i o'))
  | (o, none), (o', some (k, w')) => w' = [] ∧ o' = o ∧ nodeJ g o k [] (.i R) (some .y)
  | (o, some (k, w)), (o', none) => w = [] ∧ o' = o ∧ nodeJ g o k [] (.o R) (some .y)
  | (o, some (k, w)), (o', some (k', w')) => o' = o ∧ k' = k ∧
      ((∃ i, w = i :: w' ∧ nodeJ g o k w (.o R) (some .y)) ∨
        (∃ i, w' = i :: w ∧ nodeJ g o k w' (.i R) (some .y)))

/-- **The joined interpretation.** -/
noncomputable def jI : Interp F Con Rol (DJ g) where
  conc B d := match d.1 with
    | (o, none) => g.J (.c B (.i o))
    | (o, some (k, w)) => nodeJ g o k w (.c B) none
  role R d e := roleJ g R d.1 e.1
  fn i d := match d.1 with
    | (o, none) => toD g (gelt (g.nf (.f i o))) d
    | (o, some (k, w)) => toD g (tden o k w (nodeNF g o k w (some (.f i)))) d

end Defs

/-! ## Lookups -/

section Lookups

variable {g : GDN F Con Rol Ind Ctx}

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

variable [Fintype F] {g : GDN F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {S : Finset (KC F Con Rol Ind)} (h : JOKN g O S)

include h in
theorem facts_at {o : Ind} {k : F} (hk : SkAliveN g o k) {w : List F} {v' : Ctx}
    {nf' : EqGlobal.LT F → EqGlobal.LT F} {J' : EqGlobal.PS Con Rol → EqGlobal.LT F → Prop}
    (hn : treeNode g o k w = some (v', nf', J')) :
    ∃ v, g.gsucc o k = some v ∧ EqGlobal.FactsF g.st g.fr g.lrC (start g o k v) w v' nf' J' := by
  obtain ⟨v, hv, hn'⟩ := treeNode_some hn
  exact ⟨v, hv, ground_tree_factsN h.ord h.shape h.forest h.shapeF h.sat h.supp
    h.closedE hv hk.1 hk.2.1 w v' nf' J' hn'⟩

include h in
/-- The start node agrees with the merged ground interface on the atoms over
`x` and `y`. -/
theorem root_jint {o : Ind} {k : F} (hk : SkAliveN g o k) {v : Ctx} (hv : g.gsucc o k = some v)
    (q : EqGlobal.PS Con Rol) (t : EqGlobal.LT F) (ht : EqGlobal.trk g.fr t < 2) :
    (start g o k v).2.2 q t ↔ gJ0N g.nf g.J o k q t := by
  obtain ⟨hint, -⟩ := ground_startN h.ord h.shape h.forest h.shapeF h.sat h.supp hv hk.1 hk.2.1
  have hex : ∃ nf J, EqGlobal.LocalOK g.st g.fr g.lrC v 2 (gJ0N g.nf g.J o k) nf J :=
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

variable [Fintype F] {g : GDN F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {S : Finset (KC F Con Rol Ind)} (h : JOKN g O S)

/-- The element a local term denotes, if it is alive. -/
noncomputable def dlt (g : GDN F Con Rol Ind Ctx) (o : Ind) (k : F) (w : List F) (n : EqGlobal.LT F) :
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
theorem iface_tree {o : Ind} {k : F} (hk : SkAliveN g o k) {i : F} {p : List F} {v' u : Ctx}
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
theorem tree_agree {o : Ind} {k : F} (hk : SkAliveN g o k) {w : List F} {v' : Ctx}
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
      · show J' _ _ ↔ g.J (.c B (.i o))
        rw [hJ, root_jint h hk hv (.c B) (some .y) (by show 0 < 2; omega)]
        show (IfaceA _ ∧ valK g.nf g.J (.a (.c B (.i o)))) ↔ _
        simp only [valK, nfA, hk.1]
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
theorem tree_child {o : Ind} {k : F} (hk : SkAliveN g o k) {w : List F} {v' : Ctx}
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
  have hk : SkAliveN g o k := hd.1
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
        · exact hk.1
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

/-! ## Every ontology clause at every representative -/

section Ind

variable [Fintype F] {g : GDN F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {S : Finset (KC F Con Rol Ind)} (h : JOKN g O S)

/-- An atom over `f_k(o)` and `o` is over normal forms when `o` is a
representative and `f_k(o)` is irreducible. -/
theorem nfA_over {nf : GT F Ind → GT F Ind} {o : Ind} {k : F} (hrep : nf (.i o) = .i o)
    (hirr : nf (.f k o) = .f k o) {x : GA F Con Rol Ind} (hx : OverF o k x) : nfA nf x = x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · rcases u with a | ⟨k', o'⟩
    · exact hx.elim
    · obtain ⟨rfl, rfl⟩ := hx; simp [nfA, hirr]
  · rcases u with a | ⟨k', o'⟩ <;> rcases v with b | ⟨k'', o''⟩
    · exact hx.elim
    · obtain ⟨rfl, rfl, rfl⟩ := hx; simp [nfA, hrep, hirr]
    · obtain ⟨rfl, rfl, rfl⟩ := hx; simp [nfA, hrep, hirr]
    · exact hx.elim

theorem gaok_over {o : Ind} {k : F} {x : GA F Con Rol Ind} (hx : OverF o k x) : GAOK x := by
  rcases x with ⟨B, u⟩ | ⟨R, u, v⟩
  · trivial
  · rcases u with a | ⟨k', o'⟩ <;> rcases v with b | ⟨k'', o''⟩
    all_goals first | trivial | exact hx.elim

include h in
/-- **A Skolem element has a successor context.** -/
theorem gsucc_of {o : Ind} {k : F} (hk : SkAliveN g o k) : ∃ v, g.gsucc o k = some v := by
  obtain ⟨hrep, hirr, x, hO, hJ⟩ := hk
  obtain ⟨kc, hkc, hsm, -, -⟩ := h.supp x (gaok_over hO) (nfA_over hrep hirr hO) hJ
  have hM := isMaxKC_ofN h.ord h.shape hkc hsm
  obtain ⟨v, hv, -⟩ := h.forest.succ kc hkc o k x hM hO
  exact ⟨v, hv⟩

include h in
theorem alive_root {o : Ind} {k : F} (hk : SkAliveN g o k) : AliveA g (o, some (k, [])) := by
  obtain ⟨v, hv⟩ := gsucc_of h hk
  exact ⟨hk, by rw [treeNode_nil hv]; rfl⟩

/-- The representative `b` as an element. -/
def dI (g : GDN F Con Rol Ind Ctx) {b : Ind} (hb : g.nf (.i b) = .i b) : DJ g := ⟨(b, none), hb⟩

/-- A ground normal form as an address is alive. -/
def GAl (g : GDN F Con Rol Ind Ctx) (u : GT F Ind) : Prop := AliveA g (gelt u)

theorem gelt_inj {u u' : GT F Ind} (h : gelt u = gelt u') : u = u' := by
  rcases u with a | ⟨k, o⟩ <;> rcases u' with a' | ⟨k', o'⟩ <;>
    simp only [gelt, Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq,
      and_true] at h
  · rw [h]
  · obtain ⟨rfl, rfl⟩ := h; rfl

include h in
/-- **Concepts of ground elements are read from `J`.** -/
theorem conc_gelt {u : GT F Ind} (hu : g.nf u = u) (hA : GAl g u) (B : Con) :
    (jI g).conc B ⟨gelt u, hA⟩ ↔ g.J (.c B u) := by
  rcases u with a | ⟨k, o'⟩
  · exact Iff.rfl
  · show nodeJ g o' k [] (.c B) none ↔ _
    have hk : SkAliveN g o' k := hA.1
    obtain ⟨v', nf', J', hn⟩ := treeNode_iff.1 hA.2
    obtain ⟨v, hv, -⟩ := treeNode_some hn
    have h2 : start g o' k v = (v', nf', J') := by
      rw [treeNode_nil hv] at hn; exact Option.some.inj hn
    rw [nodeJ_of hn, show J' = (start g o' k v).2.2 by rw [h2],
      root_jint h hk hv (.c B) none (by show 1 < 2; omega)]
    show (IfaceA _ ∧ valK g.nf g.J (.a (.c B (.f k o')))) ↔ _
    simp only [valK, nfA, hu]
    exact ⟨fun h' => h'.2, fun h' => ⟨⟨trivial, fun q t he => by
      simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; simp [EqGlobal.SelfP]⟩, h'⟩⟩

include h in
/-- **Roles between a representative and a ground element are read from
`J`** (a Skolem element next to `b` is a Skolem term of `b`: `role_rep`). -/
theorem role_gelt {b : Ind} (hb : g.nf (.i b) = .i b) {u : GT F Ind} (hu : g.nf u = u)
    (hA : GAl g u) (R : Rol) :
    ((jI g).role R (dI g hb) ⟨gelt u, hA⟩ ↔ g.J (.r R (.i b) u)) ∧
    ((jI g).role R ⟨gelt u, hA⟩ (dI g hb) ↔ g.J (.r R u (.i b))) := by
  rcases u with a | ⟨k, o'⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · have hk : SkAliveN g o' k := hA.1
    have hrep' : g.nf (.i o') = .i o' := hk.1
    obtain ⟨v', nf', J', hn⟩ := treeNode_iff.1 hA.2
    obtain ⟨v, hv, -⟩ := treeNode_some hn
    have h2 : start g o' k v = (v', nf', J') := by
      rw [treeNode_nil hv] at hn; exact Option.some.inj hn
    have hJ' : nodeJ g o' k [] = (start g o' k v).2.2 := by rw [nodeJ_of hn, h2]
    have hns : ∀ q : EqGlobal.PS Con Rol, IfaceA (.p q (some NT.y) : GroundEqForest.LA F Con Rol) :=
      fun q => ⟨trivial, fun q' t he => by
        simp only [MA.p.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact EqGlobal.selfP_some _ _⟩
    have hgo : ∀ q : EqGlobal.PS Con Rol,
        nodeJ g o' k [] q (some .y) ↔ valK g.nf g.J (upE o' k (.p q (some .y))) := by
      intro q
      rw [hJ', root_jint h hk hv q (some .y) (by show 0 < 2; omega)]
      exact ⟨fun h' => h'.2, fun h' => ⟨hns q, h'⟩⟩
    constructor
    · show ([] = ([] : List F) ∧ o' = b ∧ nodeJ g b k [] (.i R) (some .y)) ↔
        g.J (.r R (.i b) (.f k o'))
      constructor
      · rintro ⟨-, rfl, hJ⟩
        have := (hgo (.i R)).1 hJ
        simpa only [upE, valK, nfA, hrep', hu] using this
      · intro hJ
        have hs := h.supp (.r R (.i b) (.f k o')) trivial (by simp only [nfA, hb, hu]) hJ
        have := role_rep h.jinv h.sat hb hs
        rw [hrep'] at this
        have ho : o' = b := by injection this
        subst ho
        refine ⟨rfl, rfl, (hgo (.i R)).2 ?_⟩
        simpa only [upE, valK, nfA, hb, hu] using hJ
    · show ([] = ([] : List F) ∧ b = o' ∧ nodeJ g o' k [] (.o R) (some .y)) ↔
        g.J (.r R (.f k o') (.i b))
      constructor
      · rintro ⟨-, rfl, hJ⟩
        have := (hgo (.o R)).1 hJ
        simpa only [upE, valK, nfA, hrep', hu] using this
      · intro hJ
        have hs := h.supp (.r R (.f k o') (.i b)) trivial (by simp only [nfA, hb, hu]) hJ
        have := role_rep' h.jinv h.sat hb hs
        rw [hrep'] at this
        have ho : o' = b := by injection this
        subst ho
        refine ⟨rfl, rfl, (hgo (.o R)).2 ?_⟩
        simpa only [upE, valK, nfA, hb, hu] using hJ

/-- The ground normal form of an element (only used at ground elements). -/
def ιg (g : GDN F Con Rol Ind Ctx) : DJ g → NF g.nf
  | ⟨(o', none), hA⟩ => ⟨.i o', hA⟩
  | ⟨(o', some (k, _)), hA⟩ => ⟨.f k o', hA.1.2.1⟩

/-- An element next to a representative is a ground element. -/
theorem adj_ground {b : Ind} {hb : g.nf (.i b) = .i b} {e' : DJ g} {R : Rol}
    (hR : (jI g).role R (dI g hb) e' ∨ (jI g).role R e' (dI g hb)) :
    ∃ (u : GT F Ind) (hA : GAl g u), e' = ⟨gelt u, hA⟩ ∧ (ιg g e').1 = u := by
  obtain ⟨⟨o', x⟩, hA⟩ := e'
  rcases x with _ | ⟨k, w⟩
  · exact ⟨.i o', hA, rfl, rfl⟩
  · have hw : w = [] := by
      rcases hR with hR | hR
      · exact hR.1
      · exact hR.1
    subst hw
    exact ⟨.f k o', hA, rfl, rfl⟩

include h in
/-- A true atom of `gIN` at `b` over the value of `f_i` makes that value an
element. -/
theorem skol_alive {b : Ind} (hb : g.nf (.i b) = .i b) {e' : ℕ → NF g.nf} {a : OA F Con Rol} {i : F}
    (hi : a.term? = some (.f i)) (hh : holdsO (gIN g.J h.idem) (gindN h.idem b) e' a) :
    GAl g (g.nf (.f i b)) := by
  have hu : g.nf (g.nf (.f i b)) = g.nf (.f i b) := h.idem _
  rcases hv : g.nf (.f i b) with a' | ⟨j, o'⟩
  · rw [hv] at hu; exact hu
  · have ho := h.owner b hb i j o' hv
    rw [ho] at hv
    have hirr : g.nf (.f j b) = .f j b := by rw [← hv]; exact hu
    have hfv : (evalO (gIN g.J h.idem) (gindN h.idem b) e' (.f i)).1 = .f j b := by
      rw [evalO_gIN h.idem hb]; exact hv
    have hx : ∃ x, OverF b j x ∧ g.J x := by
      cases a with
      | cx _ => cases hi
      | cn B t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        have : g.J (.c B (.f j b)) := by rw [← hfv]; exact hh
        exact ⟨.c B (.f j b), ⟨rfl, rfl⟩, this⟩
      | out R t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        have : g.J (.r R (g.nf (.i b)) (.f j b)) := by rw [← hfv]; exact hh
        rw [hb] at this
        exact ⟨.r R (.i b) (.f j b), ⟨rfl, rfl, rfl⟩, this⟩
      | inn R t =>
        simp only [OA.term?, Option.some.injEq] at hi; subst hi
        have : g.J (.r R (.f j b) (g.nf (.i b))) := by rw [← hfv]; exact hh
        rw [hb] at this
        exact ⟨.r R (.f j b) (.i b), ⟨rfl, rfl, rfl⟩, this⟩
    rw [ho]
    exact alive_root h ⟨hb, hirr, hx⟩

include h in
/-- **Every ontology clause holds at every representative of the joined
model** (`geq_hyperN`'s model on the normal forms, read through the ground
elements). -/
theorem ind_sat (hH : KHypClosed g.tr g.lrG O S) (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc)
    (hineq : EqGlobal.IneqOK O) {b : Ind} (hb : g.nf (.i b) = .i b) :
    ∀ oc ∈ O, ∀ e : ℕ → DJ g, (∀ a ∈ oc.body, holdsO (jI g) (dI g hb) e a) →
      (∃ a ∈ oc.head, holdsO (jI g) (dI g hb) e a) ∨
      (∃ q ∈ oc.heq, evalO (jI g) (dI g hb) e q.1 = evalO (jI g) (dI g hb) e q.2) ∨
      (∃ q ∈ oc.hne, evalO (jI g) (dI g hb) e q.1 ≠ evalO (jI g) (dI g hb) e q.2) := by
  classical
  intro oc hoc e hbody
  obtain ⟨hnoF, hguard, hguardE⟩ := hg oc hoc
  set e' : ℕ → NF g.nf := fun j => ιg g (e j)
  have hbf : ∀ oc ∈ O, ∀ a ∈ oc.body, a.hasF = false := fun oc hoc => (hg oc hoc).1
  have geq := fun oc₁ (hoc₁ : oc₁ ∈ O)
      (hb' : ∀ a ∈ oc₁.body, holdsO (gIN g.J h.idem) (gindN h.idem b) e' a) =>
    geq_hyperN h.idem h.sat h.supp hH hbf hb oc₁ hoc₁ e' hb'
  -- guarded neighbours are ground elements
  have hgr : ∀ j, (∃ gd ∈ oc.body, gd.guards j) →
      ∃ (u : GT F Ind) (hA : GAl g u), e j = ⟨gelt u, hA⟩ ∧ (e' j).1 = u := by
    rintro j ⟨gd, hgd, hgj⟩
    have hh := hbody gd hgd
    have hR : ∃ R, (jI g).role R (dI g hb) (e j) ∨ (jI g).role R (e j) (dI g hb) := by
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
    exact adj_ground hR
  -- atoms whose neighbour (if any) is a ground element, and the Skolem value alive
  have hatom : ∀ a ∈ oc.body ++ oc.head,
      (∀ i, a.term? = some (.f i) → GAl g (g.nf (.f i b))) →
      (holdsO (jI g) (dI g hb) e a ↔ holdsO (gIN g.J h.idem) (gindN h.idem b) e' a) := by
    intro a ha hF
    have hval : ∀ t : OT F, a.term? = some t →
        ∃ (u : GT F Ind) (hu : g.nf u = u) (hA : GAl g u),
          evalO (jI g) (dI g hb) e t = ⟨gelt u, hA⟩ ∧
          evalO (gIN g.J h.idem) (gindN h.idem b) e' t = ⟨u, hu⟩ := by
      intro t ht
      cases t with
      | z j =>
        obtain ⟨u, hA, he, hu⟩ := hgr j (hguard a ha j ht)
        refine ⟨u, by rw [← hu]; exact (e' j).2, hA, he, ?_⟩
        apply Subtype.ext; exact hu
      | f i =>
        have hA := hF i ht
        refine ⟨g.nf (.f i b), h.idem _, hA, ?_, ?_⟩
        · apply Subtype.ext
          exact toD_val hA
        · apply Subtype.ext
          exact evalO_gIN h.idem hb e' (.f i)
    cases a with
    | cx B =>
      show g.J (.c B (.i b)) ↔ g.J (.c B (g.nf (.i b)))
      rw [hb]
    | cn B t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).conc B (evalO (jI g) (dI g hb) e t) ↔
        (gIN g.J h.idem).conc B (evalO (gIN g.J h.idem) (gindN h.idem b) e' t)
      rw [h1, h2]; exact conc_gelt h hu hA B
    | out R t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).role R (dI g hb) (evalO (jI g) (dI g hb) e t) ↔
        (gIN g.J h.idem).role R (gindN h.idem b) (evalO (gIN g.J h.idem) (gindN h.idem b) e' t)
      rw [h1, h2]
      show _ ↔ g.J (.r R (g.nf (.i b)) u)
      rw [hb]; exact (role_gelt h hb hu hA R).1
    | inn R t =>
      obtain ⟨u, hu, hA, h1, h2⟩ := hval t rfl
      show (jI g).role R (evalO (jI g) (dI g hb) e t) (dI g hb) ↔
        (gIN g.J h.idem).role R (evalO (gIN g.J h.idem) (gindN h.idem b) e' t) (gindN h.idem b)
      rw [h1, h2]
      show _ ↔ g.J (.r R u (g.nf (.i b)))
      rw [hb]; exact (role_gelt h hb hu hA R).2
  have hbodyF : ∀ a ∈ oc.body, ∀ i, a.term? ≠ some (.f i) := by
    intro a ha i hi
    have := hnoF a ha
    simp [OA.hasF, hi] at this
  have hbodyG : ∀ a ∈ oc.body, holdsO (gIN g.J h.idem) (gindN h.idem b) e' a := fun a ha =>
    (hatom a (List.mem_append_left _ ha) (fun i hi => absurd hi (hbodyF a ha i))).1 (hbody a ha)
  -- values of equality terms
  have hterm : ∀ p ∈ oc.heq ++ oc.hne, ∀ t, (t = p.1 ∨ t = p.2) →
      ∃ u, (evalO (gIN g.J h.idem) (gindN h.idem b) e' t).1 = u ∧
        (∀ hA : GAl g u, evalO (jI g) (dI g hb) e t = ⟨gelt u, hA⟩) ∧
        (¬ GAl g u → evalO (jI g) (dI g hb) e t = dI g hb) := by
    intro p hp t ht
    cases t with
    | z j =>
      have hz : ∃ gd ∈ oc.body, gd.guards j := hguardE p hp j (ht.elim (fun h' => Or.inl h'.symm)
        (fun h' => Or.inr h'.symm))
      obtain ⟨u, hA, he, hu⟩ := hgr j hz
      refine ⟨u, hu, fun hA' => ?_, fun hn => absurd hA hn⟩
      show e j = _
      rw [he]
    | f i =>
      refine ⟨g.nf (.f i b), evalO_gIN h.idem hb e' (.f i), fun hA => ?_, fun hn => ?_⟩
      · apply Subtype.ext; exact toD_val hA
      · show toD g (gelt (g.nf (.f i b))) (dI g hb) = dI g hb
        unfold toD; exact dif_neg hn
  rcases geq oc hoc hbodyG with ⟨a, ha, hh⟩ | ⟨p, hp, hpe⟩ | ⟨p, hp, hpn⟩
  · left
    refine ⟨a, ha, (hatom a (List.mem_append_right _ ha) (fun i hi =>
      skol_alive h hb hi hh)).2 hh⟩
  · right; left
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_left _ hp
    obtain ⟨u1, hu1, t1a, t1b⟩ := hterm p hp' p.1 (Or.inl rfl)
    obtain ⟨u2, hu2, t2a, t2b⟩ := hterm p hp' p.2 (Or.inr rfl)
    have h12 : u1 = u2 := by rw [← hu1, ← hu2, hpe]
    subst h12
    by_cases hA : GAl g u1
    · rw [t1a hA, t2a hA]
    · rw [t1b hA, t2b hA]
  · right; right
    refine ⟨p, hp, ?_⟩
    have hp' : p ∈ oc.heq ++ oc.hne := List.mem_append_right _ hp
    have halive : ∀ t, (t = p.1 ∨ t = p.2) →
        GAl g (evalO (gIN g.J h.idem) (gindN h.idem b) e' t).1 := by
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
        rw [evalO_gIN h.idem hb e' (.f i)]
        obtain ⟨oc', hoc', hsub, hheq, hhne, a', hhead, hterm'⟩ := hcr
        rcases geq oc' hoc' (fun a ha => hbodyG a (hsub a ha)) with ⟨a, ha, hh⟩ | ⟨q, hq, -⟩ |
            ⟨q, hq, -⟩
        · rw [hhead, List.mem_singleton] at ha
          subst ha
          exact skol_alive h hb hterm' hh
        · rw [hheq] at hq; cases hq
        · rw [hhne] at hq; cases hq
    obtain ⟨u1, hu1, t1a, -⟩ := hterm p hp' p.1 (Or.inl rfl)
    obtain ⟨u2, hu2, t2a, -⟩ := hterm p hp' p.2 (Or.inr rfl)
    have hA1 : GAl g u1 := hu1 ▸ halive p.1 (Or.inl rfl)
    have hA2 : GAl g u2 := hu2 ▸ halive p.2 (Or.inr rfl)
    rw [t1a hA1, t2a hA2]
    intro heq
    have h3 := gelt_inj (congrArg Subtype.val heq)
    apply hpn
    apply Subtype.ext
    rw [hu1, hu2, h3]

end Ind

/-! ## The model and KM's ground state -/

section Main

variable [Fintype F] {g : GDN F Con Rol Ind Ctx} {O : List (OClauseE F Con Rol)}
  {S : Finset (KC F Con Rol Ind)}

/-- **The joined interpretation is a model of the ontology.** -/
theorem jI_model (h : JOKN g O S) (hH : KHypClosed g.tr g.lrG O S)
    (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hineq : EqGlobal.IneqOK O) : ModelE (jI g) O := by
  intro oc hoc d e hbody
  obtain ⟨⟨o, x⟩, hd⟩ := d
  rcases x with _ | ⟨k, w⟩
  · exact ind_sat h hH hg hineq hd oc hoc e hbody
  · exact tree_sat h hg hineq hd oc hoc e hbody

/-- The representative of an individual. -/
noncomputable def repOf (g : GDN F Con Rol Ind Ctx) (hrep : ∀ o, ∃ b, g.nf (.i o) = .i b) (o : Ind) :
    Ind :=
  Classical.choose (hrep o)

theorem repOf_spec (hrep : ∀ o, ∃ b, g.nf (.i o) = .i b) (o : Ind) :
    g.nf (.i o) = .i (repOf g hrep o) :=
  Classical.choose_spec (hrep o)

/-- An individual denotes the element of its representative. -/
noncomputable def indJ (g : GDN F Con Rol Ind Ctx) (hrep : ∀ o, ∃ b, g.nf (.i o) = .i b)
    (hid : ∀ u, g.nf (g.nf u) = g.nf u) (o : Ind) : DJ g :=
  ⟨(repOf g hrep o, none), by
    show g.nf (.i (repOf g hrep o)) = .i (repOf g hrep o)
    rw [← repOf_spec hrep o]; exact hid _⟩

/-- **A body-free fact of the state between individuals holds in the joined
model.** -/
theorem jI_fact (h : JOKN g O S) {x : GA F Con Rol Ind} (hx : GroundEqModel.IndFact x)
    (hsub : SubsumedK ⟨∅, {.a x}⟩ S) : holdsG (jI g) (indJ g h.rep h.idem) x := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  obtain ⟨y, hy, hyt⟩ := h.sat d hd (fun b hb => by have := hdn hb; simp at this)
  have hyx : y = .a x := by simpa using hdp hy
  subst hyx
  have hv : g.J (nfA g.nf x) := hyt
  rcases x with ⟨B, t⟩ | ⟨R, s, t⟩
  · rcases t with a | ⟨k, o⟩
    · show g.J (.c B (.i (repOf g h.rep a)))
      rw [← repOf_spec h.rep a]; exact hv
    · exact hx.elim
  · rcases s with a | ⟨k, o⟩ <;> rcases t with a' | ⟨k', o'⟩
    · show g.J (.r R (.i (repOf g h.rep a)) (.i (repOf g h.rep a')))
      rw [← repOf_spec h.rep a, ← repOf_spec h.rep a']; exact hv
    all_goals exact hx.elim

/-- **A body-free equation of the state between individuals holds in the
joined model**: merged individuals denote one element. -/
theorem jI_eq (h : JOKN g O S) {a b : Ind} (hsub : SubsumedK ⟨∅, {.e (.i a) (.i b)}⟩ S) :
    indJ g h.rep h.idem a = indJ g h.rep h.idem b := by
  obtain ⟨d, hd, hdn, hdp⟩ := hsub
  obtain ⟨y, hy, hyt⟩ := h.sat d hd (fun b hb => by have := hdn hb; simp at this)
  have hyx : y = .e (.i a) (.i b) := by simpa using hdp hy
  subst hyx
  have hv : g.nf (.i a) = g.nf (.i b) := hyt
  rw [repOf_spec h.rep a, repOf_spec h.rep b] at hv
  apply Subtype.ext
  show (repOf g h.rep a, none) = (repOf g h.rep b, none)
  rw [GT.i.inj hv]

/-- **H5 with merged individuals, completeness direction on KM's ground
state**: a KM ground state whose body-free part is closed under Eq, Factor
and Hyper at the individuals and under the exchange with closed successor
contexts, of the shape `KShapeH` (hypothesis clauses allowed), with the
justification invariant and an owner-major order, has a model of the
ontology in which every fact between individuals of the state holds and
merged individuals denote one element.  No `KLocal`, no `NoIndK`. -/
theorem km_eq_modelN [Fintype Ind] {st : EqGlobal.CS F Con Rol Ctx} {fr : F → ℕ}
    {lrC : Ctx → Bool × EqGlobal.GA F Con Rol → ℕ} {gsucc : Ind → F → Option Ctx}
    {tr : GT F Ind → ℕ} {lr : Bool × MA (GT F Ind) (GP Con Rol Ind) → ℕ}
    {KS : Finset (KC F Con Rol Ind)}
    (hord : EqPred.OrdOK tr lr) (hlow : IndLow tr) (hsym : SymMono tr lr)
    (hinj : Function.Injective tr) (hom : GroundEqNOwner.OwnerMajor tr)
    (hK : KClosedC tr lr (noBody KS)) (hH : KHypClosed tr lr O (noBody KS)) (hsh : KShapeH tr KS)
    (hJ : JInv tr KS) (hF : KForestClosed tr lr st gsucc (noBody KS))
    (hshF : EqGlobal.ShapeF st fr lrC) (hcl : EqGlobal.ClosedE O st fr lrC)
    (hg : ∀ oc ∈ O, EqGlobal.GuardedE oc) (hineq : EqGlobal.IneqOK O) :
    ∃ (D : Type) (I : Interp F Con Rol D) (ind : Ind → D), ModelE I O ∧
      (∀ x, GroundEqModel.IndFact x → SubsumedK ⟨∅, {.a x}⟩ KS → holdsG I ind x) ∧
      ∀ a b, SubsumedK ⟨∅, {.e (.i a) (.i b)}⟩ KS → ind a = ind b := by
  obtain ⟨nf, J, hid, hdec, hsat, hsupp, hprod⟩ := km_model_nH hord hlow hsym hK hsh
  let g : GDN F Con Rol Ind Ctx := ⟨st, fr, lrC, gsucc, tr, lr, nf, J⟩
  have h : JOKN g O (noBody KS) :=
    { ord := hord
      shape := kshapeN_noBody hsh
      forest := hF
      shapeF := hshF
      closedE := hcl
      idem := hid
      rep := fun o => by
        obtain ⟨b, hb, -⟩ := gindN_rep hid hdec hlow o
        exact ⟨b, hb⟩
      sat := fun c hc => hsat c (noBody_sub KS hc) (mem_noBody.1 hc).2
      supp := hsupp
      jinv := jinv_noBody hJ
      owner := fun b hb k j o h' => owner_repH hJ hsat hlow hinj hom hdec hprod hb h' }
  exact ⟨DJ g, jI g, indJ g h.rep h.idem, jI_model h hH hg hineq,
    fun x hx hs => jI_fact h hx (subsumed_noBody hs (fun y hy => by simp at hy)),
    fun a b hs => jI_eq h (subsumed_noBody hs (fun y hy => by simp at hy))⟩

end Main


end ContextCalculus.CBAlg.GroundEqModelN
