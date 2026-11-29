import ContextCalculus.KoncludeHT.NModel
import ContextCalculus.KoncludeHT.QOpt

/-!
# Konclude's optimized blocking with nominals: model construction

`NOFinal T G cb` combines `NFinal` (a finished clash-free SHOIQ + Self
forest under the nominal nodes, with lateral edges and the NN condition)
with `OFinal`'s blocking conditions (`QOpt.lean`): every directly blocked
node passes Konclude's test B1–B5 against its blocker `G.rep y` (an
unblocked blockable node, anywhere in the forest), by the c-path when
`cb y` holds and by the a-path otherwise.  B3a and B4 count the neighbours
of the blocker other than its parent (`NGraph.ONbr`: children, lateral
nominals, the blocker itself over a loop), as the port's test does on the
nominal state (`KPortN.KTestN`).  Two conditions are new:

* `db_par`: the parent of a blocked node is blockable (nominal nodes and
  their children are never blocked);
* `cb_par`: a c-path blocker is not the parent of the blocked node.  Folding
  a c-blocked node onto its own parent would turn the edge into a loop, which
  `¬∃R.Self` at the parent forbids; B1–B5 do not exclude this.

The model (`notab`): paths below the nominal nodes; an a-blocked child
jumps to its blocker (the copy keeps the blocked node's parent as its
predecessor), a c-blocked child is folded onto a fixed path of its blocker
(`ndp`); nominal nodes are single elements and keep their lateral edges to
every copy.  `nomodel_of_final`: a model of TBox and ABox.
-/

namespace ContextCalculus.KoncludeHT

/-- The neighbours of `w` other than its parent. -/
def NGraph.ONbr (G : NGraph) (H : List RIA) (w : QNode) (R : Role) (z : QNode) : Prop :=
  G.NNbr H w R z ∧ z ≠ w.dropLast

/-- A finished, clash-free SHOIQ + Self graph with Konclude's optimized
blocking. -/
structure NOFinal (T : XTerm) (G : NGraph) (cb : QNode → Prop) : Prop where
  root_out : [] ∉ G.nodes
  tree : ∀ x k, x ++ [k] ∈ G.nodes → x ≠ [] → x ∈ G.nodes
  nom_unb : ∀ o ∈ G.nodes, o.length = 1 → ¬ G.blk o
  down : ∀ x k, G.blk x → G.blk (x ++ [k])
  rep_node : ∀ x k, x ≠ [] → ¬ G.blk x → x ++ [k] ∈ G.nodes →
    G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) ∧ 2 ≤ (G.rep (x ++ [k])).length
  rep_self : ∀ y, ¬ G.blk y → G.rep y = y
  db_par : ∀ x k, G.DB x k → 2 ≤ x.length
  cb_blk : ∀ y, cb y → G.blk y
  cb_par : ∀ y, cb y → G.rep y ≠ y.dropLast
  /-- B1 -/
  sub : ∀ x k, G.DB x k → G.label (x ++ [k]) ⊆ G.label (G.rep (x ++ [k]))
  /-- B2 -/
  b2 : ∀ x k, G.DB x k → ∀ s ∈ G.label (G.rep (x ++ [k])), ∀ S f, s.allFiller = some (S, f) →
    ∀ r' ∈ G.erole (x ++ [k]), (SubRole T.rias r'.inverse S → f ∈ G.label x) ∧
      ∀ R : Role, R.name ∈ T.trans → SubRole T.rias r'.inverse R → SubRole T.rias R S →
        s.retarget R ∈ G.label x
  /-- B3, c-path -/
  b3c : ∀ x k, G.DB x k → cb (x ++ [k]) → ∀ s ∈ G.label (G.rep (x ++ [k])), ∀ n S c,
    s.atMostPart = some (n, S, c) → ∀ r' ∈ G.erole (x ++ [k]), SubRole T.rias r'.inverse S →
      (⟨c, true⟩ : XS) ∈ G.label x
  /-- B5, c-path -/
  b5 : ∀ x k, G.DB x k → cb (x ++ [k]) → ∀ s ∈ G.label x, ∀ n R f, s.genPart = some (n, R, f) →
    2 ≤ n → G.Nbr T.rias x R (x ++ [k]) → f.flip ∈ G.label (x ++ [k])
  /-- B3, a-path -/
  b3a : ∀ x k, G.DB x k → ¬ cb (x ++ [k]) → ∀ s ∈ G.label (G.rep (x ++ [k])), ∀ n S c,
    s.atMostPart = some (n, S, c) → ∀ r' ∈ G.erole (x ++ [k]), SubRole T.rias r'.inverse S →
      (⟨c, true⟩ : XS) ∈ G.label x ∨ ∀ ys : List QNode, ys.Nodup →
        (∀ z ∈ ys, G.ONbr T.rias (G.rep (x ++ [k])) S z ∧ (⟨c, false⟩ : XS) ∈ G.label z) →
          ys.length < n
  /-- B4, a-path -/
  b4 : ∀ x k, G.DB x k → ¬ cb (x ++ [k]) → ∀ s ∈ G.label (G.rep (x ++ [k])), ∀ n S f,
    s.genPart = some (n, S, f) →
      (∃ r' ∈ G.erole (x ++ [k]), SubRole T.rias r'.inverse S ∧ f ∈ G.label x) ∨
      ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧
        ∀ z ∈ ys, G.ONbr T.rias (G.rep (x ++ [k])) S z ∧ f ∈ G.label z
  /-- Directly blocked nodes are clash-free and saturated under the domain rule. -/
  dclash : ∀ x k, G.DB x k → ∀ c, ¬ ((⟨c, false⟩ : XS) ∈ G.label (x ++ [k]) ∧
    (⟨c, true⟩ : XS) ∈ G.label (x ++ [k]))
  ddomain : ∀ x k, G.DB x k → ∀ δ ∈ T.domains, G.Nbr T.rias (x ++ [k]) δ.role x →
    δ.cons ∈ G.label (x ++ [k])
  lat_symm : ∀ x y r, r ∈ G.lat x y → r.inverse ∈ G.lat y x
  lat_node : ∀ x y r, r ∈ G.lat x y →
    x ∈ G.nodes ∧ y ∈ G.nodes ∧ ¬ G.blk x ∧ ¬ G.blk y ∧ (x.length = 1 ∨ y.length = 1)
  lat_tree : ∀ x y r, r ∈ G.lat x y → y ≠ x.dropLast
  ind_node : ∀ i, G.ind i ∈ G.nodes ∧ (G.ind i).length = 1
  noW : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, s.NoW
  selfNeg : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ r, (⟨.self r, true⟩ : XS) ∈ G.label x →
    Simple T r ∧ ¬ G.NNbr T.rias x r x
  nomPos : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ i, (⟨.nom i, false⟩ : XS) ∈ G.label x → x = G.ind i
  nomNeg : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ i, (⟨.nom i, true⟩ : XS) ∈ G.label x → x ≠ G.ind i
  clash : ∀ x ∈ G.nodes, ¬ G.blk x →
    (∀ c, ¬ ((⟨c, false⟩ : XS) ∈ G.label x ∧ (⟨c, true⟩ : XS) ∈ G.label x)) ∧
    (⟨.bottom, false⟩ : XS) ∉ G.label x ∧ (⟨.top, true⟩ : XS) ∉ G.label x ∧
    ∀ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∉ G.label x
  not : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p, s.notPart = some p → p ∈ G.label x
  and : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p q, s.andParts = some (p, q) →
    p ∈ G.label x ∧ q ∈ G.label x
  or : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ p q, s.orParts = some (p, q) →
    p ∈ G.label x ∨ q ∈ G.label x
  rule : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ t ∈ ρ.trig, t ∈ G.label x) →
    ρ.cons ∈ G.label x
  domain : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ δ ∈ T.domains, ∀ y, G.NNbr T.rias x δ.role y →
    δ.cons ∈ G.label x
  all : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ r f, s.allFiller = some (r, f) →
    ∀ y, G.NNbr T.rias x r y → f ∈ G.label y
  allTrans : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ S f, s.allFiller = some (S, f) →
    ∀ R : Role, R.name ∈ T.trans → SubRole T.rias R S → ∀ y, G.NNbr T.rias x R y →
      s.retarget R ∈ G.label y
  atLeast : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r f, s.atLeastPart = some (n, r, f) →
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, G.NNbr T.rias x r y ∧ f ∈ G.label y
  ex : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ r f, s.exFiller = some (r, f) →
    ∃ y, G.NNbr T.rias x r y ∧ f ∈ G.label y
  atMost : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r c, s.atMostPart = some (n, r, c) →
    Simple T r ∧
    (∀ y, G.NNbr T.rias x r y → (⟨c, false⟩ : XS) ∈ G.label y ∨ (⟨c, true⟩ : XS) ∈ G.label y) ∧
    ∀ ys : List QNode, ys.Nodup →
      (∀ y ∈ ys, G.NNbr T.rias x r y ∧ (⟨c, true⟩ : XS) ∉ G.label y) → ys.length ≤ n
  nn : ∀ o ∈ G.nodes, o.length = 1 → ∀ s ∈ G.label o, ∀ n r c, s.atMostPart = some (n, r, c) →
    ∀ t, 2 ≤ t.length → ∀ r' ∈ G.lat o t, SubRole T.rias r' r → (⟨c, true⟩ : XS) ∈ G.label t

/-! ## Paths -/

inductive NOPath (G : NGraph) (cb : QNode → Prop) : QPath → Prop
  | nom {o : QNode} : o ∈ G.nodes → o.length = 1 → NOPath G cb [(o, o)]
  | step {e : QNode × QNode} {q : QPath} (k : Nat) : NOPath G cb (e :: q) → e.1 ++ [k] ∈ G.nodes →
      ¬ cb (e.1 ++ [k]) → NOPath G cb ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q)

def NODom (G : NGraph) (cb : QNode → Prop) : Type := {p : QPath // NOPath G cb p}

variable {T : XTerm} {G : NGraph} {cb : QNode → Prop}

theorem NOPath.ne_nil {p : QPath} (h : NOPath G cb p) : p ≠ [] := by cases h <;> simp

section Paths

variable (hG : NOFinal T G cb)
include hG

theorem no_ne_nil {x : QNode} (h : x ∈ G.nodes) : x ≠ [] := fun e => hG.root_out (e ▸ h)

theorem NOFinal.child_rep {x : QNode} {k : Nat} (hx : x ∈ G.nodes) (hb : ¬ G.blk x)
    (hy : x ++ [k] ∈ G.nodes) :
    G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) ∧ 2 ≤ (G.rep (x ++ [k])).length ∧
      G.label (x ++ [k]) ⊆ G.label (G.rep (x ++ [k])) := by
  obtain ⟨h1, h2, h3⟩ := hG.rep_node x k (no_ne_nil hG hx) hb hy
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hyb : G.blk (x ++ [k])
  · exact hG.sub x k ⟨hb, hy, hyb⟩
  · rw [hG.rep_self _ hyb]

theorem NOPath.tl_spec {p : QPath} (h : NOPath G cb p) :
    tl p ∈ G.nodes ∧ ¬ G.blk (tl p) ∧ tl' p ∈ G.nodes ∧
      (p.length = 1 → tl p = tl' p ∧ (tl p).length = 1) ∧ (p.length ≠ 1 → 2 ≤ (tl p).length) := by
  induction h with
  | nom ho hl => exact ⟨ho, hG.nom_unb _ ho hl, ho, fun _ => ⟨rfl, hl⟩, fun h => absurd rfl h⟩
  | step k hq hy hcb ih =>
      rename_i e q
      obtain ⟨h1, h2, h3, -⟩ := hG.child_rep (x := e.1) ih.1 ih.2.1 hy
      exact ⟨h1, h2, hy, fun h => by simp at h, fun _ => h3⟩

theorem NOPath.nom_of_len {p : QPath} (h : NOPath G cb p) (hl : (tl p).length = 1) :
    p = [(tl p, tl p)] := by
  cases h with
  | nom _ _ => rfl
  | step k hq hy _ =>
      have ih := hq.tl_spec hG
      have := (hG.child_rep ih.1 ih.2.1 hy).2.2.1
      simp only [tl, List.headD_cons] at hl this
      omega

theorem nodom_nom {p q : NODom G cb} (h : tl p.1 = tl q.1) (hl : (tl p.1).length = 1) : p = q := by
  apply Subtype.ext
  rw [p.2.nom_of_len hG hl, q.2.nom_of_len hG (h ▸ hl), h]

end Paths

theorem NOPath.pred {e : QNode × QNode} {q : QPath} (h : NOPath G cb (e :: q)) (hq : q ≠ []) :
    NOPath G cb q ∧ ∃ k, e.2 = tl q ++ [k] ∧ e.1 = G.rep e.2 ∧ e.2 ∈ G.nodes ∧ ¬ cb e.2 := by
  cases h with
  | nom _ _ => exact absurd rfl hq
  | step k hq' hy hcb => exact ⟨hq', k, by simp [tl], rfl, hy, hcb⟩

theorem NOPath.step' {p : QPath} (hp : NOPath G cb p) {k : Nat} (hy : tl p ++ [k] ∈ G.nodes)
    (hcb : ¬ cb (tl p ++ [k])) : NOPath G cb ((G.rep (tl p ++ [k]), tl p ++ [k]) :: p) := by
  rcases p with _ | ⟨e, q⟩
  · exact absurd rfl hp.ne_nil
  · exact .step k hp hy hcb

theorem exists_nopath (hG : NOFinal T G cb) : ∀ (n : Nat) (z : QNode), z.length = n →
    z ∈ G.nodes → ¬ G.blk z → ∃ p : QPath, NOPath G cb p ∧ tl p = z ∧ tl' p = z := by
  intro n
  induction n with
  | zero => intro z hz hn _; exact absurd (List.length_eq_zero_iff.1 hz) (no_ne_nil hG hn)
  | succ m ih =>
      intro z hz hn hb
      have hne := no_ne_nil hG hn
      have hsplit := (List.dropLast_append_getLast hne).symm
      by_cases hx : z.dropLast = []
      · refine ⟨[(z, z)], .nom hn ?_, rfl, rfl⟩
        have := congrArg List.length hsplit; rw [hx] at this; simpa using this
      · have hxn : z.dropLast ∈ G.nodes := hG.tree _ _ (hsplit ▸ hn) hx
        have hxb : ¬ G.blk z.dropLast := fun h => hb (hsplit ▸ hG.down _ _ h)
        obtain ⟨p, hp, htl, -⟩ := ih z.dropLast (by simp [hz]) hxn hxb
        rcases p with _ | ⟨e, q⟩
        · cases hp
        simp only [tl, List.headD_cons] at htl
        have hy : e.1 ++ [z.getLast hne] ∈ G.nodes := by rw [htl, ← hsplit]; exact hn
        have hcb : ¬ cb (e.1 ++ [z.getLast hne]) := by
          rw [htl, ← hsplit]; exact fun h => hb (hG.cb_blk _ h)
        refine ⟨_, .step _ hp hy hcb, ?_, ?_⟩
        · simp only [tl, List.headD_cons]; rw [htl, ← hsplit, hG.rep_self _ hb]
        · simp only [tl', List.headD_cons]; rw [htl, ← hsplit]

/-- A fixed path standing for an unblocked node (with a fallback). -/
noncomputable def ndp (G : NGraph) (cb : QNode → Prop) (d : NODom G cb) (z : QNode) : NODom G cb := by
  classical
  exact if h : ∃ p : NODom G cb, tl p.1 = z ∧ tl' p.1 = z then Classical.choose h else d

theorem ndp_spec (hG : NOFinal T G cb) (d : NODom G cb) {z : QNode} (hz : z ∈ G.nodes)
    (hb : ¬ G.blk z) : tl (ndp G cb d z).1 = z ∧ tl' (ndp G cb d z).1 = z := by
  obtain ⟨p, hp, h1, h2⟩ := exists_nopath hG _ z rfl hz hb
  have h : ∃ p : NODom G cb, tl p.1 = z ∧ tl' p.1 = z := ⟨⟨p, hp⟩, h1, h2⟩
  simp only [ndp, dif_pos h]
  exact Classical.choose_spec h

/-! ## Edges -/

def NOCE (H : List RIA) (G : NGraph) (cb : QNode → Prop) (p : NODom G cb) (r : Role)
    (q : NODom G cb) : Prop :=
  ∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
    ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r

def NOFE (H : List RIA) (G : NGraph) (cb : QNode → Prop) (p : NODom G cb) (r : Role)
    (q : NODom G cb) : Prop :=
  ∃ k, tl p.1 ++ [k] ∈ G.nodes ∧ cb (tl p.1 ++ [k]) ∧ q = ndp G cb p (G.rep (tl p.1 ++ [k])) ∧
    ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r

/-- Tree edges of the unravelling, foldings, lateral edges, `Self` loops. -/
def NOE (H : List RIA) (G : NGraph) (cb : QNode → Prop) (p : NODom G cb) (r : Role)
    (q : NODom G cb) : Prop :=
  NOCE H G cb p r q ∨ NOCE H G cb q r.inverse p ∨ NOFE H G cb p r q ∨ NOFE H G cb q r.inverse p ∨
    (∃ r' ∈ G.lat (tl p.1) (tl q.1), SubRole H r' r) ∨ (q = p ∧ G.Loop H (tl p.1) r)

noncomputable def nstepOf (p : NODom G cb) (y : QNode) : NODom G cb := by
  classical
  exact if h : NOPath G cb ((G.rep y, y) :: p.1) then ⟨_, h⟩ else p

/-- The model element of a child `y` of the last node of `p`. -/
noncomputable def nimgC (p : NODom G cb) (y : QNode) : NODom G cb := by
  classical
  exact if cb y then ndp G cb p (G.rep y) else nstepOf p y

noncomputable def npar (p : NODom G cb) : NODom G cb := by
  classical
  exact if h : NOPath G cb p.1.tail then ⟨_, h⟩ else p

/-- The model element standing for a graph neighbour `y` of the last node. -/
noncomputable def nimg (p : NODom G cb) (y : QNode) : NODom G cb := by
  classical
  exact if ∃ k, y = tl p.1 ++ [k] then nimgC p y else if y = (tl p.1).dropLast then npar p
    else if y = tl p.1 then p else ndp G cb p y

/-- The graph node a model neighbour of `p` stands for. -/
def oback (p q : NODom G cb) : QNode :=
  if q.1 = p.1.tail then (tl p.1).dropLast else if q.1 = p.1 then tl p.1 else tl' q.1

theorem oback_self (p : NODom G cb) : oback p p = tl p.1 := by
  have : p.1 ≠ p.1.tail := by
    intro h; have := congrArg List.length h; have := p.2.ne_nil
    rcases p with ⟨_ | _, _⟩ <;> simp_all
  simp only [oback, if_neg this, if_true]

theorem oback_par (p : NODom G cb) (h : NOPath G cb p.1.tail) : oback p (npar p) = (tl p.1).dropLast := by
  have : (npar p).1 = p.1.tail := by simp [npar, h]
  simp only [oback, if_pos this]

theorem ne_dropLast {x : QNode} (h : x ≠ []) : x ≠ x.dropLast := by
  intro e; have := congrArg List.length e; rw [List.length_dropLast] at this
  have : x.length ≠ 0 := by simpa using h
  omega

section Tab

variable (hG : NOFinal T G cb)
include hG

theorem otl (p : NODom G cb) : tl p.1 ∈ G.nodes ∧ ¬ G.blk (tl p.1) :=
  ⟨(p.2.tl_spec hG).1, (p.2.tl_spec hG).2.1⟩

theorem otl_ne (p : NODom G cb) : tl p.1 ≠ [] := no_ne_nil hG (otl hG p).1

theorem NOE.symm {H : List RIA} (hH : H = T.rias) {p q : NODom G cb} {r : Role}
    (h : NOE H G cb p r q) : NOE H G cb q r.inverse p := by
  subst hH
  rcases h with h | h | h | h | ⟨r', h3, h4⟩ | ⟨rfl, r', h3, h4 | h4⟩
  · exact Or.inr (Or.inl (by simpa using h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r'.inverse, hG.lat_symm _ _ _ h3, h4.inverse⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inr h4.inverse⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inl (by simpa using h4.inverse)⟩))))

omit hG in
theorem NOE.mono {H : List RIA} {p q : NODom G cb} {r s : Role} (hrs : SubRole H r s)
    (h : NOE H G cb p r q) : NOE H G cb p s q := by
  rcases h with ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩ | ⟨k, h0, hc, h1, r', h2, h3⟩ |
    ⟨k, h0, hc, h1, r', h2, h3⟩ | ⟨r', h3, h4⟩ | ⟨rfl, r', h3, h4 | h4⟩
  · exact Or.inl ⟨k, h1, r', h2, h3.trans hrs⟩
  · exact Or.inr (Or.inl ⟨k, h1, r', h2, h3.trans hrs.inverse⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, h0, hc, h1, r', h2, h3.trans hrs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h0, hc, h1, r', h2, h3.trans hrs.inverse⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', h3, h4.trans hrs⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inl (h4.trans hrs)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inr (h4.trans hrs)⟩))))

theorem imgC_spec (p : NODom G cb) {r : Role} {y : QNode} (hy : G.ChildNbr T.rias (tl p.1) r y) :
    NOE T.rias G cb p r (nimgC p y) ∧ G.label y ⊆ G.label (tl (nimgC p y).1) ∧
      G.Nbr T.rias (tl p.1) r y ∧ (¬ cb y → (nimgC p y).1 = (G.rep y, y) :: p.1) := by
  classical
  obtain ⟨hyn, k, rfl, r', hr', hsub⟩ := hy
  have hz := otl hG p
  have hc := hG.child_rep hz.1 hz.2 hyn
  refine ⟨?_, ?_, ⟨hz.1, hyn, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩, ?_⟩
  · by_cases hcb : cb (tl p.1 ++ [k])
    · have : nimgC p (tl p.1 ++ [k]) = ndp G cb p (G.rep (tl p.1 ++ [k])) := by simp [nimgC, hcb]
      rw [this]
      exact Or.inr (Or.inr (Or.inl ⟨k, hyn, hcb, rfl, r', hr', hsub⟩))
    · have hp := p.2.step' (hy := hyn) hcb
      have : nimgC p (tl p.1 ++ [k]) = ⟨_, hp⟩ := by simp [nimgC, hcb, nstepOf, hp]
      rw [this]
      exact Or.inl ⟨k, rfl, r', hr', hsub⟩
  · by_cases hcb : cb (tl p.1 ++ [k])
    · have : nimgC p (tl p.1 ++ [k]) = ndp G cb p (G.rep (tl p.1 ++ [k])) := by simp [nimgC, hcb]
      rw [this, (ndp_spec hG p hc.1 hc.2.1).1]
      exact hc.2.2.2
    · have hp := p.2.step' (hy := hyn) hcb
      have : nimgC p (tl p.1 ++ [k]) = ⟨_, hp⟩ := by simp [nimgC, hcb, nstepOf, hp]
      rw [this]
      simpa [tl] using hc.2.2.2
  · intro hcb
    have hp := p.2.step' (hy := hyn) hcb
    simp [nimgC, hcb, nstepOf, hp]

omit hG in
theorem nimg_child (p : NODom G cb) {y : QNode} (h : ∃ k, y = tl p.1 ++ [k]) :
    nimg p y = nimgC p y := by
  classical
  simp only [nimg, if_pos h]

theorem nimg_self (p : NODom G cb) : nimg p (tl p.1) = p := by
  classical
  have h1 : ¬ ∃ k, tl p.1 = tl p.1 ++ [k] := by
    rintro ⟨k, hk⟩; have := congrArg List.length hk; simp at this
  simp only [nimg, if_neg h1, if_neg (ne_dropLast (otl_ne hG p)), if_true]

theorem nimg_par (p : NODom G cb) : nimg p (tl p.1).dropLast = npar p := by
  classical
  have h1 : ¬ ∃ k, (tl p.1).dropLast = tl p.1 ++ [k] := by
    rintro ⟨k, hk⟩; have := congrArg List.length hk; simp at this
  simp only [nimg, if_neg h1, if_true]

omit hG in
theorem nimg_other (p : NODom G cb) {y : QNode} (h1 : ¬ ∃ k, y = tl p.1 ++ [k])
    (h2 : y ≠ (tl p.1).dropLast) (h3 : y ≠ tl p.1) : nimg p y = ndp G cb p y := by
  classical
  simp only [nimg, if_neg h1, if_neg h2, if_neg h3]

/-- A lateral neighbour of the last node is not the parent element. -/
theorem lat_not_par (p : NODom G cb) {y : QNode} {r' : Role} (hr : r' ∈ G.lat (tl p.1) y)
    (q : NODom G cb) (htl : tl q.1 = y) (h : q.1 = p.1.tail) : False := by
  rcases p with ⟨_ | ⟨e, q₁⟩, hp⟩
  · exact hp.ne_nil rfl
  simp only [List.tail_cons] at h
  have hq₁ : q₁ ≠ [] := h ▸ q.2.ne_nil
  obtain ⟨hq, k, he2, he1, hyn, -⟩ := hp.pred hq₁
  have htq : tl q₁ = y := by rw [← h]; exact htl
  simp only [tl, List.headD_cons] at hr
  by_cases hb : G.blk e.2
  · have hdb : G.DB (tl q₁) k := ⟨(hq.tl_spec hG).2.1, he2 ▸ hyn, he2 ▸ hb⟩
    have h2 := hG.db_par _ _ hdb
    have h3 := (hp.tl_spec hG).2.2.2.2 (by simp; exact hq₁)
    simp only [tl, List.headD_cons] at h3
    rcases (hG.lat_node _ _ _ hr).2.2.2.2 with h | h
    · omega
    · rw [htq] at h2; omega
  · have : e.1 = e.2 := by rw [he1, hG.rep_self _ hb]
    apply hG.lat_tree _ _ _ hr
    rw [this, he2, htq]; simp

/-- The six kinds of model neighbours. -/
theorem noe_cases {p q : NODom G cb} {r : Role} (h : NOE T.rias G cb p r q) :
    (∃ y, G.ChildNbr T.rias (tl p.1) r y ∧ nimgC p y = q) ∨
    (q = npar p ∧ ∃ k, tl p.1 = tl q.1 ++ [k] ∧ G.Nbr T.rias (tl p.1) r (tl q.1) ∧
      ¬ G.blk (tl q.1 ++ [k]) ∧ p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1) ∨
    (q = npar p ∧ ∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧ G.DB (tl q.1) k ∧
      ¬ cb (tl q.1 ++ [k]) ∧ ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r) ∨
    (∃ k, G.DB (tl q.1) k ∧ cb (tl q.1 ++ [k]) ∧ tl p.1 = G.rep (tl q.1 ++ [k]) ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r) ∨
    (∃ r' ∈ G.lat (tl p.1) (tl q.1), SubRole T.rias r' r) ∨
    (q = p ∧ G.Loop T.rias (tl p.1) r) := by
  classical
  have hz := otl hG p
  have hzq := otl hG q
  rcases h with ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩ | ⟨k, h0, hc, h1, r', h2, h3⟩ |
    ⟨k, h0, hc, h1, r', h2, h3⟩ | h | h
  · have hq : NOPath G cb ((G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1) := h1 ▸ q.2
    obtain ⟨-, k', he, -, hyn, hcb⟩ := hq.pred p.2.ne_nil
    have hy : G.ChildNbr T.rias (tl p.1) r (tl p.1 ++ [k]) := ⟨hyn, k, rfl, r', h2, h3⟩
    refine Or.inl ⟨_, hy, ?_⟩
    apply Subtype.ext
    rw [(imgC_spec hG p hy).2.2.2 hcb, h1]
  · have hp : NOPath G cb ((G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1) := h1 ▸ p.2
    obtain ⟨-, k', he, -, hyn, hcb⟩ := hp.pred q.2.ne_nil
    have hpar : q = npar p := by
      apply Subtype.ext
      simp [npar, h1, q.2]
    have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    have h3' : SubRole T.rias r'.inverse r := by simpa using h3.inverse
    by_cases hb : G.blk (tl q.1 ++ [k])
    · exact Or.inr (Or.inr (Or.inl ⟨hpar, k, h1, ⟨hzq.2, hyn, hb⟩, hcb, r', h2, h3'⟩))
    · rw [hG.rep_self _ hb] at htl
      refine Or.inr (Or.inl ⟨hpar, k, htl, ⟨hz.1, hzq.1, Or.inr ⟨k, htl, r', ?_, h3'⟩⟩, hb, h1⟩)
      rw [htl]; exact h2
  · have hy : G.ChildNbr T.rias (tl p.1) r (tl p.1 ++ [k]) := ⟨h0, k, rfl, r', h2, h3⟩
    refine Or.inl ⟨_, hy, ?_⟩
    rw [h1]; simp [nimgC, hc]
  · have hb := hG.cb_blk _ hc
    have hdb : G.DB (tl q.1) k := ⟨hzq.2, h0, hb⟩
    have hrn := hG.rep_node _ _ (otl_ne hG q) hzq.2 h0
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hdb, hc, ?_, r', h2, by simpa using h3.inverse⟩)))
    rw [h1, (ndp_spec hG q hrn.1 hrn.2.1).1]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- A model edge comes from a graph neighbour with a smaller label, or from
the edge of a directly blocked node into its parent. -/
theorem noe_graph {p q : NODom G cb} {r : Role} (h : NOE T.rias G cb p r q) :
    (∃ y, G.NNbr T.rias (tl p.1) r y ∧ G.label y ⊆ G.label (tl q.1)) ∨
    ∃ k, G.DB (tl q.1) k ∧ tl p.1 = G.rep (tl q.1 ++ [k]) ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r := by
  rcases noe_cases hG h with ⟨y, hy, rfl⟩ | ⟨-, k, -, hn, -⟩ | ⟨-, k, h1, hdb, -, r', h2, h3⟩ |
    ⟨k, hdb, -, htl, r', h2, h3⟩ | ⟨r', h3, h4⟩ | ⟨rfl, hloop⟩
  · exact Or.inl ⟨y, Or.inl (imgC_spec hG p hy).2.2.1, (imgC_spec hG p hy).2.1⟩
  · exact Or.inl ⟨_, Or.inl hn, subset_refl _⟩
  · refine Or.inr ⟨k, hdb, ?_, r', h2, h3⟩
    rw [h1]; simp [tl]
  · exact Or.inr ⟨k, hdb, htl, r', h2, h3⟩
  · exact Or.inl ⟨_, Or.inr (Or.inl ⟨r', h3, h4⟩), subset_refl _⟩
  · exact Or.inl ⟨_, Or.inr (Or.inr ⟨rfl, hloop⟩), subset_refl _⟩

theorem no_all (p : NODom G cb) {s f : XS} {S : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) (q : NODom G cb) (h : NOE T.rias G cb p S q) :
    f ∈ G.label (tl q.1) := by
  rcases noe_graph hG h with ⟨y, hy, hl⟩ | ⟨k, hdb, htl, r', h2, h3⟩
  · exact hl (hG.all _ (otl hG p).1 (otl hG p).2 s hs S f hf y hy)
  · rw [htl] at hs; exact (hG.b2 _ _ hdb s hs S f hf r' h2).1 h3

theorem no_allTrans (p : NODom G cb) {s f : XS} {S : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) {R : Role} (htr : R.name ∈ T.trans) (hRS : SubRole T.rias R S)
    (q : NODom G cb) (h : NOE T.rias G cb p R q) : s.retarget R ∈ G.label (tl q.1) := by
  rcases noe_graph hG h with ⟨y, hy, hl⟩ | ⟨k, hdb, htl, r', h2, h3⟩
  · exact hl (hG.allTrans _ (otl hG p).1 (otl hG p).2 s hs S f hf R htr hRS y hy)
  · rw [htl] at hs; exact (hG.b2 _ _ hdb s hs S f hf r' h2).2 R htr h3 hRS

theorem no_domain (p : NODom G cb) {δ : XDomainRule} (hδ : δ ∈ T.domains) (q : NODom G cb)
    (h : NOE T.rias G cb p δ.role q) : δ.cons ∈ G.label (tl p.1) := by
  rcases noe_graph hG h with ⟨y, hy, -⟩ | ⟨k, hdb, htl, r', h2, h3⟩
  · exact hG.domain _ (otl hG p).1 (otl hG p).2 δ hδ y hy
  · rw [htl]
    exact hG.sub _ _ hdb (hG.ddomain _ _ hdb δ hδ
      ⟨hdb.2.1, (otl hG q).1, Or.inr ⟨k, rfl, r', h2, h3⟩⟩)

theorem no_selfNeg (p : NODom G cb) {r : Role} (hs : (⟨.self r, true⟩ : XS) ∈ G.label (tl p.1)) :
    Simple T r ∧ ¬ NOE T.rias G cb p r p := by
  classical
  obtain ⟨hsim, hn⟩ := hG.selfNeg _ (otl hG p).1 (otl hG p).2 r hs
  refine ⟨hsim, fun h => ?_⟩
  rcases noe_cases hG h with ⟨y, hy, he⟩ | ⟨-, k, -, -, -, hpe⟩ | ⟨-, k, h1, -⟩ |
    ⟨k, hdb, hc, htl, -⟩ | ⟨r', h3, h4⟩ | ⟨-, hloop⟩
  · have sp := imgC_spec hG p hy
    obtain ⟨hyn, k, rfl, -⟩ := hy
    by_cases hcb : cb (tl p.1 ++ [k])
    · have e1 : nimgC p (tl p.1 ++ [k]) = ndp G cb p (G.rep (tl p.1 ++ [k])) := by
        simp [nimgC, hcb]
      have hc := hG.child_rep (otl hG p).1 (otl hG p).2 hyn
      have := (ndp_spec hG p hc.1 hc.2.1).1
      rw [← e1, he] at this
      exact hG.cb_par _ hcb (by rw [← this]; simp)
    · have := sp.2.2.2 hcb
      rw [he] at this; have := congrArg List.length this; simp at this
  · have := congrArg List.length hpe; simp at this
  · have := congrArg List.length h1; simp at this
  · exact hG.cb_par _ hc (by rw [← htl]; simp)
  · exact hn (Or.inr (Or.inl ⟨r', h3, h4⟩))
  · exact hn (Or.inr (Or.inr ⟨rfl, hloop⟩))

theorem onbr_spec (p : NODom G cb) {r : Role} {y : QNode} (hy : G.ONbr T.rias (tl p.1) r y) :
    NOE T.rias G cb p r (nimg p y) ∧ G.label y ⊆ G.label (tl (nimg p y).1) ∧
      (¬ cb y → oback p (nimg p y) = y) ∧ ((¬ ∃ k, y = tl p.1 ++ [k]) → ¬ G.blk y) := by
  classical
  obtain ⟨hn, hne⟩ := hy
  have hz := otl hG p
  rcases hn with ⟨_, hyn, ⟨k, rfl, r', h2, h3⟩ | ⟨k, hk, -⟩⟩ | ⟨r', h3, h4⟩ | ⟨rfl, hloop⟩
  · have hc : G.ChildNbr T.rias (tl p.1) r (tl p.1 ++ [k]) := ⟨hyn, k, rfl, r', h2, h3⟩
    have sp := imgC_spec hG p hc
    rw [nimg_child p ⟨k, rfl⟩]
    refine ⟨sp.1, sp.2.1, fun hcb => ?_, fun h => absurd ⟨k, rfl⟩ h⟩
    have he := sp.2.2.2 hcb
    have h1 : (nimgC p (tl p.1 ++ [k])).1 ≠ p.1.tail := by
      rw [he]; intro e; have := congrArg List.length e; simp at this; omega
    have h2' : (nimgC p (tl p.1 ++ [k])).1 ≠ p.1 := by
      rw [he]; intro e; have := congrArg List.length e; simp at this
    unfold oback; rw [if_neg h1, if_neg h2', he]; rfl
  · exact absurd (by rw [hk]; simp) hne
  · obtain ⟨-, hyn, -, hyb, -⟩ := hG.lat_node _ _ _ h3
    have hnc : ¬ ∃ k, y = tl p.1 ++ [k] := by
      rintro ⟨k, rfl⟩
      exact hG.lat_tree _ _ _ (hG.lat_symm _ _ _ h3) (by simp)
    refine ⟨?_, ?_, fun _ => ?_, fun _ => hyb⟩ <;> by_cases hyp : y = tl p.1
    · subst hyp; rw [nimg_self hG]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', h3, h4⟩))))
    · rw [nimg_other p hnc hne hyp]
      have := (ndp_spec hG p hyn hyb).1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r', by rw [this]; exact h3, h4⟩))))
    · subst hyp; rw [nimg_self hG]
    · rw [nimg_other p hnc hne hyp, (ndp_spec hG p hyn hyb).1]
    · subst hyp; rw [nimg_self hG, oback_self]
    · rw [nimg_other p hnc hne hyp]
      have hs := ndp_spec hG p hyn hyb
      have h1 : (ndp G cb p y).1 ≠ p.1.tail := fun e => lat_not_par hG p h3 _ hs.1 e
      have h2' : (ndp G cb p y).1 ≠ p.1 := fun e => hyp (by rw [← hs.1, e])
      simp only [oback, if_neg h1, if_neg h2', hs.2]
  · rw [nimg_self hG]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hloop⟩)))), subset_refl _,
      fun _ => oback_self p, fun _ => hz.2⟩

theorem nnbr_split (p : NODom G cb) {r : Role} {y : QNode} (hy : G.NNbr T.rias (tl p.1) r y) :
    G.ONbr T.rias (tl p.1) r y ∨ (G.Nbr T.rias (tl p.1) r y ∧ ∃ k, tl p.1 = y ++ [k]) := by
  by_cases hyu : y = (tl p.1).dropLast
  · right
    rcases hy with ⟨h0, hyn, ⟨k, rfl, -⟩ | ⟨k, hk, h⟩⟩ | ⟨r', h3, -⟩ | ⟨rfl, -⟩
    · exfalso; have := congrArg List.length hyu; simp at this; omega
    · exact ⟨⟨h0, hyn, Or.inr ⟨k, hk, h⟩⟩, k, hk⟩
    · exact absurd hyu (hG.lat_tree _ _ _ h3)
    · exact absurd hyu (ne_dropLast (otl_ne hG p))
  · exact Or.inl ⟨hy, hyu⟩

theorem onbr_child (p : NODom G cb) {r : Role} {y : QNode} (hy : G.ONbr T.rias (tl p.1) r y)
    (hc : ∃ k, y = tl p.1 ++ [k]) : G.ChildNbr T.rias (tl p.1) r y := by
  obtain ⟨k, rfl⟩ := hc
  rcases hy.1 with ⟨_, hyn, ⟨k', hk', r', h2, h3⟩ | ⟨k', hk', -⟩⟩ | ⟨r', h3, -⟩ | ⟨he, -⟩
  · exact ⟨hyn, k', hk', r', h2, h3⟩
  · exfalso; have := congrArg List.length hk'; simp at this <;> omega
  · exact (hG.lat_tree _ _ _ (hG.lat_symm _ _ _ h3) (by simp)).elim
  · exfalso; have := congrArg List.length he; simp at this

theorem no_not_cb (p : NODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) (hn : 2 ≤ n) {y : QNode} (hy : G.ChildNbr T.rias (tl p.1) r y)
    (hfy : f ∈ G.label y) : ¬ cb y := by
  intro hc
  obtain ⟨hyn, k, rfl, r', h2, h3⟩ := hy
  have hz := otl hG p
  have hdb : G.DB (tl p.1) k := ⟨hz.2, hyn, hG.cb_blk _ hc⟩
  have hfl := hG.b5 _ _ hdb hc s hs n r f hg hn ⟨hz.1, hyn, Or.inl ⟨k, rfl, r', h2, h3⟩⟩
  have hcl := hG.dclash _ _ hdb f.c
  rcases f with ⟨c, b⟩
  cases b
  · exact hcl ⟨hfy, hfl⟩
  · exact hcl ⟨hfl, hfy⟩

theorem onbr_ncb (p : NODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) (hn : 2 ≤ n) {y : QNode} (hy : G.ONbr T.rias (tl p.1) r y)
    (hfy : f ∈ G.label y) : ¬ cb y := by
  by_cases hc : ∃ k, y = tl p.1 ++ [k]
  · exact no_not_cb hG p hs hg hn (onbr_child hG p hy hc) hfy
  · exact fun h => (onbr_spec hG p hy).2.2.2 hc (hG.cb_blk _ h)

theorem o_map (p : NODom G cb) {r : Role} {f : XS} (zs : List QNode) (hnd : zs.Nodup)
    (hz : ∀ z ∈ zs, G.ONbr T.rias (tl p.1) r z ∧ ¬ cb z ∧ f ∈ G.label z) :
    (zs.map (nimg p)).Nodup ∧ ∀ q ∈ zs.map (nimg p), NOE T.rias G cb p r q ∧
      f ∈ G.label (tl q.1) ∧ oback p q ≠ (tl p.1).dropLast := by
  refine ⟨?_, ?_⟩
  · apply List.Nodup.map_on _ hnd
    intro a ha b hb hab
    rw [← (onbr_spec hG p (hz a ha).1).2.2.1 (hz a ha).2.1,
      ← (onbr_spec hG p (hz b hb).1).2.2.1 (hz b hb).2.1, hab]
  · intro q hq
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.1 hq
    have sp := onbr_spec hG p (hz z hzm).1
    exact ⟨sp.1, sp.2.1 (hz z hzm).2.2, by rw [sp.2.2.1 (hz z hzm).2.1]; exact (hz z hzm).1.2⟩

/-- The parent of the last node as a witness: through the parent element, or
(for a copy) through B4. -/
theorem no_parent (p : NODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) {u : QNode} (hu : G.Nbr T.rias (tl p.1) r u)
    (hup : ∃ k, tl p.1 = u ++ [k]) (hfu : f ∈ G.label u) :
    (NOE T.rias G cb p r (npar p) ∧ f ∈ G.label (tl (npar p).1) ∧ oback p (npar p) = u) ∨
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧
      ∀ z ∈ ys, G.ONbr T.rias (tl p.1) r z ∧ f ∈ G.label z := by
  classical
  obtain ⟨kk, hkk⟩ := hup
  have hrole : ∃ r' ∈ G.erole (tl p.1), SubRole T.rias r'.inverse r := by
    rcases hu with ⟨-, -, ⟨k, hk, -⟩ | ⟨k, hk, r', h2, h3⟩⟩
    · exfalso; rw [hkk] at hk; have := congrArg List.length hk; simp at this <;> omega
    · exact ⟨r', h2, h3⟩
  obtain ⟨r', hr', hsub⟩ := hrole
  have hun : u ∈ G.nodes := hu.2.1
  rcases p with ⟨_ | ⟨e, q₁⟩, hp⟩
  · exact absurd rfl hp.ne_nil
  have hq₁ : q₁ ≠ [] := by
    rintro rfl
    cases hp with
    | nom ho hl =>
        simp only [tl, List.headD_cons] at hkk hl
        rw [hkk] at hl; simp at hl; subst hl
        exact hG.root_out hun
  obtain ⟨hq, k', he2, he1, hyn, hcb⟩ := hp.pred hq₁
  have hpar : npar ⟨e :: q₁, hp⟩ = ⟨q₁, hq⟩ := by
    apply Subtype.ext; simp [npar, hq]
  have hback : oback ⟨e :: q₁, hp⟩ (npar ⟨e :: q₁, hp⟩) = u := by
    rw [oback_par _ hq, hkk]; simp
  rw [hpar] at hback ⊢
  have hz : tl (e :: q₁) = e.1 := by simp [tl]
  by_cases hb : G.blk e.2
  · have hdb : G.DB (tl q₁) k' := ⟨(hq.tl_spec hG).2.1, he2 ▸ hyn, he2 ▸ hb⟩
    have hs' : s ∈ G.label (G.rep (tl q₁ ++ [k'])) := by rw [← he2, ← he1, ← hz]; exact hs
    rcases hG.b4 _ _ hdb (he2 ▸ hcb) s hs' n r f hg with ⟨r'', h1, h2, h3⟩ | ⟨ys, h1, h2, h3⟩
    · refine Or.inl ⟨Or.inr (Or.inl ⟨k', ?_, r'', h1, by simpa using h2.inverse⟩), h3, hback⟩
      show e :: q₁ = _
      rw [← he2, ← he1]
    · refine Or.inr ⟨ys, h1, h2, fun z hz' => ?_⟩
      rw [hz, he1, he2]
      exact h3 z hz'
  · have hze : e.1 = e.2 := by rw [he1, hG.rep_self _ hb]
    have hyq : tl q₁ = u := by
      rw [hz, hze, he2] at hkk
      exact (List.append_inj' hkk rfl).1
    refine Or.inl ⟨Or.inr (Or.inl ⟨k', ?_, r', ?_, by simpa using hsub.inverse⟩), hyq ▸ hfu, hback⟩
    · show e :: q₁ = _
      rw [← he2, ← he1]
    · rw [← he2, ← hze, ← hz]; exact hr'

theorem no_one (p : NODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) (hn : 1 ≤ n) {y : QNode} (hy : G.NNbr T.rias (tl p.1) r y)
    (hfy : f ∈ G.label y) : ∃ q, NOE T.rias G cb p r q ∧ f ∈ G.label (tl q.1) := by
  rcases nnbr_split hG p hy with ho | ⟨hu, hup⟩
  · exact ⟨_, (onbr_spec hG p ho).1, (onbr_spec hG p ho).2.1 hfy⟩
  · rcases no_parent hG p hs hg hu hup hfy with ⟨h1, h2, -⟩ | ⟨ys, -, hlen, hys⟩
    · exact ⟨_, h1, h2⟩
    · obtain ⟨z, hz⟩ : ∃ z, z ∈ ys := List.exists_mem_of_length_pos (by omega)
      exact ⟨_, (onbr_spec hG p (hys z hz).1).1, (onbr_spec hG p (hys z hz).1).2.1 (hys z hz).2⟩

theorem no_atLeast (p : NODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hp : s.atLeastPart = some (n, r, f)) :
    ∃ l : List (NODom G cb), l.Nodup ∧ l.length = n ∧
      ∀ q ∈ l, NOE T.rias G cb p r q ∧ f ∈ G.label (tl q.1) := by
  classical
  have hg := XS.genPart_atLeast hp
  have hz := otl hG p
  obtain ⟨ys, hys, hlen, hall⟩ := hG.atLeast _ hz.1 hz.2 s hs n r f hp
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases n with _ | _ | n
    · exact ⟨[], by simp, rfl, by simp⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ ys := List.exists_mem_of_length_pos (by omega)
      obtain ⟨q, hq, hfq⟩ := no_one hG p hs hg le_rfl (hall y hy).1 (hall y hy).2
      exact ⟨[q], by simp, rfl, by simpa using ⟨hq, hfq⟩⟩
    · omega
  · have hgood : ∀ y ∈ ys, y ≠ (tl p.1).dropLast →
        G.ONbr T.rias (tl p.1) r y ∧ ¬ cb y ∧ f ∈ G.label y := by
      intro y hy hne
      have ho : G.ONbr T.rias (tl p.1) r y := ⟨(hall y hy).1, hne⟩
      exact ⟨ho, onbr_ncb hG p hs hg hn ho (hall y hy).2, (hall y hy).2⟩
    by_cases hu : (tl p.1).dropLast ∈ ys
    · rcases nnbr_split hG p (hall _ hu).1 with ho | ⟨hnb, hup⟩
      · exact absurd rfl ho.2
      · rcases no_parent hG p hs hg hnb hup (hall _ hu).2 with ⟨h1, h2, h3⟩ | ⟨zs, h1, h2, h3⟩
        · obtain ⟨hnd, hq⟩ := o_map hG p (ys.erase _) (hys.erase _) (fun y hy => by
            rw [hys.mem_erase_iff] at hy; exact hgood y hy.2 hy.1)
          refine ⟨npar p :: (ys.erase (tl p.1).dropLast).map (nimg p), ?_, ?_, ?_⟩
          · exact List.nodup_cons.2 ⟨fun hm => (hq _ hm).2.2 h3, hnd⟩
          · simp [List.length_erase_of_mem hu, hlen]; omega
          · intro q hq'
            rcases List.mem_cons.1 hq' with rfl | hq'
            · exact ⟨h1, h2⟩
            · exact ⟨(hq q hq').1, (hq q hq').2.1⟩
        · obtain ⟨hnd, hq⟩ := o_map hG p zs h1 (fun z hz' =>
            ⟨(h3 z hz').1, onbr_ncb hG p hs hg hn (h3 z hz').1 (h3 z hz').2, (h3 z hz').2⟩)
          exact ⟨_, hnd, by simp [h2], fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩⟩
    · obtain ⟨hnd, hq⟩ := o_map hG p ys hys (fun y hy => hgood y hy (fun h => hu (h ▸ hy)))
      exact ⟨_, hnd, by simp [hlen], fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩⟩

theorem no_atMost (p : NODom G cb) {s : XS} {n : Nat} {r : Role} {c : XC}
    (hs : s ∈ G.label (tl p.1)) (hp : s.atMostPart = some (n, r, c)) (l : List (NODom G cb))
    (hl : l.Nodup) (hall : ∀ q ∈ l, NOE T.rias G cb p r q ∧ (⟨c, true⟩ : XS) ∉ G.label (tl q.1)) :
    l.length ≤ n := by
  classical
  have hz := otl hG p
  obtain ⟨-, hch, hbound⟩ := hG.atMost _ hz.1 hz.2 s hs n r c hp
  have cls : ∀ q ∈ l,
      (∃ y, G.ONbr T.rias (tl p.1) r y ∧ (⟨c, true⟩ : XS) ∉ G.label y ∧ nimg p y = q) ∨
      (q = npar p ∧
        ((∃ y, G.NNbr T.rias (tl p.1) r y ∧ (⟨c, true⟩ : XS) ∉ G.label y ∧ nimg p y = q) ∨
        ∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧ G.DB (tl q.1) k ∧
          ¬ cb (tl q.1 ++ [k]) ∧ ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r)) := by
    intro q hq
    have hnq := (hall q hq).2
    rcases noe_cases hG (hall q hq).1 with ⟨y, hy, he⟩ | ⟨hpar, k, hk, hn, -, -⟩ |
      ⟨hpar, k, h1, hdb, hcb, r', h2, h3⟩ | ⟨k, hdb, hc, htl, r', h2, h3⟩ | ⟨r', h3, h4⟩ |
      ⟨hqp, hloop⟩
    · left
      have sp := imgC_spec hG p hy
      obtain ⟨hyn, k, rfl, -⟩ := hy
      refine ⟨tl p.1 ++ [k], ⟨Or.inl sp.2.2.1, ?_⟩, fun h => hnq (he ▸ sp.2.1 h), ?_⟩
      · intro e; have := congrArg List.length e; simp at this; omega
      · rw [nimg_child p ⟨k, rfl⟩]; exact he
    · right
      refine ⟨hpar, Or.inl ⟨tl q.1, Or.inl hn, hnq, ?_⟩⟩
      have : tl q.1 = (tl p.1).dropLast := by rw [hk]; simp
      rw [this, nimg_par hG]; exact hpar.symm
    · exact Or.inr ⟨hpar, Or.inr ⟨k, h1, hdb, hcb, r', h2, h3⟩⟩
    · exfalso
      have hs' := hs; rw [htl] at hs'
      exact hnq (hG.b3c _ _ hdb hc s hs' n r c hp r' h2 h3)
    · left
      obtain ⟨-, hqn, -, hqb, hend⟩ := hG.lat_node _ _ _ h3
      have hq1 : (tl q.1).length = 1 := by
        by_contra h2
        have hp1 : (tl p.1).length = 1 := hend.resolve_right h2
        have h2' : 2 ≤ (tl q.1).length := by
          have := no_ne_nil hG hqn; have : (tl q.1).length ≠ 0 := by simpa using this
          omega
        exact hnq (hG.nn _ hz.1 hp1 s hs n r c hp _ h2' r' h3 h4)
      have hne : tl q.1 ≠ (tl p.1).dropLast := hG.lat_tree _ _ _ h3
      refine ⟨tl q.1, ⟨Or.inr (Or.inl ⟨r', h3, h4⟩), hne⟩, hnq, ?_⟩
      by_cases hyp : tl q.1 = tl p.1
      · rw [hyp, nimg_self hG]; exact nodom_nom hG hyp.symm (hyp ▸ hq1)
      · have hnc : ¬ ∃ k, tl q.1 = tl p.1 ++ [k] := by
          rintro ⟨k, hk⟩
          exact hG.lat_tree _ _ _ (hG.lat_symm _ _ _ h3) (by rw [hk]; simp)
        rw [nimg_other p hnc hne hyp]
        exact nodom_nom hG (ndp_spec hG p hqn hqb).1 (by rw [(ndp_spec hG p hqn hqb).1]; exact hq1)
    · left
      rw [hqp] at hnq ⊢
      exact ⟨tl p.1, ⟨Or.inr (Or.inr ⟨rfl, hloop⟩), ne_dropLast (otl_ne hG p)⟩, hnq, nimg_self hG p⟩
  by_cases hcp : ∃ q ∈ l, ∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧
      G.DB (tl q.1) k ∧ ¬ cb (tl q.1 ++ [k]) ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r
  · obtain ⟨q0, hq0, k, h1, hdb, hcb, r', h2, h3⟩ := hcp
    have htl : tl p.1 = G.rep (tl q0.1 ++ [k]) := by rw [h1]; simp [tl]
    have hs' := hs; rw [htl] at hs'
    have hq0p : q0 = npar p := by apply Subtype.ext; simp [npar, h1, q0.2]
    rcases hG.b3a _ _ hdb hcb s hs' n r c hp r' h2 h3 with hneg | hlt
    · exact absurd hneg (hall q0 hq0).2
    · obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list (nimg p)
        (fun y => G.ONbr T.rias (tl p.1) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) (l.erase q0)
        (hl.erase _)
        (fun q hq' => by
          rw [hl.mem_erase_iff] at hq'
          rcases cls q hq'.2 with ⟨y, hy, hny, he⟩ | ⟨hpar, -⟩
          · exact ⟨y, ⟨hy, (hch y hy.1).resolve_right hny⟩, he⟩
          · exact absurd (hpar.trans hq0p.symm) hq'.1)
      have := hlt ys hys (fun y hy => by rw [← htl]; exact (hP y hy).1)
      have hpl : (l.erase q0).length + 1 = l.length := List.length_erase_add_one hq0
      omega
  · obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list (nimg p)
      (fun y => G.NNbr T.rias (tl p.1) r y ∧ (⟨c, true⟩ : XS) ∉ G.label y) l hl
      (fun q hq => by
        rcases cls q hq with ⟨y, hy, hny, he⟩ | ⟨-, ⟨y, hy, hny, he⟩ | ⟨k, h1, hdb, hcb, r', h2, h3⟩⟩
        · exact ⟨y, ⟨hy.1, hny⟩, he⟩
        · exact ⟨y, ⟨hy, hny⟩, he⟩
        · exact absurd ⟨q, hq, k, h1, hdb, hcb, r', h2, h3⟩ hcp)
    rw [← hlen]
    exact hbound ys hys (fun y hy => (hP y hy).1)

/-- The element of a nominal node. -/
def noNomEl (i : Nat) : NODom G cb := ⟨[(G.ind i, G.ind i)], .nom (hG.ind_node i).1 (hG.ind_node i).2⟩

/-- **The tableau of a finished graph with Konclude's blocking and nominals.** -/
noncomputable def notab : QTab T (NODom G cb) where
  L p := G.label (tl p.1)
  E := NOE T.rias G cb
  ind := noNomEl hG
  symm p r q h := h.symm hG rfl
  mono p r s q hrs h := h.mono hrs
  noW p s hs := hG.noW _ (otl hG p).1 (otl hG p).2 s hs
  nomPos p i h := by
    have he := hG.nomPos _ (otl hG p).1 (otl hG p).2 i h
    exact nodom_nom hG (q := noNomEl hG i) (by rw [he]; rfl) (by rw [he]; exact (hG.ind_node i).2)
  nomNeg p i h := by
    intro he
    apply hG.nomNeg _ (otl hG p).1 (otl hG p).2 i h
    rw [he]; rfl
  selfPos p r h := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, r, h, Or.inl (.refl _)⟩))))
  selfNeg p r h := no_selfNeg hG p h
  clash p := hG.clash _ (otl hG p).1 (otl hG p).2
  not p := hG.not _ (otl hG p).1 (otl hG p).2
  and p := hG.and _ (otl hG p).1 (otl hG p).2
  or p := hG.or _ (otl hG p).1 (otl hG p).2
  rule p := hG.rule _ (otl hG p).1 (otl hG p).2
  domain p δ hδ q h := no_domain hG p hδ q h
  all p s hs S f hf q h := no_all hG p hs hf q h
  allTrans p s hs S f hf R htr hRS q h := no_allTrans hG p hs hf htr hRS q h
  ex p s hs r f hf := by
    obtain ⟨y, hy, hfy⟩ := hG.ex _ (otl hG p).1 (otl hG p).2 s hs r f hf
    exact no_one hG p hs (XS.genPart_ex hf) le_rfl hy hfy
  atLeast p s hs n r f hf := no_atLeast hG p hs hf
  atMost p s hs n r c hp :=
    ⟨(hG.atMost _ (otl hG p).1 (otl hG p).2 s hs n r c hp).1,
      fun l hl hall => no_atMost hG p hs hp l hl hall⟩

end Tab

/-- **Model existence under Konclude's optimized blocking with nominals.**
A finished clash-free SHOIQ + Self graph whose directly blocked nodes pass
Konclude's test against their blockers (`NOFinal`), whose individual nodes
carry their asserted types, are linked by lateral edges for the asserted
roles and are distinct for `different` assertions, has a model of TBox and
ABox in which every unblocked node's label holds. -/
theorem nomodel_of_final {O : XTBox} {A : XABox} (hG : NOFinal T G cb) (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ G.label (G.ind p.1))
    (hroles : ∀ p ∈ A.roles, p.1 ∈ G.lat (G.ind p.2.1) (G.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, G.ind p.1 ≠ G.ind p.2) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∀ x ∈ G.nodes, ¬ G.blk x → ∃ d : D, (∀ s ∈ G.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ G.label x := by
  have hi0 := (hG.ind_node 0).1
  obtain ⟨p₀, hp₀, -⟩ := exists_nopath hG _ _ rfl hi0 (hG.nom_unb _ hi0 (hG.ind_node 0).2)
  obtain ⟨hI, hA, hsat⟩ := qtab_abox_model (notab hG) hch hcomp (A := A)
    (fun p hp => by
      show (⟨p.2, false⟩ : XS) ∈ G.label (tl [(G.ind p.1, G.ind p.1)])
      exact htypes p hp)
    (fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p.1, hroles p hp, .refl _⟩)))))
    (fun p hp h => hdiff p hp (by
      have := congrArg (fun q : NODom G cb => tl q.1) h
      simpa [noNomEl, tl] using this))
    ⟨p₀, hp₀⟩
  refine ⟨_, _, hI, hA, fun x hx hb => ?_⟩
  obtain ⟨q, hq, htl, -⟩ := exists_nopath hG _ x rfl hx hb
  refine ⟨⟨q, hq⟩, fun s hs => hsat _ s (by show s ∈ G.label (tl q); rw [htl]; exact hs), ?_⟩
  intro a
  show (⟨.atom a, false⟩ : XS) ∈ G.label (tl q) ↔ _
  rw [htl]

end ContextCalculus.KoncludeHT
