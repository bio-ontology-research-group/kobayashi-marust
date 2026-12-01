import ContextCalculus.KoncludeHT.QTab

/-!
# SHOIQ + Self: model construction from a finished nominal forest

Completeness core for nominals (Horrocks–Sattler 2007).  A SHOIQ completion
graph is a forest: the depth-1 nodes `[i]` are the *nominal nodes* (the
individuals of the ABox, and the nominals the NN rule creates); deeper nodes
are *blockable* tree nodes.  Besides tree edges (incoming edge roles
`erole`), the graph has *lateral* edges `lat x y` with at least one nominal
end: edges into a nominal from anywhere in the forest, and ABox role
assertions between individuals.

A finished graph (`NFinal`) is clash-free, saturated under every rule
(neighbours `NNbr` = tree or lateral), pairwise blocked (blocked nodes and
their parents are blockable), and meets the condition the NN rule
establishes: at a nominal node with `≤n R.C`, every blockable lateral
`R`-neighbour carries `¬C`.  (In the calculus the NN rule turns those
neighbours into new nominal nodes, so after the `≤` merges none of them
is left with `C`; the choose rule leaves `¬C`.)  Nominal concepts `{i}` hold
only at the nominal node of `i`.  `∃R.Self` is a loop (`Loop`: the node
is its own neighbour for every super-role of `R` or of its inverse); `¬∃R.Self`
needs a simple `R` and no `R`-edge from the node to itself.

The model unravels the blockable trees below each nominal node into paths
and keeps every nominal node a single element, so the copies of a blocked
subtree all point their lateral edges at the same nominal element.  The NN
condition is exactly what makes the `≤` bound at a nominal survive this
(`n_atMost`).  The construction is a `QTab` (`ntab`), so `qtab_abox_model`
gives a model of TBox and ABox (`nmodel_of_final`).
-/

namespace ContextCalculus.KoncludeHT

/-- A SHOIQ completion graph: a forest under the nominal nodes `[i]`, with
lateral edges and the node of each individual. -/
structure NGraph extends QGraph where
  lat : QNode → QNode → Finset Role
  ind : Nat → QNode

namespace NGraph

variable (H : List RIA) (G : NGraph)

/-- A `Self` loop of `x` for `r`. -/
def Loop (x : QNode) (r : Role) : Prop :=
  ∃ r', (⟨.self r', false⟩ : XS) ∈ G.label x ∧ (SubRole H r' r ∨ SubRole H r'.inverse r)

/-- Tree or lateral neighbour, or the node itself over a `Self` loop. -/
def NNbr (x : QNode) (r : Role) (y : QNode) : Prop :=
  G.Nbr H x r y ∨ (∃ r' ∈ G.lat x y, SubRole H r' r) ∨ (y = x ∧ G.Loop H x r)

end NGraph

/-- A finished, clash-free SHOIQ graph with pairwise blocking. -/
structure NFinal (T : XTerm) (G : NGraph) : Prop where
  root_out : [] ∉ G.nodes
  tree : ∀ x k, x ++ [k] ∈ G.nodes → x ≠ [] → x ∈ G.nodes
  nom_unb : ∀ o ∈ G.nodes, o.length = 1 → ¬ G.blk o
  down : ∀ x k, G.blk x → G.blk (x ++ [k])
  rep_node : ∀ x k, x ≠ [] → ¬ G.blk x → x ++ [k] ∈ G.nodes →
    G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) ∧ 2 ≤ (G.rep (x ++ [k])).length
  rep_self : ∀ y, ¬ G.blk y → G.rep y = y
  /-- Pairwise blocking; the parent of a blocked node is blockable. -/
  pairwise : ∀ x k, ¬ G.blk x → x ++ [k] ∈ G.nodes → G.blk (x ++ [k]) →
    G.label (G.rep (x ++ [k])) = G.label (x ++ [k]) ∧
    G.label (G.rep (x ++ [k])).dropLast = G.label x ∧
    G.erole (G.rep (x ++ [k])) = G.erole (x ++ [k]) ∧ 2 ≤ x.length
  lat_symm : ∀ x y r, r ∈ G.lat x y → r.inverse ∈ G.lat y x
  lat_node : ∀ x y r, r ∈ G.lat x y →
    x ∈ G.nodes ∧ y ∈ G.nodes ∧ ¬ G.blk x ∧ ¬ G.blk y ∧ (x.length = 1 ∨ y.length = 1)
  /-- A lateral edge never doubles a tree edge. -/
  lat_tree : ∀ x y r, r ∈ G.lat x y → y ≠ x.dropLast
  ind_node : ∀ i, G.ind i ∈ G.nodes ∧ (G.ind i).length = 1
  noW : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, s.NoW
  /-- `¬∃R.Self`: a simple role (OWL's global restriction) and no `R`-edge
  from the node to itself (no `Self` loop, no reflexive ABox edge). -/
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
    Simple T r ∧ ∀ ys : List QNode, ys.Nodup →
      (∀ y ∈ ys, G.NNbr T.rias x r y ∧ (⟨c, true⟩ : XS) ∉ G.label y) → ys.length ≤ n
  /-- What the NN rule establishes at nominal nodes. -/
  nn : ∀ o ∈ G.nodes, o.length = 1 → ∀ s ∈ G.label o, ∀ n r c, s.atMostPart = some (n, r, c) →
    ∀ t, 2 ≤ t.length → ∀ r' ∈ G.lat o t, SubRole T.rias r' r → (⟨c, true⟩ : XS) ∈ G.label t

/-! ## Paths below the nominal nodes -/

inductive NPath (G : NGraph) : QPath → Prop
  | nom {o : QNode} : o ∈ G.nodes → o.length = 1 → NPath G [(o, o)]
  | step {e : QNode × QNode} {q : QPath} (k : Nat) : NPath G (e :: q) → e.1 ++ [k] ∈ G.nodes →
      NPath G ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q)

def NDom (G : NGraph) : Type := {p : QPath // NPath G p}

/-- Edges of the model: tree edges of the unravelling and lateral edges. -/
def NE (H : List RIA) (G : NGraph) (p : NDom G) (r : Role) (q : NDom G) : Prop :=
  (∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
      ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r) ∨
  (∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole H r'.inverse r) ∨
  (∃ r' ∈ G.lat (tl p.1) (tl q.1), SubRole H r' r) ∨
  (q = p ∧ G.Loop H (tl p.1) r)

variable {T : XTerm} {G : NGraph}

theorem NPath.ne_nil {p : QPath} (h : NPath G p) : p ≠ [] := by cases h <;> simp

section Paths

variable (hG : NFinal T G)
include hG

theorem node_ne_nil {x : QNode} (h : x ∈ G.nodes) : x ≠ [] := fun e => hG.root_out (e ▸ h)

theorem NPath.tl_spec {p : QPath} (h : NPath G p) :
    tl p ∈ G.nodes ∧ ¬ G.blk (tl p) ∧ G.label (tl p) = G.label (tl' p) ∧ tl' p ∈ G.nodes ∧
      (p.length = 1 → tl p = tl' p ∧ (tl p).length = 1) ∧
      (p.length ≠ 1 → 2 ≤ (tl p).length ∧ 2 ≤ (tl' p).length) := by
  induction h with
  | nom ho hl =>
      exact ⟨ho, hG.nom_unb _ ho hl, rfl, ho, fun _ => ⟨rfl, hl⟩, fun h => absurd rfl h⟩
  | step k hq hy ih =>
      rename_i e q
      simp only [tl, tl', List.headD_cons] at ih ⊢
      obtain ⟨hn, hb, hlen⟩ := hG.rep_node e.1 k (node_ne_nil hG ih.1) ih.2.1 hy
      have hne := node_ne_nil hG ih.1
      refine ⟨hn, hb, ?_, hy, fun h => by simp at h, fun _ => ⟨hlen, ?_⟩⟩
      · by_cases hyb : G.blk (e.1 ++ [k])
        · exact (hG.pairwise e.1 k ih.2.1 hy hyb).1
        · rw [hG.rep_self _ hyb]
      · have : e.1.length ≠ 0 := by simpa using hne
        simp; omega

theorem NPath.nom_of_len {p : QPath} (h : NPath G p) (hl : (tl p).length = 1) :
    p = [(tl p, tl p)] := by
  cases h with
  | nom _ _ => rfl
  | step k hq hy =>
      have h1 := (hq.tl_spec hG).2.1
      have := (hG.rep_node _ k (node_ne_nil hG (hq.tl_spec hG).1) h1 hy).2.2
      simp only [tl, List.headD_cons] at hl this
      omega

theorem NPath.pred_spec {e : QNode × QNode} {q : QPath} (h : NPath G (e :: q)) (hq : q ≠ []) :
    NPath G q ∧ ∃ k, e.2 = tl q ++ [k] ∧ e.1 = G.rep e.2 ∧ 2 ≤ e.1.length ∧
      G.erole e.1 = G.erole e.2 ∧ G.label e.1.dropLast = G.label (tl q) ∧
      (e.1 = e.2 ∨ 2 ≤ (tl q).length) := by
  cases h with
  | nom _ _ => exact absurd rfl hq
  | step k hq' hy =>
      rename_i e' q'
      have ih := hq'.tl_spec hG
      simp only [tl, List.headD_cons] at ih
      obtain ⟨_, _, hlen⟩ := hG.rep_node e'.1 k (node_ne_nil hG ih.1) ih.2.1 hy
      refine ⟨hq', k, rfl, rfl, hlen, ?_⟩
      by_cases hyb : G.blk (e'.1 ++ [k])
      · have := hG.pairwise e'.1 k ih.2.1 hy hyb
        exact ⟨this.2.2.1, this.2.1, Or.inr this.2.2.2⟩
      · rw [hG.rep_self _ hyb]; simp; rfl

/-- Every unblocked node is the last node of a path ending in itself. -/
theorem exists_npath : ∀ (n : Nat) (z : QNode), z.length = n → z ∈ G.nodes → ¬ G.blk z →
    ∃ p : QPath, NPath G p ∧ tl p = z ∧ tl' p = z := by
  intro n
  induction n with
  | zero => intro z hz hn _; exact absurd (List.length_eq_zero_iff.1 hz) (node_ne_nil hG hn)
  | succ m ih =>
      intro z hz hn hb
      have hne := node_ne_nil hG hn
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
        refine ⟨_, .step _ hp hy, ?_, ?_⟩
        · simp only [tl, List.headD_cons]; rw [htl, ← hsplit, hG.rep_self _ hb]
        · simp only [tl', List.headD_cons]; rw [htl, ← hsplit]

end Paths

/-! ## Neighbourhoods -/

section Nbhd

variable (hG : NFinal T G)
include hG

/-- The graph node a model neighbour of `p` stands for. -/
def back (p q : NDom G) : QNode :=
  if q.1 = p.1.tail then (tl p.1).dropLast else if q.1 = p.1 then tl q.1 else tl' q.1

omit hG in
theorem back_child {p q : NDom G} (h1 : q.1 ≠ p.1.tail) (h2 : q.1 ≠ p.1) : back p q = tl' q.1 := by
  simp only [back, if_neg h1, if_neg h2]

omit hG in
theorem back_nom {p q : NDom G} {o : QNode} (hq : q.1 = [(o, o)]) (h1 : q.1 ≠ p.1.tail) :
    back p q = o := by
  simp only [back, if_neg h1]; split <;> rw [hq] <;> rfl

omit hG in
theorem back_self (p : NDom G) : back p p = tl p.1 := by
  have : p.1 ≠ p.1.tail := by
    intro h; have := congrArg List.length h; have := p.2.ne_nil
    rcases p with ⟨_ | _, _⟩ <;> simp_all
  simp only [back, if_neg this, if_true]

/-- The parent of a step path is a graph neighbour of the last node. -/
theorem parent_nbr {e : QNode × QNode} {q : QPath} (hp : NPath G (e :: q)) (hq : q ≠ [])
    {r' : Role} (hr : r' ∈ G.erole e.1) {r : Role} (h4 : SubRole T.rias r'.inverse r) :
    G.Nbr T.rias e.1 r e.1.dropLast ∧ G.label e.1.dropLast = G.label (tl q) := by
  obtain ⟨_, k, _, _, hlen, _, hlab, _⟩ := hp.pred_spec hG hq
  have hsp := hp.tl_spec hG
  simp only [tl, List.headD_cons] at hsp
  have hne : e.1 ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hdl : e.1.dropLast ≠ [] := by
    intro h; have := congrArg List.length (List.dropLast_append_getLast hne); rw [h] at this
    simp at this; omega
  refine ⟨⟨hsp.1, hG.tree _ _ ((List.dropLast_append_getLast hne).symm ▸ hsp.1) hdl,
    Or.inr ⟨e.1.getLast hne, (List.dropLast_append_getLast hne).symm, r', hr, h4⟩⟩, hlab⟩

/-- The nominal element of a nominal node is not the parent of a path along
a lateral edge. -/
theorem lat_not_parent (p : NDom G) {o : QNode} {r' : Role} (hr : r' ∈ G.lat (tl p.1) o)
    (h : p.1.tail = [(o, o)]) : False := by
  rcases p with ⟨_ | ⟨e, q⟩, hp⟩
  · cases hp
  simp only [List.tail_cons] at h
  subst h
  obtain ⟨_, k, he2, he1, _, _, _, hcopy⟩ := hp.pred_spec hG (by simp)
  simp only [tl, List.headD_cons] at he2 hcopy hr
  rcases hcopy with hc | hc
  · apply hG.lat_tree _ _ _ hr
    rw [hc, he2]; simp
  · have := (hG.ind_node 0).2
    have ho := (hG.lat_node _ _ _ hr).2.1
    have := (NPath.nom ho (by
      have h1 := (hG.lat_node _ _ _ hr).2.2.2.2
      rcases h1 with h1 | h1
      · have := (hp.tl_spec hG).2.2.2.2.2 (by simp)
        simp only [tl, List.headD_cons] at this; omega
      · exact h1) : NPath G [(o, o)])
    have := (this.tl_spec hG).2.2.2.2.1 rfl
    simp only [tl] at this hc
    simp at this hc; omega

/-- A model neighbour is a tree child, the parent, the element of a
nominal node, or (excluded by the NN condition) a blockable lateral one. -/
theorem ne_back {p q : NDom G} {r : Role} (h : NE T.rias G p r q) :
    ((∃ r' ∈ G.lat (tl p.1) (tl q.1), SubRole T.rias r' r) ∧ 2 ≤ (tl q.1).length) ∨
    (G.NNbr T.rias (tl p.1) r (back p q) ∧ G.label (back p q) = G.label (tl q.1) ∧
      ((q.1 = p.1.tail ∧ back p q = (tl p.1).dropLast) ∨
       (q.1 ≠ p.1.tail ∧ ((∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
          back p q = tl p.1 ++ [k]) ∨
        (q.1 = [(tl q.1, tl q.1)] ∧ back p q = tl q.1 ∧ (tl q.1).length = 1 ∧
          ∃ r' : Role, r' ∈ G.lat (tl p.1) (tl q.1)) ∨
        (q = p ∧ back p q = tl p.1))))) := by
  have hpsp := p.2.tl_spec hG
  have hqsp := q.2.tl_spec hG
  rcases h with ⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩ | ⟨r', h3, h4⟩ | ⟨rfl, hloop⟩
  · right
    have hne : q.1 ≠ p.1.tail := by
      intro e; have := congrArg List.length e; rw [h1] at this; simp at this; omega
    have hne' : q.1 ≠ p.1 := by
      intro e; have := congrArg List.length e; rw [h1] at this; simp at this
    have hb : back p q = tl p.1 ++ [k] := by
      rw [back_child hne hne', h1]; simp [tl']
    have hy : tl p.1 ++ [k] ∈ G.nodes := by
      have := hqsp.2.2.2.1; rw [h1] at this; simpa [tl'] using this
    refine ⟨?_, ?_, Or.inr ⟨hne, Or.inl ⟨k, h1, hb⟩⟩⟩
    · rw [hb]; exact Or.inl ⟨hpsp.1, hy, Or.inl ⟨k, rfl, r', h3, h4⟩⟩
    · rw [hb, hqsp.2.2.1]; rw [h1]; simp [tl']
  · right
    have hp := p.2
    rw [h1] at hp
    have hqne : q.1 ≠ [] := q.2.ne_nil
    have heq : q.1 = p.1.tail := by rw [h1]; simp
    have hb : back p q = (tl p.1).dropLast := by simp only [back, if_pos heq]
    obtain ⟨_, k', he2, he1, _, herole, _, _⟩ := hp.pred_spec hG hqne
    simp only at he2 he1 herole
    have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    have hr : r' ∈ G.erole (G.rep (tl q.1 ++ [k])) := by rw [herole]; exact h3
    obtain ⟨hn, hl⟩ := parent_nbr hG hp hqne hr h4
    refine ⟨?_, ?_, Or.inl ⟨heq, hb⟩⟩
    · rw [hb, htl]; exact Or.inl hn
    · rw [hb, htl]; exact hl
  · by_cases h2 : 2 ≤ (tl q.1).length
    · exact Or.inl ⟨⟨r', h3, h4⟩, h2⟩
    right
    have hl1 : (tl q.1).length = 1 := by
      have := node_ne_nil hG hqsp.1
      have : (tl q.1).length ≠ 0 := by simpa using this
      omega
    have hq1 := q.2.nom_of_len hG hl1
    have hne : q.1 ≠ p.1.tail := by
      intro e; rw [hq1] at e; exact lat_not_parent hG p h3 e.symm
    have hb : back p q = tl q.1 := back_nom hq1 hne
    refine ⟨?_, ?_, Or.inr ⟨hne, Or.inr (Or.inl ⟨hq1, hb, hl1, r', h3⟩)⟩⟩
    · rw [hb]; exact Or.inr (Or.inl ⟨r', h3, h4⟩)
    · rw [hb]
  · right
    have hne : q.1 ≠ q.1.tail := by
      intro h; have := congrArg List.length h; have := q.2.ne_nil
      rcases q with ⟨_ | _, _⟩ <;> simp_all
    refine ⟨?_, by rw [back_self], Or.inr ⟨hne, Or.inr (Or.inr ⟨rfl, back_self q⟩)⟩⟩
    rw [back_self]; exact Or.inr (Or.inr ⟨rfl, hloop⟩)

/-- A model edge corresponds to a graph neighbour with the same label. -/
theorem ne_graph {p q : NDom G} {r : Role} (h : NE T.rias G p r q) :
    ∃ y, G.NNbr T.rias (tl p.1) r y ∧ G.label y = G.label (tl q.1) := by
  rcases ne_back hG h with ⟨⟨r', h3, h4⟩, _⟩ | ⟨h1, h2, _⟩
  · exact ⟨_, Or.inr (Or.inl ⟨r', h3, h4⟩), rfl⟩
  · exact ⟨_, h1, h2⟩

/-- A graph neighbour is realized by a model neighbour standing for it. -/
theorem graph_img (p : NDom G) {r : Role} {y : QNode} (hn : G.NNbr T.rias (tl p.1) r y) :
    ∃ q : NDom G, NE T.rias G p r q ∧ G.label (tl q.1) = G.label y ∧ back p q = y := by
  have hpsp := p.2.tl_spec hG
  rcases hn with ⟨_, hy, ⟨k, rfl, r', h3, h4⟩ | ⟨k, hxe, r', h3, h4⟩⟩ | ⟨r', h3, h4⟩ |
      ⟨rfl, hloop⟩
  · rcases p with ⟨_ | ⟨e, q⟩, hpu⟩
    · cases hpu
    simp only [tl, List.headD_cons] at hy h3 hpsp ⊢
    have hq := NPath.step k hpu hy
    refine ⟨⟨_, hq⟩, Or.inl ⟨k, rfl, r', h3, h4⟩, ?_, ?_⟩
    · have := (hq.tl_spec hG).2.2.1; simpa [tl, tl'] using this
    · have hne : ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q) ≠ (e :: q).tail := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hne' : ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q) ≠ e :: q := by
        intro h; have := congrArg List.length h; simp at this
      simp only [back, if_neg hne, if_neg hne']; simp [tl']
  · rcases p with ⟨_ | ⟨e, q⟩, hpu⟩
    · cases hpu
    have hqne : q ≠ [] := by
      intro hq; subst hq
      cases hpu with
      | nom ho hl =>
          simp only [tl, List.headD_cons] at hxe hl
          rw [hxe] at hl; simp at hl; subst hl
          exact hG.root_out hy
    obtain ⟨hqu, k', he2, he1, _, herole, hlab, _⟩ := hpu.pred_spec hG hqne
    simp only [tl, List.headD_cons] at hxe h3
    refine ⟨⟨q, hqu⟩, Or.inr (Or.inl ⟨k', ?_, r', ?_, h4⟩), ?_, ?_⟩
    · show e :: q = (G.rep (tl q ++ [k']), tl q ++ [k']) :: q
      rw [← he2, ← he1]
    · show r' ∈ G.erole (tl q ++ [k'])
      rw [← he2, ← herole]; exact h3
    · show G.label (tl q) = G.label y
      rw [← hlab, hxe]; simp
    · simp only [back, List.tail_cons, if_true, tl, List.headD_cons]; rw [hxe]; simp
  · obtain ⟨_, hy, _, hyb, hend⟩ := hG.lat_node _ _ _ h3
    by_cases hl : y.length = 1
    · let q : NDom G := ⟨[(y, y)], .nom hy hl⟩
      have hne : q.1 ≠ p.1.tail := fun e => lat_not_parent hG p h3 e.symm
      exact ⟨q, Or.inr (Or.inr (Or.inl ⟨r', h3, h4⟩)), rfl, back_nom rfl hne⟩
    · have hp1 : (tl p.1).length = 1 := hend.resolve_right hl
      have hpe := p.2.nom_of_len hG hp1
      obtain ⟨q, hq, htl, htl'⟩ := exists_npath hG _ y rfl hy hyb
      have hne : q ≠ p.1.tail := by rw [hpe]; simpa using hq.ne_nil
      refine ⟨⟨q, hq⟩, Or.inr (Or.inr (Or.inl ⟨r', by rw [htl]; exact h3, h4⟩)), by rw [htl], ?_⟩
      have hne' : q ≠ p.1 := by
        intro e; rw [e] at htl; rw [htl] at hp1; exact hl hp1
      rw [back_child hne hne']; exact htl'
  · exact ⟨p, Or.inr (Or.inr (Or.inr ⟨rfl, hloop⟩)), rfl, back_self p⟩

end Nbhd

/-! ## The tableau -/

section Tab

variable (hG : NFinal T G)
include hG

theorem n_atLeast (p : NDom G) {n : Nat} {r : Role} {f : XS} {ys : List QNode} (hys : ys.Nodup)
    (hlen : ys.length = n) (hall : ∀ y ∈ ys, G.NNbr T.rias (tl p.1) r y ∧ f ∈ G.label y) :
    ∃ l : List (NDom G), l.Nodup ∧ l.length = n ∧
      ∀ q ∈ l, NE T.rias G p r q ∧ f ∈ G.label (tl q.1) := by
  classical
  let ψ : QNode → NDom G := fun y =>
    if h : G.NNbr T.rias (tl p.1) r y then Classical.choose (graph_img hG p h) else p
  have hψ : ∀ y ∈ ys, NE T.rias G p r (ψ y) ∧ G.label (tl (ψ y).1) = G.label y ∧
      back p (ψ y) = y := by
    intro y hy
    have hn := (hall y hy).1
    simp only [ψ, dif_pos hn]
    exact Classical.choose_spec (graph_img hG p hn)
  refine ⟨ys.map ψ, ?_, by simp [hlen], ?_⟩
  · apply List.Nodup.map_on _ hys
    intro y1 h1 y2 h2 heq
    rw [← (hψ y1 h1).2.2, ← (hψ y2 h2).2.2, heq]
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    exact ⟨(hψ y hy).1, (hψ y hy).2.1 ▸ (hall y hy).2⟩

theorem n_atMost (p : NDom G) {s : XS} (hs : s ∈ G.label (tl p.1)) {n : Nat} {r : Role} {c : XC}
    (hp : s.atMostPart = some (n, r, c))
    (l : List (NDom G)) (hl : l.Nodup)
    (hall : ∀ q ∈ l, NE T.rias G p r q ∧ (⟨c, true⟩ : XS) ∉ G.label (tl q.1)) :
    l.length ≤ n := by
  have hpsp := p.2.tl_spec hG
  have hbound := (hG.atMost _ hpsp.1 hpsp.2.1 s hs n r c hp).2
  -- blockable lateral neighbours carry `¬C` by the NN condition
  have hgood : ∀ q ∈ l, G.NNbr T.rias (tl p.1) r (back p q) ∧
      G.label (back p q) = G.label (tl q.1) ∧
      ((q.1 = p.1.tail ∧ back p q = (tl p.1).dropLast) ∨
       (q.1 ≠ p.1.tail ∧ ((∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
          back p q = tl p.1 ++ [k]) ∨
        (q.1 = [(tl q.1, tl q.1)] ∧ back p q = tl q.1 ∧ (tl q.1).length = 1 ∧
          ∃ r' : Role, r' ∈ G.lat (tl p.1) (tl q.1)) ∨
        (q = p ∧ back p q = tl p.1)))) := by
    intro q hq
    rcases ne_back hG (hall q hq).1 with ⟨⟨r', h3, h4⟩, h2⟩ | h
    · exfalso
      have hend := (hG.lat_node _ _ _ h3).2.2.2.2
      have hp1 : (tl p.1).length = 1 := hend.resolve_right (by omega)
      exact (hall q hq).2 (hG.nn _ hpsp.1 hp1 s hs n r c hp _ h2 r' h3 h4)
    · exact h
  have hmap : (l.map (back p)).Nodup := by
    apply List.Nodup.map_on _ hl
    intro q1 h1 q2 h2 heq
    apply Subtype.ext
    have hnn : tl p.1 ≠ [] := node_ne_nil hG hpsp.1
    have hlpos : (tl p.1).length ≠ 0 := by simpa using hnn
    rcases (hgood q1 h1).2.2 with ⟨a1, b1⟩ | ⟨a1, ⟨k1, c1, b1⟩ | ⟨c1, b1, l1, r1, hr1⟩ | ⟨e1, b1⟩⟩ <;>
      rcases (hgood q2 h2).2.2 with ⟨a2, b2⟩ | ⟨a2, ⟨k2, c2, b2⟩ | ⟨c2, b2, l2, r2, hr2⟩ | ⟨e2, b2⟩⟩
    · rw [a1, a2]
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · exact absurd (b1.symm.trans (heq.trans b2)).symm (hG.lat_tree _ _ _ hr2)
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · rw [c1, c2]
      have := b1.symm.trans (heq.trans b2)
      simp only [List.append_cancel_left_eq, List.cons.injEq, and_true] at this
      rw [this]
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · exact absurd (b1.symm.trans (heq.trans b2)) (hG.lat_tree _ _ _ hr1)
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · rw [c1, c2, b1.symm.trans (heq.trans b2)]
    · have E := b1.symm.trans (heq.trans b2)
      rw [c1, e2, E]; exact (p.2.nom_of_len hG (by rw [← E]; exact l1)).symm
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · exfalso; have := congrArg List.length (b1.symm.trans (heq.trans b2)); simp at this <;> omega
    · have E := b1.symm.trans (heq.trans b2)
      rw [c2, e1, ← E]; exact p.2.nom_of_len hG (by rw [E]; exact l2)
    · rw [e1, e2]
  apply le_trans (le_of_eq (List.length_map (back p)).symm)
  apply hbound _ hmap
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  exact ⟨(hgood q hq).1, (hgood q hq).2.1 ▸ (hall q hq).2⟩

/-- The element of a nominal node. -/
def nomEl (i : Nat) : NDom G := ⟨[(G.ind i, G.ind i)], .nom (hG.ind_node i).1 (hG.ind_node i).2⟩

/-- **The tableau of a finished SHOIQ graph.** -/
noncomputable def ntab : QTab T (NDom G) where
  L p := G.label (tl p.1)
  E := NE T.rias G
  ind := nomEl hG
  symm p r q h := by
    rcases h with ⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩ | ⟨r', h3, h4⟩ | h
    · exact Or.inr (Or.inl ⟨k, h1, r', h3, by simpa using h4.inverse⟩)
    · exact Or.inl ⟨k, h1, r', h3, by simpa using h4.inverse⟩
    · exact Or.inr (Or.inr (Or.inl ⟨r'.inverse, hG.lat_symm _ _ _ h3, h4.inverse⟩))
    · rcases h with ⟨rfl, r', h3, h4 | h4⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inr h4.inverse⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inl (by simpa using h4.inverse)⟩))
  mono p r s q hrs h := by
    rcases h with ⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩ | ⟨r', h3, h4⟩ | ⟨rfl, r', h3, h4 | h4⟩
    · exact Or.inl ⟨k, h1, r', h3, h4.trans hrs⟩
    · exact Or.inr (Or.inl ⟨k, h1, r', h3, h4.trans hrs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r', h3, h4.trans hrs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inl (h4.trans hrs)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, r', h3, Or.inr (h4.trans hrs)⟩))
  noW p s hs := hG.noW _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs
  nomPos p i h := by
    have hsp := p.2.tl_spec hG
    have he := hG.nomPos _ hsp.1 hsp.2.1 i h
    apply Subtype.ext
    rw [p.2.nom_of_len hG (by rw [he]; exact (hG.ind_node i).2), he]; rfl
  nomNeg p i h := by
    have hsp := p.2.tl_spec hG
    intro he
    apply hG.nomNeg _ hsp.1 hsp.2.1 i h
    rw [he]; rfl
  selfPos p r h := Or.inr (Or.inr (Or.inr ⟨rfl, r, h, Or.inl (.refl _)⟩))
  selfNeg p r h := by
    obtain ⟨hs, hn⟩ := hG.selfNeg _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 r h
    refine ⟨hs, fun he => hn ?_⟩
    rcases he with ⟨k, h1, -⟩ | ⟨k, h1, -⟩ | ⟨r', h3, h4⟩ | ⟨-, hloop⟩
    · have := congrArg List.length h1; simp at this
    · have := congrArg List.length h1; simp at this
    · exact Or.inr (Or.inl ⟨r', h3, h4⟩)
    · exact Or.inr (Or.inr ⟨rfl, hloop⟩)
  clash p := hG.clash _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1
  not p := hG.not _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1
  and p := hG.and _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1
  or p := hG.or _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1
  rule p := hG.rule _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1
  domain p δ hδ q h := by
    obtain ⟨y, hy, _⟩ := ne_graph hG h
    exact hG.domain _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 δ hδ y hy
  all p s hs S f hf q h := by
    obtain ⟨y, hy, hl⟩ := ne_graph hG h
    show f ∈ G.label (tl q.1)
    rw [← hl]; exact hG.all _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs S f hf y hy
  allTrans p s hs S f hf R htr hRS q h := by
    obtain ⟨y, hy, hl⟩ := ne_graph hG h
    show s.retarget R ∈ G.label (tl q.1)
    rw [← hl]
    exact hG.allTrans _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs S f hf R htr hRS y hy
  ex p s hs r f hf := by
    obtain ⟨y, hy, hfy⟩ := hG.ex _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs r f hf
    obtain ⟨q, hq, hl, -⟩ := graph_img hG p hy
    exact ⟨q, hq, show f ∈ G.label (tl q.1) from hl ▸ hfy⟩
  atLeast p s hs n r f hf := by
    obtain ⟨ys, hys, hlen, hall⟩ := hG.atLeast _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs n r f hf
    exact n_atLeast hG p hys hlen hall
  atMost p s hs n r c hp :=
    ⟨(hG.atMost _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs n r c hp).1,
      fun l hl hall => n_atMost hG p hs hp l hl hall⟩

end Tab

/-- **Model existence for SHOIQ with an ABox.**  A finished clash-free SHOIQ
graph whose individual nodes carry their asserted types, are linked by
lateral edges for the asserted roles and are distinct for `different`
assertions has a model of TBox and ABox in which every unblocked node's
label is satisfied (at an element whose named classes are exactly those
in the label). -/
theorem nmodel_of_final {O : XTBox} {A : XABox} (hG : NFinal T G) (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (htypes : ∀ p ∈ A.types, (⟨p.2, false⟩ : XS) ∈ G.label (G.ind p.1))
    (hroles : ∀ p ∈ A.roles, p.1 ∈ G.lat (G.ind p.2.1) (G.ind p.2.2))
    (hdiff : ∀ p ∈ A.diff, G.ind p.1 ≠ G.ind p.2) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ I.modelsABox A ∧
      ∀ x ∈ G.nodes, ¬ G.blk x → ∃ d : D, (∀ s ∈ G.label x, I.satS s d) ∧
        ∀ a, I.sat (.atom a) d ↔ (⟨.atom a, false⟩ : XS) ∈ G.label x := by
  have hi0 := (hG.ind_node 0).1
  obtain ⟨p₀, hp₀, -⟩ := exists_npath hG _ _ rfl hi0 (hG.nom_unb _ hi0 (hG.ind_node 0).2)
  obtain ⟨hI, hA, hsat⟩ := qtab_abox_model (ntab hG) hch hcomp (A := A)
    (fun p hp => by
      show (⟨p.2, false⟩ : XS) ∈ G.label (tl [(G.ind p.1, G.ind p.1)])
      exact htypes p hp)
    (fun p hp => Or.inr (Or.inr (Or.inl ⟨p.1, hroles p hp, .refl _⟩)))
    (fun p hp h => hdiff p hp (by
      have := congrArg (fun q : NDom G => tl q.1) h
      simpa [nomEl, tl] using this))
    ⟨p₀, hp₀⟩
  refine ⟨_, _, hI, hA, fun x hx hb => ?_⟩
  obtain ⟨q, hq, htl, -⟩ := exists_npath hG _ x rfl hx hb
  refine ⟨⟨q, hq⟩, fun s hs => hsat _ s (by show s ∈ G.label (tl q); rw [htl]; exact hs), ?_⟩
  intro a
  show (⟨.atom a, false⟩ : XS) ∈ G.label (tl q) ↔ _
  rw [htl]

end ContextCalculus.KoncludeHT
