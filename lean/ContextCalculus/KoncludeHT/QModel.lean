import ContextCalculus.KoncludeHT.XSoundness

/-!
# SHIQ: model construction by unravelling a pairwise-blocked graph

Completeness for qualified number restrictions.  A finished SHIQ completion
graph (`QFinal`: tree of path-named nodes, labels, incoming edge roles,
blocking status with pairwise blockers, and the saturation conditions of
every rule including `≥`, the choose rule and the `≤` bound) has a model:
the *unravelling* whose elements are paths `(x₀/x₀') … (xₙ/xₙ')` through the
graph, where `xᵢ'` is a child of `xᵢ₋₁` and `xᵢ` its pairwise blocker (or
`xᵢ'` itself).  Pairwise blocking (`L(x) = L(x')`, `L(parent x) =
L(parent x')`, equal incoming edge roles) makes the neighbours of a path
correspond injectively to the graph neighbours of its last node, which is
what the `≤` and `≥` counting needs.  Cardinalities range over simple roles
(`Simple`), as OWL's global restrictions require.

Main result: `qmodel_of_final`.
-/

namespace ContextCalculus.KoncludeHT

abbrev QNode := List Nat

structure QGraph where
  nodes : Finset QNode
  label : QNode → Finset XS
  erole : QNode → Finset Role
  blk : QNode → Prop
  rep : QNode → QNode

namespace QGraph

variable (H : List RIA) (G : QGraph)

def Nbr (x : QNode) (r : Role) (y : QNode) : Prop :=
  x ∈ G.nodes ∧ y ∈ G.nodes ∧
    ((∃ k, y = x ++ [k] ∧ ∃ r' ∈ G.erole y, SubRole H r' r) ∨
     (∃ k, x = y ++ [k] ∧ ∃ r' ∈ G.erole x, SubRole H r'.inverse r))

/-- Rules are applied at unblocked nodes and at their children. -/
def Active (x : QNode) : Prop :=
  x ∈ G.nodes ∧ (¬ G.blk x ∨ ∃ z k, x = z ++ [k] ∧ ¬ G.blk z)

end QGraph

/-- No transitive subrole: the roles cardinality restrictions may use. -/
def Simple (T : XTerm) (r : Role) : Prop := ∀ R : Role, R.name ∈ T.trans → ¬ SubRole T.rias R r

def XLRule.PosTrig (r : XLRule) : Prop := ∀ t ∈ r.trig, ∃ a, t = ⟨.atom a, false⟩

/-- A descriptor of the SHIQ fragment at top level. -/
def XS.Shiq (s : XS) : Prop :=
  match s.c with
  | .nom _ => False
  | .self _ => False
  | .allw _ _ => False
  | _ => True

/-- A finished, clash-free SHIQ graph, without the blocking condition. -/
structure QSat (T : XTerm) (G : QGraph) : Prop where
  root : [] ∈ G.nodes
  tree : ∀ x k, x ++ [k] ∈ G.nodes → x ∈ G.nodes
  root_unb : ¬ G.blk []
  down : ∀ x k, G.blk x → G.blk (x ++ [k])
  rep_node : ∀ x k, ¬ G.blk x → x ++ [k] ∈ G.nodes →
    G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) ∧ G.rep (x ++ [k]) ≠ []
  rep_self : ∀ y, ¬ G.blk y → G.rep y = y
  shiq : ∀ x, G.Active x → ∀ s ∈ G.label x, s.Shiq
  clash : ∀ x, G.Active x →
    (∀ c, ¬ ((⟨c, false⟩ : XS) ∈ G.label x ∧ (⟨c, true⟩ : XS) ∈ G.label x)) ∧
    (⟨.bottom, false⟩ : XS) ∉ G.label x ∧ (⟨.top, true⟩ : XS) ∉ G.label x ∧
    ∀ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∉ G.label x
  not : ∀ x, G.Active x → ∀ s ∈ G.label x, ∀ p, s.notPart = some p → p ∈ G.label x
  and : ∀ x, G.Active x → ∀ s ∈ G.label x, ∀ p q, s.andParts = some (p, q) →
    p ∈ G.label x ∧ q ∈ G.label x
  or : ∀ x, G.Active x → ∀ s ∈ G.label x, ∀ p q, s.orParts = some (p, q) →
    p ∈ G.label x ∨ q ∈ G.label x
  rule : ∀ x, G.Active x → ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ t ∈ ρ.trig, t ∈ G.label x) →
    ρ.cons ∈ G.label x
  domain : ∀ x, G.Active x → ∀ δ ∈ T.domains, ∀ y, G.Nbr T.rias x δ.role y → δ.cons ∈ G.label x
  all : ∀ x, G.Active x → ∀ s ∈ G.label x, ∀ r f, s.allFiller = some (r, f) →
    ∀ y, G.Nbr T.rias x r y → f ∈ G.label y
  allTrans : ∀ x, G.Active x → ∀ s ∈ G.label x, ∀ S f, s.allFiller = some (S, f) →
    ∀ R : Role, R.name ∈ T.trans → SubRole T.rias R S → ∀ y, G.Nbr T.rias x R y →
      s.retarget R ∈ G.label y
  ex : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ r f, s.exFiller = some (r, f) →
    ∃ y, G.Nbr T.rias x r y ∧ f ∈ G.label y
  atLeast : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r f, s.atLeastPart = some (n, r, f) →
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, G.Nbr T.rias x r y ∧ f ∈ G.label y
  atMost : ∀ x ∈ G.nodes, ¬ G.blk x → ∀ s ∈ G.label x, ∀ n r c, s.atMostPart = some (n, r, c) →
    Simple T r ∧
    (∀ y, G.Nbr T.rias x r y → (⟨c, false⟩ : XS) ∈ G.label y ∨ (⟨c, true⟩ : XS) ∈ G.label y) ∧
    ∀ ys : List QNode, ys.Nodup → (∀ y ∈ ys, G.Nbr T.rias x r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) →
      ys.length ≤ n

/-- A finished, clash-free SHIQ graph with pairwise blocking. -/
structure QFinal (T : XTerm) (G : QGraph) : Prop extends QSat T G where
  pairwise : ∀ x k, ¬ G.blk x → x ++ [k] ∈ G.nodes → G.blk (x ++ [k]) →
    G.label (G.rep (x ++ [k])) = G.label (x ++ [k]) ∧
    G.label (G.rep (x ++ [k])).dropLast = G.label x ∧
    G.erole (G.rep (x ++ [k])) = G.erole (x ++ [k])

/-! ## Paths -/

abbrev QPath := List (QNode × QNode)

inductive UPath (G : QGraph) : QPath → Prop
  | root : UPath G [([], [])]
  | step {e : QNode × QNode} {q : QPath} (k : Nat) : UPath G (e :: q) → e.1 ++ [k] ∈ G.nodes →
      UPath G ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q)

def tl (p : QPath) : QNode := (p.headD ([], [])).1
def tl' (p : QPath) : QNode := (p.headD ([], [])).2

variable {T : XTerm} {G : QGraph}

section Paths

variable (hG : QFinal T G)
include hG

theorem UPath.tl_spec {p : QPath} (h : UPath G p) :
    tl p ∈ G.nodes ∧ ¬ G.blk (tl p) ∧ G.label (tl p) = G.label (tl' p) ∧ tl' p ∈ G.nodes ∧
      G.Active (tl' p) := by
  induction h with
  | root => exact ⟨hG.root, hG.root_unb, rfl, hG.root, hG.root, Or.inl hG.root_unb⟩
  | step k hq hy ih =>
      rename_i e q
      simp only [tl, tl', List.headD_cons] at ih ⊢
      obtain ⟨hn, hb, hrb⟩ := hG.rep_node e.1 k ih.2.1 hy
      refine ⟨hn, hb, ?_, hy, hy, Or.inr ⟨e.1, k, rfl, ih.2.1⟩⟩
      by_cases hyb : G.blk (e.1 ++ [k])
      · exact (hG.pairwise e.1 k ih.2.1 hy hyb).1
      · rw [hG.rep_self _ hyb]

/-- Facts about the predecessor of a non-root path. -/
theorem UPath.pred_spec {e : QNode × QNode} {q : QPath} (h : UPath G (e :: q)) (hq : q ≠ []) :
    UPath G q ∧ ∃ k, e.2 = tl q ++ [k] ∧ e.1 = G.rep e.2 ∧ e.1 ≠ [] ∧
      G.erole e.1 = G.erole e.2 ∧ G.label e.1.dropLast = G.label (tl q) := by
  cases h with
  | root => exact absurd rfl hq
  | step k hq' hy =>
      rename_i e' q'
      have ih := UPath.tl_spec hG hq'
      simp only [tl, List.headD_cons] at ih
      obtain ⟨_, _, hrne⟩ := hG.rep_node e'.1 k ih.2.1 hy
      refine ⟨hq', k, rfl, rfl, hrne, ?_⟩
      by_cases hyb : G.blk (e'.1 ++ [k])
      · have := hG.pairwise e'.1 k ih.2.1 hy hyb
        exact ⟨this.2.2, this.2.1⟩
      · rw [hG.rep_self _ hyb]; simp; rfl

omit hG in
theorem UPath.single {e : QNode × QNode} (h : UPath G [e]) : e = ([], []) := by
  cases h with
  | root => rfl

end Paths

def UDom (G : QGraph) : Type := {p : QPath // UPath G p}

/-- Edges of the unravelling. -/
def UE (H : List RIA) (G : QGraph) (p : UDom G) (r : Role) (q : UDom G) : Prop :=
  (∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
      ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r) ∨
  (∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole H r'.inverse r)

theorem UE.symm {H : List RIA} {p q : UDom G} {r : Role} : UE H G p r q ↔ UE H G q r.inverse p := by
  unfold UE
  constructor
  · rintro (⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, r', h3, h4.inverse⟩
    · exact Or.inl ⟨k, h1, r', h3, by simpa using h4.inverse⟩
  · rintro (⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, r', h3, by simpa using h4.inverse⟩
    · exact Or.inl ⟨k, h1, r', h3, by simpa using h4.inverse⟩

theorem UE.mono {H : List RIA} {p q : UDom G} {r s : Role} (hrs : SubRole H r s)
    (h : UE H G p r q) : UE H G p s q := by
  rcases h with ⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩
  · exact Or.inl ⟨k, h1, r', h3, h4.trans hrs⟩
  · exact Or.inr ⟨k, h1, r', h3, h4.trans hrs⟩

def UCanon (T : XTerm) (G : QGraph) (p : UDom G) (r : Role) (q : UDom G) : Prop :=
  UE T.rias G p r q ∨ ∃ R : Role, R.name ∈ T.trans ∧ SubRole T.rias R r ∧
    Relation.TransGen (fun u v : UDom G => UE T.rias G u R v) p q

theorem UCanon.mono {p q : UDom G} {r s : Role} (hrs : SubRole T.rias r s)
    (h : UCanon T G p r q) : UCanon T G p s q := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (h.mono hrs)
  · exact Or.inr ⟨R, hR, hsub.trans hrs, ht⟩

theorem UCanon.swap {p q : UDom G} {r : Role} (h : UCanon T G q r p) :
    UCanon T G p r.inverse q := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (UE.symm.1 h)
  · refine Or.inr ⟨R.inverse, by simpa using hR, hsub.inverse, ?_⟩
    clear hsub hR
    induction ht with
    | single h => exact .single (UE.symm.1 h)
    | tail _ h ih => exact Relation.TransGen.head (UE.symm.1 h) ih

def ucanon (T : XTerm) (G : QGraph) (p₀ : UDom G) : XInterp (UDom G) where
  atom a p := (⟨.atom a, false⟩ : XS) ∈ G.label (tl p.1)
  role n p q := UCanon T G p ⟨n, false⟩ q
  ind _ := p₀

theorem ucanon_rel {p₀ : UDom G} (r : Role) (p q : UDom G) :
    (ucanon T G p₀).rel r p q ↔ UCanon T G p r q := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [XInterp.rel, XInterp.toInterp, Interp.rel, ucanon]
  · simp only [XInterp.rel, XInterp.toInterp, Interp.rel, ucanon, if_true]
    constructor
    · intro h; simpa [Role.inverse] using h.swap
    · intro h; simpa [Role.inverse] using h.swap

theorem ucanon_trans {p₀ : UDom G} {n : Nat} (hn : n ∈ T.trans) :
    (ucanon T G p₀).TransRole n := by
  intro x y z h1 h2
  have toT : ∀ {u v : UDom G}, UCanon T G u ⟨n, false⟩ v →
      Relation.TransGen (fun u v : UDom G => UE T.rias G u ⟨n, false⟩ v) u v := by
    intro u v h
    rcases h with h | ⟨R, _, hsub, ht⟩
    · exact .single h
    · exact Relation.TransGen.mono (fun a b h => UE.mono hsub h) ht
  exact Or.inr ⟨⟨n, false⟩, hn, .refl _, (toT h1).trans (toT h2)⟩

/-! ## Neighbourhood correspondence -/

section Nbhd

variable (hG : QFinal T G)
include hG

/-- A model edge corresponds to a graph neighbour of the last node with the
same label. -/
theorem UE.graph {p q : UDom G} {r : Role} (h : UE T.rias G p r q) :
    ∃ y, G.Nbr T.rias (tl p.1) r y ∧ G.label y = G.label (tl q.1) ∧
      (p.1.length < q.1.length → y = tl' q.1) ∧
      (q.1.length < p.1.length → y = (tl p.1).dropLast) ∧
      (p.1.length < q.1.length ∨ q.1.length < p.1.length) := by
  have hp := p.2.tl_spec hG
  rcases h with ⟨k, h1, r', h3, h4⟩ | ⟨k, h1, r', h3, h4⟩
  · have hq := q.2
    rw [h1] at hq
    have hql := q.2.tl_spec hG
    rw [h1] at hql
    simp only [tl, tl', List.headD_cons] at hql
    have hy : tl p.1 ++ [k] ∈ G.nodes := hql.2.2.2.1
    refine ⟨tl p.1 ++ [k], ⟨hp.1, hy, Or.inl ⟨k, rfl, r', h3, h4⟩⟩, ?_, ?_, ?_, ?_⟩
    · rw [h1]; simp only [tl, List.headD_cons]; exact hql.2.2.1.symm
    · intro _; rw [h1]; simp [tl']
    · intro hlt; rw [h1] at hlt; simp at hlt; omega
    · left; rw [h1]; simp
  · have hpp := p.2
    rw [h1] at hpp
    have hne : q.1 ≠ [] := by
      intro h; have := q.2; rw [h] at this; cases this
    obtain ⟨_, k', he2, he1, hrne, herole, hlab⟩ := hpp.pred_spec hG hne
    simp only at he2 he1
    have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    have hq := q.2.tl_spec hG
    refine ⟨(tl p.1).dropLast, ⟨hp.1, ?_, Or.inr ⟨(tl p.1).getLast (by rw [htl]; exact hrne), ?_,
      r', ?_, h4⟩⟩, ?_, ?_, ?_, ?_⟩
    · -- the parent of a node is a node
      have := List.dropLast_append_getLast (l := tl p.1) (by rw [htl]; exact hrne)
      exact hG.tree _ _ (this ▸ hp.1)
    · exact (List.dropLast_append_getLast _).symm
    · rw [htl, herole]; exact h3
    · rw [htl]; exact hlab
    · intro hlt; rw [h1] at hlt; simp at hlt; omega
    · intro _; rfl
    · right; rw [h1]; simp

/-- A graph neighbour of the last node of a path is realized by a model
neighbour with the same label. -/
theorem graph_to_model (p : UDom G) {r : Role} {y : QNode} (hn : G.Nbr T.rias (tl p.1) r y) :
    ∃ q : UDom G, UE T.rias G p r q ∧ G.label (tl q.1) = G.label y ∧
      ((∃ k, y = tl p.1 ++ [k]) → p.1.length < q.1.length ∧ tl' q.1 = y) ∧
      ((∃ k, tl p.1 = y ++ [k]) → q.1.length < p.1.length) := by
  rcases p with ⟨_ | ⟨e, q⟩, hpu⟩
  · cases hpu
  have hp := hpu.tl_spec hG
  simp only [tl, tl', List.headD_cons] at hp hn ⊢
  rcases hn with ⟨_, hy, ⟨k, rfl, r', h3, h4⟩ | ⟨k, hxe, r', h3, h4⟩⟩
  · refine ⟨⟨_, UPath.step k hpu hy⟩, Or.inl ⟨k, rfl, r', h3, h4⟩, ?_, ?_, ?_⟩
    · simp only [tl, List.headD_cons]
      by_cases hyb : G.blk (e.1 ++ [k])
      · exact (hG.pairwise _ k hp.2.1 hy hyb).1
      · rw [hG.rep_self _ hyb]
    · intro _; simp [tl']
    · rintro ⟨k', hk'⟩
      have := congrArg List.length hk'; simp at this
  · have hqne : q ≠ [] := by
      intro hq; subst hq
      have := hpu.single; subst this
      simp at hxe
    obtain ⟨hqu, k', he2, he1, hrne, herole, hlab⟩ := hpu.pred_spec hG hqne
    refine ⟨⟨q, hqu⟩, Or.inr ⟨k', ?_, r', ?_, h4⟩, ?_, ?_, ?_⟩
    · show e :: q = (G.rep (tl q ++ [k']), tl q ++ [k']) :: q
      rw [← he2, ← he1]
    · show r' ∈ G.erole (tl q ++ [k'])
      rw [← he2, ← herole]; exact h3
    · show G.label (tl q) = G.label y
      rw [← hlab, hxe]; simp
    · rintro ⟨k'', hk''⟩
      rw [hxe] at hk''
      have := congrArg List.length hk''; simp at this
    · intro _; simp

end Nbhd

theorem UE.shape {H : List RIA} {p q : UDom G} {r : Role} (h : UE H G p r q) :
    (p.1.length < q.1.length → q.1 = (G.rep (tl' q.1), tl' q.1) :: p.1) ∧
    (q.1.length < p.1.length → q.1 = p.1.tail) := by
  rcases h with ⟨k, h1, _⟩ | ⟨k, h1, _⟩
  · refine ⟨fun _ => ?_, fun hlt => ?_⟩
    · rw [h1]; simp [tl']
    · rw [h1] at hlt; simp at hlt; omega
  · refine ⟨fun hlt => ?_, fun _ => ?_⟩
    · rw [h1] at hlt; simp at hlt; omega
    · rw [h1]; simp

/-! ## Truth lemma -/

def XInterp.modelsPosTerm {D : Type} (I : XInterp D) (T : XTerm) : Prop :=
  (∀ r ∈ T.rules, r.PosTrig → I.modelsRule r) ∧ (∀ d ∈ T.domains, I.modelsDomain d) ∧
    (∀ a ∈ T.rias, I.modelsRIA a) ∧ (∀ n ∈ T.trans, I.TransRole n) ∧
    (∀ ch ∈ T.chains, I.modelsChain ch)

/-- The root path. -/
def uroot (G : QGraph) : UDom G := ⟨[([], [])], UPath.root⟩

section Truth

variable (hG : QFinal T G)
include hG

theorem tl_active (p : UDom G) : G.Active (tl p.1) :=
  ⟨(p.2.tl_spec hG).1, Or.inl (p.2.tl_spec hG).2.1⟩

theorem u_all (p q : UDom G) {s f : XS} {S r : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) (hrS : SubRole T.rias r S) (h : UE T.rias G p r q) :
    f ∈ G.label (tl q.1) ∧ (r.name ∈ T.trans → s.retarget r ∈ G.label (tl q.1)) := by
  obtain ⟨y, hn, hl, -⟩ := h.graph hG
  rw [← hl]
  have hn' : G.Nbr T.rias (tl p.1) S y := by
    rcases hn with ⟨h1, h2, ⟨k, h3, r', h4, h5⟩ | ⟨k, h3, r', h4, h5⟩⟩
    · exact ⟨h1, h2, Or.inl ⟨k, h3, r', h4, h5.trans hrS⟩⟩
    · exact ⟨h1, h2, Or.inr ⟨k, h3, r', h4, h5.trans hrS⟩⟩
  exact ⟨hG.all _ (tl_active hG p) s hs S f hf y hn',
    fun htr => hG.allTrans _ (tl_active hG p) s hs S f hf r htr hrS y hn⟩

theorem u_all_canon (p q : UDom G) {s f : XS} {S : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) (h : UCanon T G p S q) : f ∈ G.label (tl q.1) := by
  rcases h with h | ⟨R, htr, hRS, ht⟩
  · exact (u_all hG p q hs hf (.refl _) h).1
  · have key : ∀ v, Relation.TransGen (fun u v : UDom G => UE T.rias G u R v) p v →
        s.retarget R ∈ G.label (tl v.1) ∧ f ∈ G.label (tl v.1) := by
      intro v hv
      induction hv with
      | single h =>
          have := u_all hG p _ hs hf hRS h
          exact ⟨this.2 htr, this.1⟩
      | tail _ h ih =>
          rename_i b c _
          have hf' := XS.allFiller_retarget hf R
          have := u_all hG b c ih.1 hf' (.refl _) h
          refine ⟨?_, this.1⟩
          have h2 := this.2 htr
          rwa [XS.retarget_retarget hf] at h2
    exact (key q ht).2

theorem u_ex (p : UDom G) {s f : XS} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.exFiller = some (r, f)) : ∃ q : UDom G, UE T.rias G p r q ∧ f ∈ G.label (tl q.1) := by
  obtain ⟨y, hn, hfy⟩ := hG.ex _ (p.2.tl_spec hG).1 (p.2.tl_spec hG).2.1 s hs r f hf
  obtain ⟨q, hq, hl, -⟩ := graph_to_model hG p hn
  exact ⟨q, hq, hl ▸ hfy⟩

theorem u_atLeast (p : UDom G) {n : Nat} {r : Role} {f : XS} {ys : List QNode} (hys : ys.Nodup)
    (hlen : ys.length = n) (hall : ∀ y ∈ ys, G.Nbr T.rias (tl p.1) r y ∧ f ∈ G.label y) :
    ∃ l : List (UDom G), l.Nodup ∧ l.length = n ∧
      ∀ q ∈ l, UE T.rias G p r q ∧ f ∈ G.label (tl q.1) := by
  classical
  let ψ : QNode → UDom G := fun y =>
    if h : G.Nbr T.rias (tl p.1) r y then Classical.choose (graph_to_model hG p h) else p
  have hψ : ∀ y ∈ ys, UE T.rias G p r (ψ y) ∧ G.label (tl (ψ y).1) = G.label y ∧
      ((∃ k, y = tl p.1 ++ [k]) → p.1.length < (ψ y).1.length ∧ tl' (ψ y).1 = y) ∧
      ((∃ k, tl p.1 = y ++ [k]) → (ψ y).1.length < p.1.length) := by
    intro y hy
    have hn := (hall y hy).1
    simp only [ψ, dif_pos hn]
    exact Classical.choose_spec (graph_to_model hG p hn)
  refine ⟨ys.map ψ, ?_, by simp [hlen], ?_⟩
  · apply List.Nodup.map_on _ hys
    intro y1 h1 y2 h2 heq
    have s1 := hψ y1 h1
    have s2 := hψ y2 h2
    rcases (hall y1 h1).1 with ⟨_, _, ⟨k1, e1, _⟩ | ⟨k1, e1, _⟩⟩ <;>
      rcases (hall y2 h2).1 with ⟨_, _, ⟨k2, e2, _⟩ | ⟨k2, e2, _⟩⟩
    · rw [← (s1.2.2.1 ⟨k1, e1⟩).2, ← (s2.2.2.1 ⟨k2, e2⟩).2, heq]
    · have a := (s1.2.2.1 ⟨k1, e1⟩).1; have b := s2.2.2.2 ⟨k2, e2⟩; rw [heq] at a; omega
    · have a := s1.2.2.2 ⟨k1, e1⟩; have b := (s2.2.2.1 ⟨k2, e2⟩).1; rw [heq] at a; omega
    · rw [e1] at e2; exact (List.append_inj' e2 rfl).1
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    exact ⟨(hψ y hy).1, (hψ y hy).2.1 ▸ (hall y hy).2⟩

theorem u_atMost (p : UDom G) {n : Nat} {r : Role} {c : XC}
    (hbound : ∀ ys : List QNode, ys.Nodup →
      (∀ y ∈ ys, G.Nbr T.rias (tl p.1) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) → ys.length ≤ n)
    (l : List (UDom G)) (hl : l.Nodup)
    (hall : ∀ q ∈ l, UE T.rias G p r q ∧ (⟨c, false⟩ : XS) ∈ G.label (tl q.1)) :
    l.length ≤ n := by
  classical
  let φ : UDom G → QNode := fun q =>
    if h : UE T.rias G p r q then Classical.choose (h.graph hG) else []
  have hφ : ∀ q ∈ l, G.Nbr T.rias (tl p.1) r (φ q) ∧ G.label (φ q) = G.label (tl q.1) ∧
      (p.1.length < q.1.length → φ q = tl' q.1) ∧
      (q.1.length < p.1.length → φ q = (tl p.1).dropLast) ∧
      (p.1.length < q.1.length ∨ q.1.length < p.1.length) := by
    intro q hq
    have h := (hall q hq).1
    simp only [φ, dif_pos h]
    exact Classical.choose_spec (h.graph hG)
  have hmap : (l.map φ).Nodup := by
    apply List.Nodup.map_on _ hl
    intro q1 h1 q2 h2 heq
    have s1 := hφ q1 h1
    have s2 := hφ q2 h2
    have sh1 := (hall q1 h1).1.shape
    have sh2 := (hall q2 h2).1.shape
    apply Subtype.ext
    rcases s1.2.2.2.2 with l1 | l1 <;> rcases s2.2.2.2.2 with l2 | l2
    · rw [sh1.1 l1, sh2.1 l2, ← s1.2.2.1 l1, ← s2.2.2.1 l2, heq]
    · exfalso
      have a : (tl p.1).dropLast = tl' q1.1 := by rw [← s2.2.2.2.1 l2, ← heq, s1.2.2.1 l1]
      have htl : tl' q1.1 = tl p.1 ++ [((tl' q1.1).getLast?).getD 0] := by
        rcases (hall q1 h1).1 with ⟨k, e, _⟩ | ⟨k, e, _⟩
        · rw [e]; simp [tl']
        · rw [e] at l1; simp at l1; omega
      have := congrArg List.length a
      rw [htl] at this; simp at this
    · exfalso
      have a : (tl p.1).dropLast = tl' q2.1 := by rw [← s1.2.2.2.1 l1, heq, s2.2.2.1 l2]
      have htl : tl' q2.1 = tl p.1 ++ [((tl' q2.1).getLast?).getD 0] := by
        rcases (hall q2 h2).1 with ⟨k, e, _⟩ | ⟨k, e, _⟩
        · rw [e]; simp [tl']
        · rw [e] at l2; simp at l2; omega
      have := congrArg List.length a
      rw [htl] at this; simp at this
    · rw [sh1.2 l1, sh2.2 l2]
  apply le_trans (le_of_eq (List.length_map φ).symm)
  apply hbound _ hmap
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  exact ⟨(hφ q hq).1, (hφ q hq).2.1 ▸ (hall q hq).2⟩

/-- **Truth lemma for the unravelling.** -/
theorem u_truth (p₀ : UDom G) (c : XC) : ∀ p : UDom G,
    ((⟨c, false⟩ : XS) ∈ G.label (tl p.1) → (ucanon T G p₀).sat c p) ∧
    ((⟨c, true⟩ : XS) ∈ G.label (tl p.1) → ¬ (ucanon T G p₀).sat c p) := by
  have act := tl_active hG
  have shq : ∀ (p : UDom G) {b : Bool} {c : XC}, (⟨c, b⟩ : XS) ∈ G.label (tl p.1) → XS.Shiq ⟨c, b⟩ :=
    fun p _ _ h => hG.shiq _ (act p) _ h
  have unb : ∀ p : UDom G, tl p.1 ∈ G.nodes ∧ ¬ G.blk (tl p.1) := fun p =>
    ⟨(p.2.tl_spec hG).1, (p.2.tl_spec hG).2.1⟩
  induction c with
  | top => intro p; exact ⟨fun _ => trivial, fun h _ => (hG.clash _ (act p)).2.2.1 h⟩
  | bottom => intro p; exact ⟨fun h => (hG.clash _ (act p)).2.1 h, fun _ h => h⟩
  | atom a => intro p; exact ⟨fun h => h, fun h h' => (hG.clash _ (act p)).1 _ ⟨h', h⟩⟩
  | nom i => intro p; exact ⟨fun h => absurd (shq p h) id, fun h => absurd (shq p h) id⟩
  | self r => intro p; exact ⟨fun h => absurd (shq p h) id, fun h => absurd (shq p h) id⟩
  | allw w c _ => intro p; exact ⟨fun h => absurd (shq p h) id, fun h => absurd (shq p h) id⟩
  | not c ih =>
      intro p
      constructor
      · intro h hs; exact (ih p).2 (hG.not _ (act p) _ h ⟨c, true⟩ rfl) hs
      · intro h hs; exact hs ((ih p).1 (hG.not _ (act p) _ h ⟨c, false⟩ rfl))
  | and c d ihc ihd =>
      intro p
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hG.and _ (act p) _ h ⟨c, false⟩ ⟨d, false⟩ rfl
        exact ⟨(ihc p).1 h1, (ihd p).1 h2⟩
      · intro h hs
        rcases hG.or _ (act p) _ h ⟨c, true⟩ ⟨d, true⟩ rfl with h1 | h1
        · exact (ihc p).2 h1 hs.1
        · exact (ihd p).2 h1 hs.2
  | or c d ihc ihd =>
      intro p
      constructor
      · intro h
        rcases hG.or _ (act p) _ h ⟨c, false⟩ ⟨d, false⟩ rfl with h1 | h1
        · exact Or.inl ((ihc p).1 h1)
        · exact Or.inr ((ihd p).1 h1)
      · intro h hs
        obtain ⟨h1, h2⟩ := hG.and _ (act p) _ h ⟨c, true⟩ ⟨d, true⟩ rfl
        rcases hs with hs | hs
        · exact (ihc p).2 h1 hs
        · exact (ihd p).2 h2 hs
  | some r c ih =>
      intro p
      constructor
      · intro h
        obtain ⟨q, hq, hfq⟩ := u_ex hG p h (f := ⟨c, false⟩) (r := r) rfl
        exact ⟨q, (ucanon_rel r p q).2 (Or.inl hq), (ih q).1 hfq⟩
      · rintro h ⟨q, hrel, hq⟩
        exact (ih q).2 (u_all_canon hG p q h (f := ⟨c, true⟩) (S := r) rfl
          ((ucanon_rel r p q).1 hrel)) hq
  | all r c ih =>
      intro p
      constructor
      · intro h q hrel
        exact (ih q).1 (u_all_canon hG p q h (f := ⟨c, false⟩) (S := r) rfl
          ((ucanon_rel r p q).1 hrel))
      · intro h hall
        obtain ⟨q, hq, hfq⟩ := u_ex hG p h (f := ⟨c, true⟩) (r := r) rfl
        exact (ih q).2 hfq (hall q ((ucanon_rel r p q).2 (Or.inl hq)))
  | atLeast n r c ih =>
      intro p
      -- shared: the `≤` direction for `¬ ≥ (m+1)`
      constructor
      · intro h
        obtain ⟨ys, hys, hlen, hall⟩ :=
          hG.atLeast _ (unb p).1 (unb p).2 _ h n r ⟨c, false⟩ rfl
        obtain ⟨l, hl, hll, hallq⟩ := u_atLeast hG p hys hlen hall
        exact ⟨l, hl, hll, fun q hq => ⟨(ucanon_rel r p q).2 (Or.inl (hallq q hq).1),
          (ih q).1 (hallq q hq).2⟩⟩
      · intro h hs
        cases n with
        | zero => exact (hG.clash _ (act p)).2.2.2 r c h
        | succ m =>
            obtain ⟨hsimp, hch, hbound⟩ := hG.atMost _ (unb p).1 (unb p).2 _ h m r c rfl
            obtain ⟨l, hl, hll, hallq⟩ := hs
            have := u_atMost hG p hbound l hl (fun q hq => by
              obtain ⟨hrel, hsat⟩ := hallq q hq
              rcases (ucanon_rel r p q).1 hrel with hu | ⟨R, htr, hRr, _⟩
              · refine ⟨hu, ?_⟩
                obtain ⟨y, hn, hly, -⟩ := hu.graph hG
                rcases hch y hn with hc | hc
                · exact hly ▸ hc
                · exact absurd hsat ((ih q).2 (hly ▸ hc))
              · exact absurd hRr (hsimp R htr))
            omega
  | atMost n r c ih =>
      intro p
      constructor
      · intro h l hl hallq
        obtain ⟨hsimp, hch, hbound⟩ := hG.atMost _ (unb p).1 (unb p).2 _ h n r c rfl
        exact u_atMost hG p hbound l hl (fun q hq => by
          obtain ⟨hrel, hsat⟩ := hallq q hq
          rcases (ucanon_rel r p q).1 hrel with hu | ⟨R, htr, hRr, _⟩
          · refine ⟨hu, ?_⟩
            obtain ⟨y, hn, hly, -⟩ := hu.graph hG
            rcases hch y hn with hc | hc
            · exact hly ▸ hc
            · exact absurd hsat ((ih q).2 (hly ▸ hc))
          · exact absurd hRr (hsimp R htr))
      · intro h hs
        obtain ⟨ys, hys, hlen, hall⟩ :=
          hG.atLeast _ (unb p).1 (unb p).2 _ h (n + 1) r ⟨c, false⟩ rfl
        obtain ⟨l, hl, hll, hallq⟩ := u_atLeast hG p hys hlen hall
        have := hs l hl (fun q hq => ⟨(ucanon_rel r p q).2 (Or.inl (hallq q hq).1),
          (ih q).1 (hallq q hq).2⟩)
        omega

theorem u_truthS (p₀ p : UDom G) {s : XS} (hs : s ∈ G.label (tl p.1)) :
    (ucanon T G p₀).satS s p := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (u_truth hG p₀ c p).1 hs
  · simpa using (u_truth hG p₀ c p).2 hs

theorem ucanon_modelsPosTerm (hch : T.chains = []) (p₀ : UDom G) :
    (ucanon T G p₀).modelsPosTerm T := by
  refine ⟨?_, ?_, ?_, fun n hn => ucanon_trans hn, by simp [hch]⟩
  · intro ρ hρ hpos p htrig
    apply u_truthS hG p₀ p
    apply hG.rule _ (tl_active hG p) ρ hρ hpos
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [ucanon, XInterp.sat] using htrig _ ht
  · intro δ hδ p q hrel
    apply u_truthS hG p₀ p
    rcases (ucanon_rel _ p q).1 hrel with h | ⟨R, _, hRS, ht⟩
    · obtain ⟨y, hn, -⟩ := h.graph hG
      exact hG.domain _ (tl_active hG p) δ hδ y hn
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      obtain ⟨y, hn, -⟩ := (hb.mono hRS).graph hG
      exact hG.domain _ (tl_active hG p) δ hδ y hn
  · intro a ha p q hrel
    rw [ucanon_rel] at hrel ⊢
    exact hrel.mono (.step (.refl _) (Or.inl ha))

end Truth

/-- **SHIQ model existence.**  A finished clash-free SHIQ graph with pairwise
blocking has a model of the source TBox in which the root satisfies the
root label, and a positive named class holds at the root exactly when it is
in the root label.  (`hcomp` is the completeness half of the absorption
contract.) -/
theorem qmodel_of_final {O : XTBox} (hG : QFinal T G) (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satS s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : XS) ∈ G.label []) := by
  refine ⟨UDom G, ucanon T G (uroot G),
    hcomp _ _ (ucanon_modelsPosTerm hG hch _), uroot G, ?_, fun a => Iff.rfl⟩
  intro s hs
  exact u_truthS hG _ (uroot G) hs

end ContextCalculus.KoncludeHT
