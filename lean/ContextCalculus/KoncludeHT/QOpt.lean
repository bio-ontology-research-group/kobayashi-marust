import ContextCalculus.KoncludeHT.QTab
import ContextCalculus.KoncludeHT.QKTest

/-!
# Konclude's optimized SHIQ blocking (B1–B5) suffices for model construction

`isLabelConceptOptimizedBlocking` (Konclude, ported in `completion/u19.rs`)
accepts a blocker `w'` for a node `w` with predecessor `v` when

* B1: `L(w) ⊆ L(w')`;
* B2: every `∀S.C` (and every automaton `∀`) of `w'` that propagates over the
  edge `w → v` has its operand in `L(v)`;

and then either the *c-path* holds (`cBlocked`, returned early)

* B3c: for every `≤n S.C` of `w'` reached over the edge, `¬C ∈ L(v)`;
* B5: for every `≥n R.C` of `v` with `n > 1` and `w` an `R`-neighbour of `v`,
  `¬C ∈ L(w)`;

or the *a-path* holds

* B3a: for every `≤n S.C` of `w'` reached over the edge, `¬C ∈ L(v)` or `w'`
  has fewer than `n` `S`-successors with `C`;
* B4: for every `≥n S.C` / `∃S.C` of `w'`, the edge to `v` satisfies it, or
  `w'` has `n` `S`-successors with `C`.

`OFinal T G cb` is a finished clash-free SHIQ graph in which every directly
blocked node satisfies B1, B2 and, according to the flag `cb` (c-blocked),
the c-path or the a-path.  `otab` builds a SHIQ tableau from it: the domain
is the set of paths of an unravelling that jumps from an a-blocked node to a
copy of its blocker (with `v` as the copy's predecessor), while a c-blocked
node is *folded* onto a fixed path of its blocker (`dp`).  Every condition of
`QTab` is proved from B1–B5, so `opt_model` gives a model of the TBox
(`QTab.lean`).  Blockers need not be ancestors (anywhere blocking).
-/

namespace ContextCalculus.KoncludeHT



/-- `x ++ [k]` is directly blocked: a blocked child of an unblocked node. -/
def QGraph.DB (G : QGraph) (x : QNode) (k : Nat) : Prop :=
  ¬ G.blk x ∧ x ++ [k] ∈ G.nodes ∧ G.blk (x ++ [k])

/-- A finished, clash-free SHIQ graph with Konclude's optimized blocking. -/
structure OFinal (T : XTerm) (G : QGraph) (cb : QNode → Prop) : Prop where
  root : [] ∈ G.nodes
  tree : ∀ x k, x ++ [k] ∈ G.nodes → x ∈ G.nodes
  root_unb : ¬ G.blk []
  down : ∀ x k, G.blk x → G.blk (x ++ [k])
  rep_node : ∀ x k, G.DB x k → G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k]))
  rep_self : ∀ y, ¬ G.blk y → G.rep y = y
  cb_blk : ∀ y, cb y → G.blk y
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
        (∀ z ∈ ys, G.ChildNbr T.rias (G.rep (x ++ [k])) S z ∧ (⟨c, false⟩ : XS) ∈ G.label z) →
          ys.length < n
  /-- B4, a-path -/
  b4 : ∀ x k, G.DB x k → ¬ cb (x ++ [k]) → ∀ s ∈ G.label (G.rep (x ++ [k])), ∀ n S f,
    s.genPart = some (n, S, f) →
      (∃ r' ∈ G.erole (x ++ [k]), SubRole T.rias r'.inverse S ∧ f ∈ G.label x) ∨
      ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧
        ∀ z ∈ ys, G.ChildNbr T.rias (G.rep (x ++ [k])) S z ∧ f ∈ G.label z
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

/-! ## Paths: a-blocked children jump to their blocker, c-blocked children are not paths -/

inductive OPath (G : QGraph) (cb : QNode → Prop) : QPath → Prop
  | root : OPath G cb [([], [])]
  | step {e : QNode × QNode} {q : QPath} (k : Nat) : OPath G cb (e :: q) → e.1 ++ [k] ∈ G.nodes →
      ¬ cb (e.1 ++ [k]) → OPath G cb ((G.rep (e.1 ++ [k]), e.1 ++ [k]) :: e :: q)

def ODom (G : QGraph) (cb : QNode → Prop) : Type := {p : QPath // OPath G cb p}

/-- A generic injectivity argument: a list whose elements all have a
preimage under `ψ` satisfying `P` yields as many distinct `P`-elements. -/
theorem exists_preimage_list {α β : Type} (ψ : α → β) (P : α → Prop) :
    ∀ (l : List β), l.Nodup → (∀ q ∈ l, ∃ y, P y ∧ ψ y = q) →
      ∃ ys : List α, ys.Nodup ∧ ys.length = l.length ∧ ∀ y ∈ ys, P y ∧ ψ y ∈ l
  | [], _, _ => ⟨[], by simp, rfl, by simp⟩
  | q :: l, hl, h => by
      obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list ψ P l (List.nodup_cons.1 hl).2
        (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
      obtain ⟨y, hy, rfl⟩ := h q (by simp)
      refine ⟨y :: ys, List.nodup_cons.2 ⟨fun hm => (List.nodup_cons.1 hl).1 (hP y hm).2, hys⟩,
        by simp [hlen], ?_⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨hy, by simp⟩
      · exact ⟨(hP z hz).1, List.mem_cons_of_mem _ (hP z hz).2⟩

variable {T : XTerm} {G : QGraph} {cb : QNode → Prop}

namespace OPath

theorem ne_nil {p : QPath} (h : OPath G cb p) : p ≠ [] := by cases h <;> simp

theorem pred {e : QNode × QNode} {q : QPath} (h : OPath G cb (e :: q)) (hq : q ≠ []) :
    OPath G cb q ∧ ∃ k, e.2 = tl q ++ [k] ∧ e.1 = G.rep e.2 ∧ e.2 ∈ G.nodes ∧ ¬ cb e.2 := by
  cases h with
  | root => exact absurd rfl hq
  | step k hq' hy hcb => exact ⟨hq', k, by simp [tl], rfl, hy, hcb⟩

theorem step' {p : QPath} (hp : OPath G cb p) {k : Nat} (hy : tl p ++ [k] ∈ G.nodes)
    (hcb : ¬ cb (tl p ++ [k])) : OPath G cb ((G.rep (tl p ++ [k]), tl p ++ [k]) :: p) := by
  rcases p with _ | ⟨e, q⟩
  · exact absurd rfl hp.ne_nil
  · exact .step k hp hy hcb

end OPath

section Construction

variable (hG : OFinal T G cb)
include hG

theorem OFinal.unb_of_child {x : QNode} {k : Nat} (h : ¬ G.blk (x ++ [k])) : ¬ G.blk x :=
  fun hx => h (hG.down x k hx)

theorem OFinal.child {x : QNode} {k : Nat} (hx : ¬ G.blk x) (hy : x ++ [k] ∈ G.nodes) :
    G.label (x ++ [k]) ⊆ G.label (G.rep (x ++ [k])) ∧ G.rep (x ++ [k]) ∈ G.nodes ∧
      ¬ G.blk (G.rep (x ++ [k])) ∧ G.Active (x ++ [k]) := by
  refine ⟨?_, ?_, ?_, hy, Or.inr ⟨x, k, rfl, hx⟩⟩ <;> by_cases hb : G.blk (x ++ [k])
  · exact hG.sub x k ⟨hx, hy, hb⟩
  · rw [hG.rep_self _ hb]
  · exact (hG.rep_node x k ⟨hx, hy, hb⟩).1
  · rw [hG.rep_self _ hb]; exact hy
  · exact (hG.rep_node x k ⟨hx, hy, hb⟩).2
  · rw [hG.rep_self _ hb]; exact hb

theorem OPath.tl_spec {p : QPath} (h : OPath G cb p) : tl p ∈ G.nodes ∧ ¬ G.blk (tl p) := by
  induction h with
  | root => exact ⟨hG.root, hG.root_unb⟩
  | step k _ hy _ ih =>
      simp only [tl, List.headD_cons] at ih ⊢
      exact ⟨(hG.child ih.2 hy).2.1, (hG.child ih.2 hy).2.2.1⟩

theorem exists_opath : ∀ (n : Nat) (z : QNode), z.length = n → z ∈ G.nodes → ¬ G.blk z →
    ∃ p, OPath G cb p ∧ tl p = z := by
  intro n
  induction n with
  | zero =>
      intro z hz _ _
      rw [List.length_eq_zero_iff] at hz; subst hz
      exact ⟨_, .root, rfl⟩
  | succ n ih =>
      intro z hz hn hb
      rcases z.eq_nil_or_concat with h | ⟨a, k, rfl⟩
      · subst h; simp at hz
      · simp only [List.concat_eq_append] at hz hn hb
        simp at hz
        obtain ⟨p, hp, htl⟩ := ih a hz (hG.tree a k hn) (hG.unb_of_child hb)
        subst htl
        refine ⟨_, hp.step' (hy := hn) (fun hc => hb (hG.cb_blk _ hc)), ?_⟩
        simp only [tl, List.headD_cons, List.concat_eq_append]
        exact hG.rep_self _ hb

end Construction

/-- A fixed path for every unblocked node: the target of foldings. -/
noncomputable def dp (G : QGraph) (cb : QNode → Prop) (z : QNode) : ODom G cb := by
  classical
  exact if h : ∃ p : ODom G cb, tl p.1 = z then Classical.choose h else ⟨_, OPath.root⟩

theorem dp_tl (hG : OFinal T G cb) {z : QNode} (hz : z ∈ G.nodes) (hb : ¬ G.blk z) :
    tl (dp G cb z).1 = z := by
  obtain ⟨p, hp, htl⟩ := exists_opath hG _ z rfl hz hb
  have h : ∃ p : ODom G cb, tl p.1 = z := ⟨⟨p, hp⟩, htl⟩
  simp only [dp, dif_pos h]
  exact Classical.choose_spec h

/-- Child edges of the unravelling. -/
def OCE (H : List RIA) (G : QGraph) (cb : QNode → Prop) (p : ODom G cb) (r : Role) (q : ODom G cb) :
    Prop :=
  ∃ k, q.1 = (G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1 ∧
    ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r

/-- Folding edges: a c-blocked child of the last node goes to the fixed path
of its blocker. -/
def OFE (H : List RIA) (G : QGraph) (cb : QNode → Prop) (p : ODom G cb) (r : Role) (q : ODom G cb) :
    Prop :=
  ∃ k, tl p.1 ++ [k] ∈ G.nodes ∧ cb (tl p.1 ++ [k]) ∧ q = dp G cb (G.rep (tl p.1 ++ [k])) ∧
    ∃ r' ∈ G.erole (tl p.1 ++ [k]), SubRole H r' r

def OE (H : List RIA) (G : QGraph) (cb : QNode → Prop) (p : ODom G cb) (r : Role) (q : ODom G cb) :
    Prop :=
  OCE H G cb p r q ∨ OCE H G cb q r.inverse p ∨ OFE H G cb p r q ∨ OFE H G cb q r.inverse p

theorem OE.symm {H : List RIA} {p q : ODom G cb} {r : Role} (h : OE H G cb p r q) :
    OE H G cb q r.inverse p := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (by simpa using h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl h))

theorem OE.mono {H : List RIA} {p q : ODom G cb} {r s : Role} (hrs : SubRole H r s)
    (h : OE H G cb p r q) : OE H G cb p s q := by
  rcases h with ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩ | ⟨k, h0, hc, h1, r', h2, h3⟩ |
    ⟨k, h0, hc, h1, r', h2, h3⟩
  · exact Or.inl ⟨k, h1, r', h2, h3.trans hrs⟩
  · exact Or.inr (Or.inl ⟨k, h1, r', h2, h3.trans hrs.inverse⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, h0, hc, h1, r', h2, h3.trans hrs⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, h0, hc, h1, r', h2, h3.trans hrs.inverse⟩))

noncomputable def stepOf (p : ODom G cb) (y : QNode) : ODom G cb := by
  classical
  exact if h : OPath G cb ((G.rep y, y) :: p.1) then ⟨_, h⟩ else p

/-- The model element of a child `y` of the last node of `p`. -/
noncomputable def img (p : ODom G cb) (y : QNode) : ODom G cb := by
  classical
  exact if cb y then dp G cb (G.rep y) else stepOf p y

noncomputable def par (p : ODom G cb) : ODom G cb := by
  classical
  exact if h : OPath G cb p.1.tail then ⟨_, h⟩ else p

section Tab

variable (hG : OFinal T G cb)
include hG

theorem otl_unb (p : ODom G cb) : tl p.1 ∈ G.nodes ∧ ¬ G.blk (tl p.1) := p.2.tl_spec hG

theorem otl_active (p : ODom G cb) : G.Active (tl p.1) := ⟨(otl_unb hG p).1, Or.inl (otl_unb hG p).2⟩

theorem img_spec (p : ODom G cb) {r : Role} {y : QNode} (hy : G.ChildNbr T.rias (tl p.1) r y) :
    OE T.rias G cb p r (img p y) ∧ G.label y ⊆ G.label (tl (img p y).1) ∧ G.Active y ∧
      G.Nbr T.rias (tl p.1) r y ∧ (¬ cb y → (img p y).1 = (G.rep y, y) :: p.1) := by
  classical
  obtain ⟨hyn, k, rfl, r', hr', hsub⟩ := hy
  have hz := otl_unb hG p
  have hc := hG.child hz.2 hyn
  refine ⟨?_, ?_, hc.2.2.2, ⟨hz.1, hyn, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩, ?_⟩
  · by_cases hcb : cb (tl p.1 ++ [k])
    · have : img p (tl p.1 ++ [k]) = dp G cb (G.rep (tl p.1 ++ [k])) := by simp [img, hcb]
      rw [this]
      exact Or.inr (Or.inr (Or.inl ⟨k, hyn, hcb, rfl, r', hr', hsub⟩))
    · have hp := p.2.step' (hy := hyn) hcb
      have : img p (tl p.1 ++ [k]) = ⟨_, hp⟩ := by simp [img, hcb, stepOf, hp]
      rw [this]
      exact Or.inl ⟨k, rfl, r', hr', hsub⟩
  · by_cases hcb : cb (tl p.1 ++ [k])
    · have : img p (tl p.1 ++ [k]) = dp G cb (G.rep (tl p.1 ++ [k])) := by simp [img, hcb]
      rw [this, dp_tl hG hc.2.1 hc.2.2.1]
      exact hc.1
    · have hp := p.2.step' (hy := hyn) hcb
      have : img p (tl p.1 ++ [k]) = ⟨_, hp⟩ := by simp [img, hcb, stepOf, hp]
      rw [this]
      simpa [tl] using hc.1
  · intro hcb
    have hp := p.2.step' (hy := hyn) hcb
    simp [img, hcb, stepOf, hp]

/-- The four kinds of neighbours of a path. -/
theorem oe_cases {p q : ODom G cb} {r : Role} (h : OE T.rias G cb p r q) :
    (∃ y, G.ChildNbr T.rias (tl p.1) r y ∧ img p y = q) ∨
    (q = par p ∧ ∃ k, tl p.1 = tl q.1 ++ [k] ∧ G.Nbr T.rias (tl p.1) r (tl q.1) ∧
      ¬ G.blk (tl q.1 ++ [k]) ∧ p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1) ∨
    (q = par p ∧ ∃ k, p.1 = (G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1 ∧ G.DB (tl q.1) k ∧
      ¬ cb (tl q.1 ++ [k]) ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r) ∨
    (∃ k, G.DB (tl q.1) k ∧ cb (tl q.1 ++ [k]) ∧ tl p.1 = G.rep (tl q.1 ++ [k]) ∧
      ∃ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r) := by
  classical
  have hz := otl_unb hG p
  have hzq := otl_unb hG q
  rcases h with ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩ | ⟨k, h0, hc, h1, r', h2, h3⟩ |
    ⟨k, h0, hc, h1, r', h2, h3⟩
  · have hq : OPath G cb ((G.rep (tl p.1 ++ [k]), tl p.1 ++ [k]) :: p.1) := h1 ▸ q.2
    obtain ⟨-, k', he, -, hyn, hcb⟩ := hq.pred p.2.ne_nil
    have hy : G.ChildNbr T.rias (tl p.1) r (tl p.1 ++ [k]) := ⟨hyn, k, rfl, r', h2, h3⟩
    refine Or.inl ⟨_, hy, ?_⟩
    apply Subtype.ext
    rw [(img_spec hG p hy).2.2.2.2 hcb, h1]
  · have hp : OPath G cb ((G.rep (tl q.1 ++ [k]), tl q.1 ++ [k]) :: q.1) := h1 ▸ p.2
    obtain ⟨-, k', he, -, hyn, hcb⟩ := hp.pred q.2.ne_nil
    have hpar : q = par p := by
      apply Subtype.ext
      simp [par, h1, q.2]
    have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    have h3' : SubRole T.rias r'.inverse r := by simpa using h3.inverse
    by_cases hb : G.blk (tl q.1 ++ [k])
    · exact Or.inr (Or.inr (Or.inl ⟨hpar, k, h1, ⟨hzq.2, hyn, hb⟩, hcb, r', h2, h3'⟩))
    · rw [hG.rep_self _ hb] at htl
      refine Or.inr (Or.inl ⟨hpar, k, htl, ⟨hz.1, hzq.1, Or.inr ⟨k, htl, r', ?_, h3'⟩⟩, hb, h1⟩)
      rw [htl]; exact h2
  · have hy : G.ChildNbr T.rias (tl p.1) r (tl p.1 ++ [k]) := ⟨h0, k, rfl, r', h2, h3⟩
    refine Or.inl ⟨_, hy, ?_⟩
    rw [h1]; simp [img, hc]
  · have hb := hG.cb_blk _ hc
    have hdb : G.DB (tl q.1) k := ⟨hzq.2, h0, hb⟩
    have hrn := hG.rep_node _ _ hdb
    refine Or.inr (Or.inr (Or.inr ⟨k, hdb, hc, ?_, r', h2, by simpa using h3.inverse⟩))
    rw [h1, dp_tl hG hrn.1 hrn.2]

theorem o_all (p : ODom G cb) {s f : XS} {S : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) (q : ODom G cb) (h : OE T.rias G cb p S q) :
    f ∈ G.label (tl q.1) := by
  rcases oe_cases hG h with ⟨y, hy, rfl⟩ | ⟨rfl, k, -, hn, -⟩ | ⟨-, k, h1, hdb, -, r', h2, h3⟩ |
    ⟨k, hdb, -, htl, r', h2, h3⟩
  · have := img_spec hG p hy
    exact this.2.1 (hG.all _ (otl_active hG p) s hs S f hf y this.2.2.2.1)
  · exact hG.all _ (otl_active hG p) s hs S f hf _ hn
  · have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    rw [htl] at hs
    exact (hG.b2 _ _ hdb s hs S f hf r' h2).1 h3
  · rw [htl] at hs
    exact (hG.b2 _ _ hdb s hs S f hf r' h2).1 h3

theorem o_allTrans (p : ODom G cb) {s f : XS} {S : Role} (hs : s ∈ G.label (tl p.1))
    (hf : s.allFiller = some (S, f)) {R : Role} (htr : R.name ∈ T.trans) (hRS : SubRole T.rias R S)
    (q : ODom G cb) (h : OE T.rias G cb p R q) : s.retarget R ∈ G.label (tl q.1) := by
  rcases oe_cases hG h with ⟨y, hy, rfl⟩ | ⟨rfl, k, -, hn, -⟩ | ⟨-, k, h1, hdb, -, r', h2, h3⟩ |
    ⟨k, hdb, -, htl, r', h2, h3⟩
  · have := img_spec hG p hy
    exact this.2.1 (hG.allTrans _ (otl_active hG p) s hs S f hf R htr hRS y this.2.2.2.1)
  · exact hG.allTrans _ (otl_active hG p) s hs S f hf R htr hRS _ hn
  · have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    rw [htl] at hs
    exact (hG.b2 _ _ hdb s hs S f hf r' h2).2 R htr h3 hRS
  · rw [htl] at hs
    exact (hG.b2 _ _ hdb s hs S f hf r' h2).2 R htr h3 hRS

theorem o_domain (p : ODom G cb) {δ : XDomainRule} (hδ : δ ∈ T.domains) (q : ODom G cb)
    (h : OE T.rias G cb p δ.role q) : δ.cons ∈ G.label (tl p.1) := by
  rcases oe_cases hG h with ⟨y, hy, rfl⟩ | ⟨rfl, k, -, hn, -⟩ | ⟨-, k, h1, hdb, -, r', h2, h3⟩ |
    ⟨k, hdb, -, htl, r', h2, h3⟩
  · exact hG.domain _ (otl_active hG p) δ hδ y (img_spec hG p hy).2.2.2.1
  · exact hG.domain _ (otl_active hG p) δ hδ _ hn
  · have htl : tl p.1 = G.rep (tl q.1 ++ [k]) := by rw [h1]; simp [tl]
    rw [htl]
    have hc := hG.child hdb.1 hdb.2.1
    exact hG.sub _ _ hdb (hG.domain _ hc.2.2.2 δ hδ (tl q.1)
      ⟨hdb.2.1, (otl_unb hG q).1, Or.inr ⟨k, rfl, r', h2, h3⟩⟩)
  · rw [htl]
    have hc := hG.child hdb.1 hdb.2.1
    exact hG.sub _ _ hdb (hG.domain _ hc.2.2.2 δ hδ (tl q.1)
      ⟨hdb.2.1, (otl_unb hG q).1, Or.inr ⟨k, rfl, r', h2, h3⟩⟩)

/-- A graph neighbour that is not the parent is a child. -/
theorem nbr_child_or_parent {x y : QNode} {r : Role} (h : G.Nbr T.rias x r y) :
    G.ChildNbr T.rias x r y ∨ ∃ k, x = y ++ [k] ∧ ∃ r' ∈ G.erole x, SubRole T.rias r'.inverse r := by
  rcases h with ⟨_, hy, ⟨k, h1, r', h2, h3⟩ | h⟩
  · exact Or.inl ⟨hy, k, h1, r', h2, h3⟩
  · exact Or.inr h

/-- The parent of the last node as a witness: through the parent path, or
(for a copy) through B4. -/
theorem o_parent (p : ODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) {k : Nat} {y : QNode} (hk : tl p.1 = y ++ [k])
    {r' : Role} (hr' : r' ∈ G.erole (tl p.1)) (hsub : SubRole T.rias r'.inverse r)
    (hfy : f ∈ G.label y) :
    (OE T.rias G cb p r (par p) ∧ f ∈ G.label (tl (par p).1) ∧ (par p).1.length + 1 = p.1.length) ∨
    ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧ ∀ z ∈ ys, G.ChildNbr T.rias (tl p.1) r z ∧ f ∈ G.label z := by
  classical
  rcases p with ⟨_ | ⟨e, q₁⟩, hp⟩
  · exact absurd rfl hp.ne_nil
  have hq₁ : q₁ ≠ [] := by
    rintro rfl
    cases hp with
    | root => simp [tl] at hk
  obtain ⟨hq, k', he2, he1, hyn, hcb⟩ := hp.pred hq₁
  have hpar : par ⟨e :: q₁, hp⟩ = ⟨q₁, hq⟩ := by
    apply Subtype.ext; simp [par, hq]
  rw [hpar]
  have hz : tl (e :: q₁) = e.1 := by simp [tl]
  have hlen : q₁.length + 1 = (e :: q₁).length := by simp
  by_cases hb : G.blk e.2
  · have hdb : G.DB (tl q₁) k' := ⟨(hq.tl_spec hG).2, he2 ▸ hyn, he2 ▸ hb⟩
    have hs' : s ∈ G.label (G.rep (tl q₁ ++ [k'])) := by rw [← he2, ← he1, ← hz]; exact hs
    rcases hG.b4 _ _ hdb (he2 ▸ hcb) s hs' n r f hg with ⟨r'', h1, h2, h3⟩ | ⟨ys, h1, h2, h3⟩
    · refine Or.inl ⟨Or.inr (Or.inl ⟨k', ?_, r'', h1, by simpa using h2.inverse⟩), h3, hlen⟩
      show e :: q₁ = _
      rw [← he2, ← he1]
    · refine Or.inr ⟨ys, h1, h2, fun z hz' => ?_⟩
      rw [hz, he1, he2]
      exact h3 z hz'
  · have hze : e.1 = e.2 := by rw [he1, hG.rep_self _ hb]
    have hyq : tl q₁ = y := by
      rw [hz, hze, he2] at hk
      exact (List.append_inj' hk rfl).1
    refine Or.inl ⟨Or.inr (Or.inl ⟨k', ?_, r', ?_, by simpa using hsub.inverse⟩), hyq ▸ hfy, hlen⟩
    · show e :: q₁ = _
      rw [← he2, ← he1]
    · rw [← he2, ← hze, ← hz]; exact hr'

/-- B5 keeps c-blocked children out of `≥ n` witnesses for `n ≥ 2`. -/
theorem o_not_cb (p : ODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) (hn : 2 ≤ n) {y : QNode} (hy : G.ChildNbr T.rias (tl p.1) r y)
    (hfy : f ∈ G.label y) : ¬ cb y := by
  intro hc
  obtain ⟨hyn, k, rfl, r', h2, h3⟩ := hy
  have hz := otl_unb hG p
  have hdb : G.DB (tl p.1) k := ⟨hz.2, hyn, hG.cb_blk _ hc⟩
  have hfl := hG.b5 _ _ hdb hc s hs n r f hg hn ⟨hz.1, hyn, Or.inl ⟨k, rfl, r', h2, h3⟩⟩
  have hcl := (hG.clash _ (hG.child hz.2 hyn).2.2.2).1 f.c
  rcases f with ⟨c, b⟩
  cases b
  · exact hcl ⟨hfy, hfl⟩
  · exact hcl ⟨hfl, hfy⟩

theorem o_children (p : ODom G cb) {f : XS} {r : Role} (cs : List QNode) (hcs : cs.Nodup)
    (hc : ∀ y ∈ cs, G.ChildNbr T.rias (tl p.1) r y ∧ ¬ cb y ∧ f ∈ G.label y) :
    ∃ l : List (ODom G cb), l.Nodup ∧ l.length = cs.length ∧
      ∀ q ∈ l, OE T.rias G cb p r q ∧ f ∈ G.label (tl q.1) ∧ q.1.length = p.1.length + 1 := by
  refine ⟨cs.map (img p), ?_, by simp, ?_⟩
  · apply List.Nodup.map_on _ hcs
    intro a ha b hb hab
    have ea := (img_spec hG p (hc a ha).1).2.2.2.2 (hc a ha).2.1
    have eb := (img_spec hG p (hc b hb).1).2.2.2.2 (hc b hb).2.1
    have := congrArg Subtype.val hab
    rw [ea, eb] at this
    simp at this; exact this.2
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    have sp := img_spec hG p (hc y hy).1
    exact ⟨sp.1, sp.2.1 (hc y hy).2.2, by rw [sp.2.2.2.2 (hc y hy).2.1]; simp⟩

theorem o_one (p : ODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hg : s.genPart = some (n, r, f)) (hn : 1 ≤ n) {y : QNode} (hy : G.Nbr T.rias (tl p.1) r y)
    (hfy : f ∈ G.label y) : ∃ q, OE T.rias G cb p r q ∧ f ∈ G.label (tl q.1) := by
  rcases nbr_child_or_parent hG hy with hc | ⟨k, hk, r', hr', hsub⟩
  · exact ⟨_, (img_spec hG p hc).1, (img_spec hG p hc).2.1 hfy⟩
  · rcases o_parent hG p hs hg hk hr' hsub hfy with ⟨h1, h2, -⟩ | ⟨ys, -, hlen, hys⟩
    · exact ⟨_, h1, h2⟩
    · obtain ⟨z, hz⟩ : ∃ z, z ∈ ys := List.exists_mem_of_length_pos (by omega)
      exact ⟨_, (img_spec hG p (hys z hz).1).1, (img_spec hG p (hys z hz).1).2.1 (hys z hz).2⟩

theorem o_atLeast (p : ODom G cb) {s f : XS} {n : Nat} {r : Role} (hs : s ∈ G.label (tl p.1))
    (hp : s.atLeastPart = some (n, r, f)) :
    ∃ l : List (ODom G cb), l.Nodup ∧ l.length = n ∧ ∀ q ∈ l, OE T.rias G cb p r q ∧ f ∈ G.label (tl q.1) := by
  classical
  have hg := XS.genPart_atLeast hp
  have hz := otl_unb hG p
  obtain ⟨ys, hys, hlen, hall⟩ := hG.atLeast _ hz.1 hz.2 s hs n r f hp
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases n with _ | _ | n
    · exact ⟨[], by simp, rfl, by simp⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∈ ys := List.exists_mem_of_length_pos (by omega)
      obtain ⟨q, hq, hfq⟩ := o_one hG p hs hg le_rfl (hall y hy).1 (hall y hy).2
      exact ⟨[q], by simp, rfl, by simpa using ⟨hq, hfq⟩⟩
    · omega
  · let u := (tl p.1).dropLast
    have hchild : ∀ y ∈ ys, y ≠ u → G.ChildNbr T.rias (tl p.1) r y ∧ ¬ cb y ∧ f ∈ G.label y := by
      intro y hy hne
      rcases nbr_child_or_parent hG (hall y hy).1 with hc | ⟨k, hk, -⟩
      · exact ⟨hc, o_not_cb hG p hs hg hn hc (hall y hy).2, (hall y hy).2⟩
      · exact absurd (show y = u by simp only [u, hk, List.dropLast_concat]) hne
    by_cases hu : u ∈ ys
    · have hcs : ∀ y ∈ ys.erase u, G.ChildNbr T.rias (tl p.1) r y ∧ ¬ cb y ∧ f ∈ G.label y := by
        intro y hy
        rw [hys.mem_erase_iff] at hy
        exact hchild y hy.2 hy.1
      have hel : (ys.erase u).length = n - 1 := by rw [List.length_erase_of_mem hu, hlen]
      rcases nbr_child_or_parent hG (hall u hu).1 with hc | ⟨k, hk, r', hr', hsub⟩
      · -- `u` cannot be a child of the last node
        exfalso
        obtain ⟨-, k, hk, -⟩ := hc
        have := congrArg List.length hk; simp [u] at this
      · rcases o_parent hG p hs hg hk hr' hsub (hall u hu).2 with ⟨h1, h2, h3⟩ | ⟨ys', h1, h2, h3⟩
        · obtain ⟨l, hl, hll, hq⟩ := o_children hG p (ys.erase u) (hys.erase u) hcs
          refine ⟨par p :: l, ?_, by simp [hll, hel]; omega, ?_⟩
          · refine List.nodup_cons.2 ⟨fun hm => ?_, hl⟩
            have := (hq _ hm).2.2; omega
          · intro q hq'
            rcases List.mem_cons.1 hq' with rfl | hq'
            · exact ⟨h1, h2⟩
            · exact ⟨(hq q hq').1, (hq q hq').2.1⟩
        · obtain ⟨l, hl, hll, hq⟩ := o_children hG p ys' h1 (fun y hy =>
            ⟨(h3 y hy).1, o_not_cb hG p hs hg hn (h3 y hy).1 (h3 y hy).2, (h3 y hy).2⟩)
          exact ⟨l, hl, hll.trans h2, fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩⟩
    · obtain ⟨l, hl, hll, hq⟩ := o_children hG p ys hys (fun y hy =>
        hchild y hy (fun h => hu (h ▸ hy)))
      exact ⟨l, hl, hll.trans hlen, fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩⟩

theorem o_atMost (p : ODom G cb) {s : XS} {n : Nat} {r : Role} {c : XC} (hs : s ∈ G.label (tl p.1))
    (hp : s.atMostPart = some (n, r, c)) (l : List (ODom G cb)) (hl : l.Nodup)
    (hall : ∀ q ∈ l, OE T.rias G cb p r q ∧ (⟨c, true⟩ : XS) ∉ G.label (tl q.1)) :
    l.length ≤ n := by
  classical
  have hz := otl_unb hG p
  obtain ⟨-, hch, hbound⟩ := hG.atMost _ hz.1 hz.2 s hs n r c hp
  -- every model neighbour without `¬C` comes from a graph neighbour with `C`
  have cpos : ∀ y, G.Nbr T.rias (tl p.1) r y → ∀ L : Finset XS, G.label y ⊆ L →
      (⟨c, true⟩ : XS) ∉ L → (⟨c, false⟩ : XS) ∈ G.label y := by
    intro y hy L hL hn
    rcases hch y hy with h | h
    · exact h
    · exact absurd (hL h) hn
  -- fold-ins never count (B3c)
  have nofold : ∀ q ∈ l, ∀ k, G.DB (tl q.1) k → cb (tl q.1 ++ [k]) → tl p.1 = G.rep (tl q.1 ++ [k]) →
      ∀ r' ∈ G.erole (tl q.1 ++ [k]), SubRole T.rias r'.inverse r → False := by
    intro q hq k hdb hc htl r' h2 h3
    have hs' := hs; rw [htl] at hs'
    exact (hall q hq).2 (hG.b3c _ _ hdb hc s hs' n r c hp r' h2 h3)
  -- child images
  have childimg : ∀ q ∈ l, ∀ y, G.ChildNbr T.rias (tl p.1) r y → img p y = q →
      G.ChildNbr T.rias (tl p.1) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y := by
    intro q hq y hy he
    have sp := img_spec hG p hy
    exact ⟨hy, cpos y sp.2.2.2.1 _ sp.2.1 (he ▸ (hall q hq).2)⟩
  rcases p with ⟨_ | ⟨e, q₁⟩, hpp⟩
  · exact absurd rfl hpp.ne_nil
  by_cases hcopy : q₁ ≠ [] ∧ G.blk e.2
  · -- the last node is a copy of a blocker
    obtain ⟨hq₁, hb⟩ := hcopy
    obtain ⟨hq, k', he2, he1, hyn, hcb⟩ := hpp.pred hq₁
    have hpar : par ⟨e :: q₁, hpp⟩ = ⟨q₁, hq⟩ := by apply Subtype.ext; simp [par, hq]
    have hdb : G.DB (tl q₁) k' := ⟨(hq.tl_spec hG).2, he2 ▸ hyn, he2 ▸ hb⟩
    have hrest : ∀ q ∈ l, q ≠ ⟨q₁, hq⟩ → ∃ y, (G.ChildNbr T.rias (tl (e :: q₁)) r y ∧
        (⟨c, false⟩ : XS) ∈ G.label y) ∧ img ⟨e :: q₁, hpp⟩ y = q := by
      intro q hq hne
      rcases oe_cases hG (hall q hq).1 with ⟨y, hy, he⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
        ⟨k, hdb', hc, htl, r', h2, h3⟩
      · exact ⟨y, childimg q hq y hy he, he⟩
      · exact absurd (h1.trans hpar) hne
      · exact absurd (h1.trans hpar) hne
      · exact (nofold q hq k hdb' hc htl r' h2 h3).elim
    by_cases hm : (⟨q₁, hq⟩ : ODom G cb) ∈ l
    · rcases oe_cases hG (hall _ hm).1 with ⟨y, hy, he⟩ | ⟨-, k, -, -, hub, hpe⟩ |
        ⟨-, k, h1, -, -, r', h2, h3⟩ | ⟨k, hdb', hc, htl, r', h2, h3⟩
      · -- the parent path is also a child image: everything is a child image
        obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list (img ⟨e :: q₁, hpp⟩)
          (fun y => G.ChildNbr T.rias (tl (e :: q₁)) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) l hl
          (fun q hql => by
            by_cases hne : q = ⟨q₁, hq⟩
            · subst hne; exact ⟨y, childimg _ hm y hy he, he⟩
            · exact hrest q hql hne)
        rw [← hlen]
        exact hbound ys hys (fun y hy => ⟨(img_spec hG _ (hP y hy).1.1).2.2.2.1, (hP y hy).1.2⟩)
      · exfalso
        have := congrArg (fun l => (l.headD ([], [])).2) hpe
        simp only [List.headD_cons] at this
        exact hub (this ▸ hb)
      · -- the copy edge: B3a
        have hs' : s ∈ G.label (G.rep (tl q₁ ++ [k'])) := by
          have hze : tl (e :: q₁) = e.1 := by simp [tl]
          rw [← he2, ← he1, ← hze]; exact hs
        have hkk : k = k' := by
          have := congrArg (fun l => (l.headD ([], [])).2) h1
          simp only [List.headD_cons] at this
          rw [he2] at this
          have h2' := (List.append_inj' this rfl).2
          simp at h2'; exact h2'.symm
        subst hkk
        rcases hG.b3a _ _ hdb (he2 ▸ hcb) s hs' n r c hp r' h2 h3 with hneg | hlt
        · exact absurd hneg (hall _ hm).2
        · obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list (img ⟨e :: q₁, hpp⟩)
            (fun y => G.ChildNbr T.rias (tl (e :: q₁)) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y)
            (l.erase ⟨q₁, hq⟩) (hl.erase _)
            (fun q hq' => by
              rw [hl.mem_erase_iff] at hq'
              exact hrest q hq'.2 hq'.1)
          have hze : tl (e :: q₁) = G.rep (tl q₁ ++ [k]) := by simp [tl, he1, he2]
          have := hlt ys hys (fun y hy => by rw [← hze]; exact (hP y hy).1)
          have hpl : (l.erase ⟨q₁, hq⟩).length + 1 = l.length := List.length_erase_add_one hm
          omega
      · exact (nofold _ hm k hdb' hc htl r' h2 h3).elim
    · obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list (img ⟨e :: q₁, hpp⟩)
        (fun y => G.ChildNbr T.rias (tl (e :: q₁)) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) l hl
        (fun q hq => hrest q hq (fun h => hm (h ▸ hq)))
      rw [← hlen]
      exact hbound ys hys (fun y hy => ⟨(img_spec hG _ (hP y hy).1.1).2.2.2.1, (hP y hy).1.2⟩)
  · -- the root, or reached through an unblocked child: neighbours are graph neighbours
    let pp : ODom G cb := ⟨e :: q₁, hpp⟩
    let ψ : QNode → ODom G cb := fun y => if (∃ k, y = tl pp.1 ++ [k]) then img pp y else par pp
    obtain ⟨ys, hys, hlen, hP⟩ := exists_preimage_list ψ
      (fun y => G.Nbr T.rias (tl pp.1) r y ∧ (⟨c, false⟩ : XS) ∈ G.label y) l hl
      (fun q hq => by
        rcases oe_cases hG (hall q hq).1 with ⟨y, hy, he⟩ | ⟨h1, k, hk, hn⟩ |
          ⟨-, k, h1, hdb', -, -⟩ | ⟨k, hdb', hc, htl, r', h2, h3⟩
        · have hP1 := (img_spec hG pp hy).2.2.2.1
          have hP2 := (childimg q hq y hy he).2
          obtain ⟨-, k, hk, -⟩ := hy
          refine ⟨y, ⟨hP1, hP2⟩, ?_⟩
          have hif : ∃ k', y = tl pp.1 ++ [k'] := ⟨k, hk⟩
          simp only [ψ, if_pos hif]; exact he
        · refine ⟨tl q.1, ⟨hn.1, cpos _ hn.1 _ (subset_refl _) (hall q hq).2⟩, ?_⟩
          have : ¬ ∃ k', tl q.1 = tl pp.1 ++ [k'] := by
            rintro ⟨k', hk'⟩; rw [hk] at hk'; have := congrArg List.length hk'; simp at this
          simp only [ψ, if_neg this]; exact h1.symm
        · exfalso
          apply hcopy
          have h1' : e :: q₁ = _ := h1
          simp only [List.cons.injEq] at h1'
          refine ⟨by rw [h1'.2]; exact q.2.ne_nil, by rw [h1'.1]; exact hdb'.2.2⟩
        · exact (nofold q hq k hdb' hc htl r' h2 h3).elim)
    rw [← hlen]
    exact hbound ys hys (fun y hy => (hP y hy).1)

/-- **The tableau of an optimized-blocked graph.** -/
noncomputable def otab : QTab T (ODom G cb) where
  L p := G.label (tl p.1)
  E := OE T.rias G cb
  symm _ _ _ h := h.symm
  mono _ _ _ _ hrs h := h.mono hrs
  ind _ := ⟨_, OPath.root⟩
  noW p s hs := by
    have := hG.shiq _ (otl_active hG p) s hs
    rcases s with ⟨c, b⟩
    cases c <;> simp_all [XS.Shiq, XS.NoW]
  nomPos p i h := absurd (hG.shiq _ (otl_active hG p) _ h) id
  nomNeg p i h := absurd (hG.shiq _ (otl_active hG p) _ h) id
  selfPos p r h := absurd (hG.shiq _ (otl_active hG p) _ h) id
  selfNeg p r h := absurd (hG.shiq _ (otl_active hG p) _ h) id
  clash p := hG.clash _ (otl_active hG p)
  not p := hG.not _ (otl_active hG p)
  and p := hG.and _ (otl_active hG p)
  or p := hG.or _ (otl_active hG p)
  rule p := hG.rule _ (otl_active hG p)
  domain p δ hδ q h := o_domain hG p hδ q h
  all p s hs S f hf q h := o_all hG p hs hf q h
  allTrans p s hs S f hf R htr hRS q h := o_allTrans hG p hs hf htr hRS q h
  ex p s hs r f hf := by
    obtain ⟨y, hy, hfy⟩ := hG.ex _ (otl_unb hG p).1 (otl_unb hG p).2 s hs r f hf
    exact o_one hG p hs (XS.genPart_ex hf) le_rfl hy hfy
  atLeast p s hs n r f hf := o_atLeast hG p hs hf
  atMost p s hs n r c hp :=
    ⟨(hG.atMost _ (otl_unb hG p).1 (otl_unb hG p).2 s hs n r c hp).1,
      fun l hl hall => o_atMost hG p hs hp l hl hall⟩

end Tab

/-- **Model existence under Konclude's optimized blocking.**  A finished
clash-free SHIQ graph in which every directly blocked node meets B1, B2 and
the c-path (B3c, B5) or the a-path (B3a, B4) of
`isLabelConceptOptimizedBlocking` has a model of the TBox in which the root
satisfies its label, with the root's named classes exactly those in its
label. -/
theorem opt_model {O : XTBox} (hG : OFinal T G cb) (hch : T.chains = [])
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) :
    ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satS s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : XS) ∈ G.label []) := by
  obtain ⟨I, hI, hx, hat⟩ := qtab_model (otab hG) hch hcomp ⟨_, OPath.root⟩
  exact ⟨_, I, hI, _, hx, hat⟩

/-! ## Pairwise blocking passes Konclude's test

On a finished graph, every pairwise-blocked node passes the a-path of
Konclude's optimized blocking test: `QFinal` graphs are `OFinal` graphs with
no c-blocked node.  So the optimized test accepts at least the pairs that
pairwise blocking accepts, on finished graphs. -/

theorem pw_apath {G : QGraph} (hG : QSat T G) {x : QNode} {k : Nat} (h : G.DB x k)
    (hpw : G.label (G.rep (x ++ [k])) = G.label (x ++ [k]) ∧
      G.label (G.rep (x ++ [k])).dropLast = G.label x ∧
      G.erole (G.rep (x ++ [k])) = G.erole (x ++ [k])) :
    KB1 G x k (G.rep (x ++ [k])) ∧ KB2 T G x k (G.rep (x ++ [k])) ∧
      KAPath T G x k (G.rep (x ++ [k])) := by
  have upar : ∃ u j, G.rep (x ++ [k]) = u ++ [j] ∧ G.label u = G.label x ∧
      G.erole (G.rep (x ++ [k])) = G.erole (x ++ [k]) ∧ G.label (G.rep (x ++ [k])) = G.label (x ++ [k]) ∧
      G.rep (x ++ [k]) ∈ G.nodes ∧ ¬ G.blk (G.rep (x ++ [k])) := by
    obtain ⟨hx, hy, hb⟩ := h
    obtain ⟨hn, hub, hne⟩ := hG.rep_node x k hx hy
    obtain ⟨h1, h2, h3⟩ := hpw
    refine ⟨(G.rep (x ++ [k])).dropLast, (G.rep (x ++ [k])).getLast hne,
      (List.dropLast_append_getLast hne).symm, h2, h3, h1, hn, hub⟩
  have wact : ∀ w, w ∈ G.nodes → ¬ G.blk w → G.Active w := fun w h1 h2 => ⟨h1, Or.inl h2⟩
  refine ⟨by unfold KB1; rw [upar.choose_spec.choose_spec.2.2.2.1], ?_, ?_, ?_⟩
  · intro s hs S f hf r' hr'
    obtain ⟨u, j, hw, hlu, her, -, hn, hub⟩ := upar
    have hu : u ∈ G.nodes := hG.tree u j (hw ▸ hn)
    have hr'' : r' ∈ G.erole (G.rep (x ++ [k])) := her ▸ hr'
    refine ⟨fun hsub => ?_, fun R htr h1 h2 => ?_⟩
    · rw [← hlu]
      exact hG.all _ (wact _ hn hub) s hs S f hf u ⟨hn, hu, Or.inr ⟨j, hw, r', hr'', hsub⟩⟩
    · rw [← hlu]
      exact hG.allTrans _ (wact _ hn hub) s hs S f hf R htr h2 u ⟨hn, hu, Or.inr ⟨j, hw, r', hr'', h1⟩⟩
  · intro s hs n S c hp r' hr' hsub
    obtain ⟨u, j, hw, hlu, her, -, hn, hub⟩ := upar
    have hu : u ∈ G.nodes := hG.tree u j (hw ▸ hn)
    have hnb : G.Nbr T.rias (G.rep (x ++ [k])) S u := ⟨hn, hu, Or.inr ⟨j, hw, r', her ▸ hr', hsub⟩⟩
    obtain ⟨-, hch, hbound⟩ := hG.atMost _ hn hub s hs n S c hp
    rcases hch u hnb with hc | hc
    · right
      intro ys hys hall
      have hnot : u ∉ ys := by
        intro hm
        obtain ⟨-, k', hk', -⟩ := (hall u hm).1
        have := congrArg List.length hk'; rw [hw] at this; simp at this
      have := hbound (u :: ys) (List.nodup_cons.2 ⟨hnot, hys⟩) (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨hnb, hc⟩
        · obtain ⟨⟨hzn, k', hk', r'', h1, h2⟩, hzc⟩ := hall z hz
          exact ⟨⟨hn, hzn, Or.inl ⟨k', hk', r'', h1, h2⟩⟩, hzc⟩)
      simp at this; omega
    · left; rw [← hlu]; exact hc
  · intro s hs n S f hg
    obtain ⟨u, j, hw, hlu, her, -, hn, hub⟩ := upar
    -- the witnesses of the blocker
    obtain ⟨ys, hys, hlen, hall⟩ : ∃ ys : List QNode, ys.Nodup ∧ ys.length = n ∧
        ∀ z ∈ ys, G.Nbr T.rias (G.rep (x ++ [k])) S z ∧ f ∈ G.label z := by
      unfold XS.genPart at hg
      split at hg
      · rename_i r₀ f₀ he
        cases hg
        obtain ⟨z, hz, hfz⟩ := hG.ex _ hn hub s hs S f he
        exact ⟨[z], by simp, rfl, by simpa using ⟨hz, hfz⟩⟩
      · exact hG.atLeast _ hn hub s hs n S f hg
    by_cases hu : u ∈ ys
    · left
      obtain ⟨⟨-, -, h1 | ⟨j', hj', r'', h2, h3⟩⟩, hfu⟩ := hall u hu
      · exfalso
        obtain ⟨k', hk', -⟩ := h1
        have := congrArg List.length hk'; rw [hw] at this; simp at this
      · exact ⟨r'', her ▸ h2, h3, hlu ▸ hfu⟩
    · right
      refine ⟨ys, hys, hlen, fun z hz => ?_⟩
      obtain ⟨⟨-, hzn, h1 | ⟨j', hj', r'', h2, h3⟩⟩, hfz⟩ := hall z hz
      · obtain ⟨k', hk', r'', h2, h3⟩ := h1
        exact ⟨⟨hzn, k', hk', r'', h2, h3⟩, hfz⟩
      · exfalso; apply hu
        have : z = u := by
          rw [hw] at hj'; exact ((List.append_inj' hj' rfl).1).symm
        exact this ▸ hz

/-- Build an `OFinal` graph from a saturated graph whose directly blocked
nodes pass B1, B2 and the path selected by `cb`. -/
theorem OFinal.of_qsat {G : QGraph} {cb : QNode → Prop} (hG : QSat T G) (hcb : ∀ y, cb y → G.blk y)
    (ht : ∀ x k, G.DB x k → KB1 G x k (G.rep (x ++ [k])) ∧ KB2 T G x k (G.rep (x ++ [k])) ∧
      (cb (x ++ [k]) → KCPath T G x k (G.rep (x ++ [k]))) ∧
      (¬ cb (x ++ [k]) → KAPath T G x k (G.rep (x ++ [k])))) : OFinal T G cb :=
  ⟨hG.root, hG.tree, hG.root_unb, hG.down,
    fun x k h => ⟨(hG.rep_node x k h.1 h.2.1).1, (hG.rep_node x k h.1 h.2.1).2.1⟩, hG.rep_self, hcb,
    fun x k h => (ht x k h).1, fun x k h => (ht x k h).2.1,
    fun x k h hc => ((ht x k h).2.2.1 hc).1, fun x k h hc => ((ht x k h).2.2.1 hc).2,
    fun x k h hc => ((ht x k h).2.2.2 hc).1, fun x k h hc => ((ht x k h).2.2.2 hc).2,
    hG.shiq, hG.clash, hG.not, hG.and, hG.or, hG.rule, hG.domain, hG.all, hG.allTrans, hG.ex,
    hG.atLeast, hG.atMost⟩

/-- On a finished graph every pairwise-blocked node passes the a-path of
Konclude's test: `QFinal` graphs are `OFinal` graphs with no c-blocked node. -/
theorem QFinal.toOFinal {G : QGraph} (hG : QFinal T G) : OFinal T G (fun _ => False) :=
  OFinal.of_qsat hG.toQSat (fun _ h => h.elim) fun x k h =>
    have := pw_apath hG.toQSat h (hG.pairwise x k h.1 h.2.1 h.2.2)
    ⟨this.1, this.2.1, fun h => h.elim, fun _ => this.2.2⟩

end ContextCalculus.KoncludeHT
