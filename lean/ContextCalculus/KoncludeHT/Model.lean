import ContextCalculus.KoncludeHT.Soundness

/-!
# Model construction from complete clash-free graphs

A complete (no rule applicable), clash-free graph that satisfies the
structural invariant has a model: the *folded* canonical interpretation.

* The domain is the set of unblocked nodes.
* An edge from an unblocked node `x` to a child `y` is redirected to a
  blocker `rep y` of `y` when `y` is blocked.
* A positive named class holds exactly at the nodes whose label contains it.

This is the direction that justifies every *negative* published answer of
the bridge: a satisfiable class, a non-subsumption read off a label
(`bridge_model_refutes_candidate`), and a consistent ontology.

The construction is generic in the blocking status (`FoldSpec`): a blocked
child `y` of an unblocked node `x` needs an unblocked blocker `w` with
`L(y) ⊆ L(w)` whose universal descriptors that would propagate backwards over
the edge into `y` are already satisfied at `x` (`BackOK`).  This is the
condition Konclude's optimized subset blocking checks
(`is_label_concept_optimized_blocking`: label subset plus the role-reapply
`∀`/automaton checks); it holds for ancestor equality blocking on every
complete graph (`foldSpec_anc`) and for ancestor subset blocking when no
universal descriptor propagates backwards (`NoBackProp`).
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bm : BlockMode} {bk : Blocking} {T : Terminology} {cl : List SC} {G : Graph}

/-- No universal descriptor in a label applies backwards over an edge. -/
def NoBackProp (H : List RIA) (G : Graph) : Prop :=
  ∀ x ∈ G.nodes, ∀ s ∈ G.label x, ∀ r f, s.allFiller = some (r, f) →
    ∀ z k, z ++ [k] ∈ G.nodes → ∀ r' ∈ G.edge (z ++ [k]), ¬ SubRole H r'.inverse r

theorem Graph.Nbr.mono {H : List RIA} {x y : Node} {r s : Role} (h : G.Nbr H x r y)
    (hrs : SubRole H r s) : G.Nbr H x s y := by
  rcases h with ⟨hx, hy, ⟨k, h1, r', h2, h3⟩ | ⟨k, h1, r', h2, h3⟩⟩
  · exact ⟨hx, hy, Or.inl ⟨k, h1, r', h2, h3.trans hrs⟩⟩
  · exact ⟨hx, hy, Or.inr ⟨k, h1, r', h2, h3.trans hrs⟩⟩

/-! ## Saturation facts of a complete graph -/

namespace Complete

variable (hC : Complete bk T cl G)
include hC

theorem not_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {s p : SC}
    (hs : s ∈ G.label x) (hp : s.notPart = some p) : p ∈ G.label x := by
  by_contra h; exact hC ⟨_, .not hx hb hs hp h⟩

theorem and_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {s p q : SC}
    (hs : s ∈ G.label x) (hp : s.andParts = some (p, q)) : p ∈ G.label x ∧ q ∈ G.label x := by
  constructor
  · by_contra h; exact hC ⟨_, .and hx hb hs hp h⟩
  · by_contra h; exact hC ⟨_, .and₂ hx hb hs hp h⟩

theorem or_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {s p q : SC}
    (hs : s ∈ G.label x) (hp : s.orParts = some (p, q)) : p ∈ G.label x ∨ q ∈ G.label x := by
  by_contra h
  push Not at h
  exact hC ⟨_, .or hx hb hs hp h.1 h.2⟩

theorem all_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {s f : SC}
    {r : Role} (hs : s ∈ G.label x) (hf : s.allFiller = some (r, f))
    (hn : G.Nbr T.rias x r y) : f ∈ G.label y := by
  by_contra h; exact hC ⟨_, .all hx hb hs hf hn h⟩

theorem alltrans_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {s f : SC}
    {S R : Role} (hs : s ∈ G.label x) (hf : s.allFiller = some (S, f)) (htr : R.name ∈ T.trans)
    (hsub : SubRole T.rias R S) (hn : G.Nbr T.rias x R y) : s.retarget R ∈ G.label y := by
  by_contra h; exact hC ⟨_, .allTrans hx hb hs hf htr hsub hn h⟩

theorem rule_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x) {ρ : LRule}
    (hρ : ρ ∈ T.rules) (ht : ∀ t ∈ ρ.trig, t ∈ G.label x) : ρ.cons ∈ G.label x := by
  by_contra h; exact hC ⟨_, .rule hx hb hρ ht h⟩

theorem domain_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.ind G x)
    {δ : DomainRule} (hδ : δ ∈ T.domains) (hn : G.Nbr T.rias x δ.role y) :
    δ.cons ∈ G.label x := by
  by_contra h; exact hC ⟨_, .domain hx hb hδ hn h⟩

theorem some_mem (hI : InvBase cl G) {x : Node} (hx : x ∈ G.nodes) (hb : ¬ bk.blk G x)
    {s f : SC} {r : Role} (hs : s ∈ G.label x) (hf : s.exFiller = some (r, f)) :
    ∃ y, G.Nbr T.rias x r y ∧ f ∈ G.label y := by
  by_contra h
  by_cases hc : x ++ [cl.idxOf s] ∈ G.nodes
  · apply h
    rcases hI.gen x _ hc with ⟨s', r', f', hs', hf', hfm, hrm'⟩
    have hrm : r' ∈ G.edge (x ++ [cl.idxOf s]) := by rw [hrm']; simp
    have hsc : s ∈ cl := hI.labels x hx s hs
    have : cl[cl.idxOf s]? = some s := List.getElem?_idxOf hsc
    rw [this] at hs'
    cases hs'
    rw [hf] at hf'
    cases hf'
    exact ⟨_, ⟨hx, hc, Or.inl ⟨_, rfl, r, hrm, .refl _⟩⟩, hfm⟩
  · exact hC ⟨_, .some hx hb hs hf h hc⟩

/-- Blocking more preserves completeness. -/
theorem of_le {bk' : Blocking} (hb : ∀ x, bk.blk G x → bk'.blk G x)
    (hi : ∀ x, bk.ind G x → bk'.ind G x) : Complete bk' T cl G := by
  rintro ⟨Gs, h⟩
  apply hC
  cases h with
  | not h1 h2 h3 h4 h5 => exact ⟨_, .not h1 (fun h => h2 (hi _ h)) h3 h4 h5⟩
  | and h1 h2 h3 h4 h5 => exact ⟨_, .and h1 (fun h => h2 (hi _ h)) h3 h4 h5⟩
  | and₂ h1 h2 h3 h4 h5 => exact ⟨_, .and₂ h1 (fun h => h2 (hi _ h)) h3 h4 h5⟩
  | or h1 h2 h3 h4 h5 h6 => exact ⟨_, .or h1 (fun h => h2 (hi _ h)) h3 h4 h5 h6⟩
  | some h1 h2 h3 h4 h5 h6 => exact ⟨_, .some h1 (fun h => h2 (hb _ h)) h3 h4 h5 h6⟩
  | all h1 h2 h3 h4 h5 h6 => exact ⟨_, .all h1 (fun h => h2 (hi _ h)) h3 h4 h5 h6⟩
  | allTrans h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact ⟨_, .allTrans h1 (fun h => h2 (hi _ h)) h3 h4 h5 h6 h7 h8⟩
  | rule h1 h2 h3 h4 h5 => exact ⟨_, .rule h1 (fun h => h2 (hi _ h)) h3 h4 h5⟩
  | domain h1 h2 h3 h4 h5 => exact ⟨_, .domain h1 (fun h => h2 (hi _ h)) h3 h4 h5⟩

end Complete

/-! ## Blocking specification -/

/-- The backward condition on a blocker `w` of the child `y` of `x`. -/
def BackOK (T : Terminology) (G : Graph) (x y w : Node) : Prop :=
  ∀ s ∈ G.label w, ∀ S f, s.allFiller = some (S, f) → ∀ r, SubRole T.rias r S →
    (∃ r' ∈ G.edge y, SubRole T.rias r'.inverse r) →
    f ∈ G.label x ∧ (r.name ∈ T.trans → s.retarget r ∈ G.label x)

/-- `w` is a valid blocker for the child `y` of `x`. -/
def Blocker (bk : Blocking) (T : Terminology) (G : Graph) (x y w : Node) : Prop :=
  w ∈ G.nodes ∧ ¬ bk.blk G w ∧ G.label y ⊆ G.label w ∧ BackOK T G x y w

/-- What the model construction needs from a blocking status. -/
structure FoldSpec (bk : Blocking) (T : Terminology) (G : Graph) : Prop where
  root : ¬ bk.blk G []
  down : ∀ x k, bk.blk G x → bk.blk G (x ++ [k])
  ind : ∀ x, ¬ bk.blk G x → ¬ bk.ind G x
  child : ∀ x k, ¬ bk.blk G x → ¬ bk.ind G (x ++ [k])
  blocker : ∀ x k, x ∈ G.nodes → ¬ bk.blk G x → x ++ [k] ∈ G.nodes → bk.blk G (x ++ [k]) →
    ∃ w, Blocker bk T G x (x ++ [k]) w

theorem root_not_blocked (bm : BlockMode) (G : Graph) : ¬ G.Blocked bm [] := by
  rintro ⟨z, hz, a, ha, hne, _⟩
  rw [List.prefix_nil] at hz
  subst hz
  rw [List.prefix_nil] at ha
  exact hne ha

/-- **Ancestor blocking satisfies the specification** on every complete graph
(equality blocking always; subset blocking when nothing propagates
backwards). -/
theorem foldSpec_anc (hI : InvBase cl G) (hC : Complete (.anc bm) T cl G)
    (hmode : bm = .equal ∨ NoBackProp T.rias G) : FoldSpec (.anc bm) T G where
  root := root_not_blocked bm G
  down := fun x k h => blocked_of_prefix (List.prefix_append _ _) h
  ind := fun _ h => not_indBlocked_of_not_blocked h
  child := fun _ _ h => not_indBlocked_child h
  blocker := by
    intro x k hx hxb hy hyb
    have hrep : G.Repeats bm (x ++ [k]) := (blocked_child_iff hxb).1 hyb
    obtain ⟨a, hpre, hne, hbl⟩ := hrep
    have hpx : a <+: x := by
      rcases (List.prefix_concat_iff).1 hpre with h' | h'
      · exact absurd h' hne
      · exact h'
    refine ⟨a, hI.tree.prefix hy hpre, fun hb => hxb (blocked_of_prefix hpx hb),
      BlockMode.blocks_subset hbl, ?_⟩
    intro s hs S f hf r hrS ⟨r', hr', hsub⟩
    have hyind : ¬ G.IndBlocked bm (x ++ [k]) := not_indBlocked_child hxb
    have hs' : s ∈ G.label (x ++ [k]) := by
      rcases hmode with hm | hm
      · subst hm
        have heq : G.label (x ++ [k]) = G.label a := hbl
        rw [heq]; exact hs
      · exact absurd (hsub.trans hrS)
          (hm a (hI.tree.prefix hy hpre) s hs S f hf x k hy r' hr')
    have hn : G.Nbr T.rias (x ++ [k]) r x := ⟨hy, hx, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
    exact ⟨hC.all_mem hy hyind hs' hf (hn.mono hrS),
      fun htr => hC.alltrans_mem hy hyind hs' hf htr hrS hn⟩

/-- The node an edge into `y` is redirected to: `y` itself, or a blocker. -/
noncomputable def Graph.rep (bk : Blocking) (T : Terminology) (G : Graph) (y : Node) : Node := by
  classical
  exact if h : bk.blk G y ∧ ∃ w, Blocker bk T G y.dropLast y w then Classical.choose h.2 else y

theorem rep_spec (hF : FoldSpec bk T G) {x : Node} (hx : x ∈ G.nodes) (hxb : ¬ bk.blk G x)
    {k : Nat} (hy : x ++ [k] ∈ G.nodes) :
    G.rep bk T (x ++ [k]) ∈ G.nodes ∧ ¬ bk.blk G (G.rep bk T (x ++ [k])) ∧
      G.label (x ++ [k]) ⊆ G.label (G.rep bk T (x ++ [k])) ∧
      (G.rep bk T (x ++ [k]) = x ++ [k] ∨ BackOK T G x (x ++ [k]) (G.rep bk T (x ++ [k]))) := by
  classical
  by_cases hyb : bk.blk G (x ++ [k])
  · have hex : ∃ w, Blocker bk T G x (x ++ [k]) w := hF.blocker x k hx hxb hy hyb
    have hrep : G.rep bk T (x ++ [k]) = Classical.choose hex := by
      simp only [Graph.rep, hyb, true_and, List.dropLast_concat]
      rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [hrep]
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, Or.inr hspec.2.2.2⟩
  · have hrep : G.rep bk T (x ++ [k]) = x ++ [k] := by simp [Graph.rep, hyb]
    rw [hrep]
    exact ⟨hy, hyb, Finset.Subset.refl _, Or.inl rfl⟩

theorem rep_of_not_blk {y : Node} (h : ¬ bk.blk G y) : G.rep bk T y = y := by
  classical
  simp [Graph.rep, h]

/-! ## The canonical interpretation -/

/-- The domain of the folded model: unblocked nodes. -/
def Dom (bk : Blocking) (G : Graph) : Type := {x : Node // x ∈ G.nodes ∧ ¬ bk.blk G x}

/-- Edges of the folded model, oriented by a role. -/
def RelE (bk : Blocking) (T : Terminology) (G : Graph) (x : Node) (r : Role) (z : Node) : Prop :=
  (∃ k, x ++ [k] ∈ G.nodes ∧ G.rep bk T (x ++ [k]) = z ∧
      ∃ r' ∈ G.edge (x ++ [k]), SubRole T.rias r' r) ∨
    (∃ k, z ++ [k] ∈ G.nodes ∧ G.rep bk T (z ++ [k]) = x ∧
      ∃ r' ∈ G.edge (z ++ [k]), SubRole T.rias r'.inverse r)

theorem RelE.symm {x z : Node} {r : Role} :
    RelE bk T G x r z ↔ RelE bk T G z r.inverse x := by
  unfold RelE
  constructor
  · rintro (⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, h2, r', h3, h4.inverse⟩
    · exact Or.inl ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩
  · rintro (⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩
    · exact Or.inl ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩

theorem RelE.mono {x z : Node} {r s : Role} (hrs : SubRole T.rias r s)
    (h : RelE bk T G x r z) : RelE bk T G x s z := by
  rcases h with ⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩
  · exact Or.inl ⟨k, h1, h2, r', h3, h4.trans hrs⟩
  · exact Or.inr ⟨k, h1, h2, r', h3, h4.trans hrs⟩

/-- Role edges of the folded model: folded edges, plus transitive closures of
folded edges over transitive subroles. -/
def CanonRel (bk : Blocking) (T : Terminology) (G : Graph)
    (x : Dom bk G) (r : Role) (z : Dom bk G) : Prop :=
  RelE bk T G x.1 r z.1 ∨
    ∃ R : Role, R.name ∈ T.trans ∧ SubRole T.rias R r ∧
      Relation.TransGen (fun u v : Dom bk G => RelE bk T G u.1 R v.1) x z

theorem CanonRel.mono {x z : Dom bk G} {r s : Role}
    (hrs : SubRole T.rias r s) (h : CanonRel bk T G x r z) : CanonRel bk T G x s z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (h.mono hrs)
  · exact Or.inr ⟨R, hR, hsub.trans hrs, ht⟩

theorem CanonRel.swap {x z : Dom bk G} {r : Role}
    (h : CanonRel bk T G z r x) : CanonRel bk T G x r.inverse z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (RelE.symm.1 h)
  · refine Or.inr ⟨R.inverse, by simpa using hR, hsub.inverse, ?_⟩
    clear hsub hR
    induction ht with
    | single h => exact .single (RelE.symm.1 h)
    | tail _ h ih => exact Relation.TransGen.head (RelE.symm.1 h) ih

theorem CanonRel.symm {x z : Dom bk G} {r : Role} :
    CanonRel bk T G z r x ↔ CanonRel bk T G x r.inverse z := by
  constructor
  · exact CanonRel.swap
  · intro h; simpa using h.swap

/-- The canonical (folded) interpretation of a graph. -/
def canon (bk : Blocking) (T : Terminology) (G : Graph) : Interp (Dom bk G) where
  atom a x := (⟨.atom a, false⟩ : SC) ∈ G.label x.1
  role n x z := CanonRel bk T G x ⟨n, false⟩ z

theorem canon_rel (r : Role) (x z : Dom bk G) :
    (canon bk T G).rel r x z ↔ CanonRel bk T G x r z := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [Interp.rel, canon]
  · simp only [Interp.rel, canon, if_true]
    have := (CanonRel.symm (bk := bk) (G := G) (T := T) (x := x) (z := z) (r := ⟨n, false⟩))
    simpa [Role.inverse] using this

theorem canon_trans {n : Nat} (hn : n ∈ T.trans) : (canon bk T G).TransRole n := by
  intro x y z h1 h2
  have toT : ∀ {u v : Dom bk G}, CanonRel bk T G u ⟨n, false⟩ v →
      Relation.TransGen (fun u v : Dom bk G => RelE bk T G u.1 ⟨n, false⟩ v.1) u v := by
    intro u v h
    rcases h with h | ⟨R, _, hsub, ht⟩
    · exact .single h
    · exact Relation.TransGen.mono (fun a b h => RelE.mono hsub h) ht
  exact Or.inr ⟨⟨n, false⟩, hn, .refl _, (toT h1).trans (toT h2)⟩

/-! ## Truth lemma -/

section Truth

variable (hI : InvBase cl G) (hC : Complete bk T cl G) (hcf : ¬ G.Clash) (hF : FoldSpec bk T G)

include hI hF in
/-- Propagation over a folded edge. -/
theorem prop_case (x z : Dom bk G) {s g : SC} {r : Role} (hs : s ∈ G.label x.1)
    (hprop : ∀ u v, u ∈ G.nodes → ¬ bk.ind G u → s ∈ G.label u →
      G.Nbr T.rias u r v → g ∈ G.label v)
    (hback : ∀ k, BackOK T G z.1 (z.1 ++ [k]) x.1 →
      (∃ r' ∈ G.edge (z.1 ++ [k]), SubRole T.rias r'.inverse r) → g ∈ G.label z.1)
    (hrel : RelE bk T G x.1 r z.1) : g ∈ G.label z.1 := by
  rcases hrel with ⟨k, hy, hrep, r', hr', hsub⟩ | ⟨k, hy, hrep, r', hr', hsub⟩
  · have hn : G.Nbr T.rias x.1 r (x.1 ++ [k]) := ⟨x.2.1, hy, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩
    have hfy := hprop _ _ x.2.1 (hF.ind _ x.2.2) hs hn
    have hspec := rep_spec hF x.2.1 x.2.2 hy
    rw [hrep] at hspec
    exact hspec.2.2.1 hfy
  · have hspec := rep_spec hF z.2.1 z.2.2 hy
    rw [hrep] at hspec
    rcases hspec.2.2.2 with h | h
    · have hn : G.Nbr T.rias (z.1 ++ [k]) r z.1 := ⟨hy, z.2.1, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
      exact hprop _ _ hy (hF.child _ _ z.2.2) (h ▸ hs) hn
    · exact hback k h ⟨r', hr', hsub⟩

include hI hC hF in
theorem all_case (x z : Dom bk G) {s f : SC} {S r : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (hrS : SubRole T.rias r S)
    (hrel : RelE bk T G x.1 r z.1) : f ∈ G.label z.1 :=
  prop_case hI hF x z hs (fun _ _ hu hb hsu hn => hC.all_mem hu hb hsu hf (hn.mono hrS))
    (fun _ hb he => (hb s hs S f hf r hrS he).1) hrel

include hI hC hF in
theorem alltrans_case (x z : Dom bk G) {s f : SC} {S R : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (htr : R.name ∈ T.trans) (hRS : SubRole T.rias R S)
    (hrel : RelE bk T G x.1 R z.1) : s.retarget R ∈ G.label z.1 :=
  prop_case hI hF x z hs (fun _ _ hu hb hsu hn => hC.alltrans_mem hu hb hsu hf htr hRS hn)
    (fun _ hb he => (hb s hs S f hf R hRS he).2 htr) hrel

include hI hC hF in
/-- A universal descriptor reaches every canonical successor, including the
successors along transitive closures. -/
theorem all_canon (x z : Dom bk G) {s f : SC} {S : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (hrel : CanonRel bk T G x S z) :
    f ∈ G.label z.1 := by
  rcases hrel with h | ⟨R, htr, hRS, ht⟩
  · exact all_case hI hC hF x z hs hf (.refl _) h
  · have key : ∀ v, Relation.TransGen (fun u v : Dom bk G => RelE bk T G u.1 R v.1) x v →
        s.retarget R ∈ G.label v.1 ∧ f ∈ G.label v.1 := by
      intro v hv
      induction hv with
      | single h =>
          exact ⟨alltrans_case hI hC hF x _ hs hf htr hRS h,
            all_case hI hC hF x _ hs hf hRS h⟩
      | tail _ h ih =>
          have hf' := SC.allFiller_retarget hf R
          refine ⟨?_, all_case hI hC hF _ _ ih.1 hf' (.refl _) h⟩
          have := alltrans_case hI hC hF _ _ ih.1 hf' htr (.refl _) h
          rwa [SC.retarget_retarget hf] at this
    exact (key z ht).2

include hI hC hF in
theorem ex_case (x : Dom bk G) {s f : SC} {r : Role} (hs : s ∈ G.label x.1)
    (hf : s.exFiller = some (r, f)) :
    ∃ z : Dom bk G, RelE bk T G x.1 r z.1 ∧ f ∈ G.label z.1 := by
  rcases hC.some_mem hI x.2.1 x.2.2 hs hf with ⟨y, ⟨_, hy, hcase⟩, hfy⟩
  rcases hcase with ⟨k, rfl, r', hr', hsub⟩ | ⟨k, hxe, r', hr', hsub⟩
  · have hspec := rep_spec hF x.2.1 x.2.2 hy
    refine ⟨⟨_, hspec.1, hspec.2.1⟩, Or.inl ⟨k, hy, rfl, r', hr', hsub⟩, ?_⟩
    exact hspec.2.2.1 hfy
  · have hyb : ¬ bk.blk G y := fun hb => x.2.2 (hxe ▸ hF.down y k hb)
    have hxn : y ++ [k] ∈ G.nodes := hxe ▸ x.2.1
    rw [hxe] at hr'
    refine ⟨⟨y, hy, hyb⟩, Or.inr ⟨k, hxn, ?_, r', hr', hsub⟩, hfy⟩
    rw [← hxe]
    exact rep_of_not_blk x.2.2

include hI hC hcf hF in
/-- **Truth lemma.**  Every descriptor in the label of an unblocked node holds
there in the folded canonical interpretation. -/
theorem truth (c : Concept) : ∀ x : Dom bk G,
    ((⟨c, false⟩ : SC) ∈ G.label x.1 → (canon bk T G).sat c x) ∧
    ((⟨c, true⟩ : SC) ∈ G.label x.1 → ¬ (canon bk T G).sat c x) := by
  have nib : ∀ x : Dom bk G, ¬ bk.ind G x.1 := fun x => hF.ind _ x.2.2
  induction c with
  | top =>
      intro x
      exact ⟨fun _ => trivial, fun h _ => hcf ⟨x.1, x.2.1, Or.inr (Or.inr h)⟩⟩
  | bottom =>
      intro x
      exact ⟨fun h => hcf ⟨x.1, x.2.1, Or.inr (Or.inl h)⟩, fun _ h => h⟩
  | atom a =>
      intro x
      exact ⟨fun h => h, fun h h' => hcf ⟨x.1, x.2.1, Or.inl ⟨_, h', h⟩⟩⟩
  | not c ih =>
      intro x
      constructor
      · intro h hs
        exact (ih x).2 (hC.not_mem x.2.1 (nib x) h (p := ⟨c, true⟩) rfl) hs
      · intro h hs
        exact hs ((ih x).1 (hC.not_mem x.2.1 (nib x) h (p := ⟨c, false⟩) rfl))
  | and c d ihc ihd =>
      intro x
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hC.and_mem x.2.1 (nib x) h (p := ⟨c, false⟩) (q := ⟨d, false⟩) rfl
        exact ⟨(ihc x).1 h1, (ihd x).1 h2⟩
      · intro h hs
        rcases hC.or_mem x.2.1 (nib x) h (p := ⟨c, true⟩) (q := ⟨d, true⟩) rfl with h1 | h1
        · exact (ihc x).2 h1 hs.1
        · exact (ihd x).2 h1 hs.2
  | or c d ihc ihd =>
      intro x
      constructor
      · intro h
        rcases hC.or_mem x.2.1 (nib x) h (p := ⟨c, false⟩) (q := ⟨d, false⟩) rfl with h1 | h1
        · exact Or.inl ((ihc x).1 h1)
        · exact Or.inr ((ihd x).1 h1)
      · intro h hs
        obtain ⟨h1, h2⟩ := hC.and_mem x.2.1 (nib x) h (p := ⟨c, true⟩) (q := ⟨d, true⟩) rfl
        rcases hs with hs | hs
        · exact (ihc x).2 h1 hs
        · exact (ihd x).2 h2 hs
  | some r c ih =>
      intro x
      constructor
      · intro h
        obtain ⟨z, hrel, hz⟩ := ex_case hI hC hF x h (f := ⟨c, false⟩) (r := r) rfl
        exact ⟨z, (canon_rel r x z).2 (Or.inl hrel), (ih z).1 hz⟩
      · rintro h ⟨z, hrel, hz⟩
        have := all_canon hI hC hF x z h (f := ⟨c, true⟩) (S := r) rfl ((canon_rel r x z).1 hrel)
        exact (ih z).2 this hz
  | all r c ih =>
      intro x
      constructor
      · intro h z hrel
        have := all_canon hI hC hF x z h (f := ⟨c, false⟩) (S := r) rfl ((canon_rel r x z).1 hrel)
        exact (ih z).1 this
      · intro h hall
        obtain ⟨z, hrel, hz⟩ := ex_case hI hC hF x h (f := ⟨c, true⟩) (r := r) rfl
        exact (ih z).2 hz (hall z ((canon_rel r x z).2 (Or.inl hrel)))

include hI hC hcf hF in
theorem truthSC (x : Dom bk G) {s : SC} (hs : s ∈ G.label x.1) :
    (canon bk T G).satSC s x := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (truth hI hC hcf hF c x).1 hs
  · simpa using (truth hI hC hcf hF c x).2 hs

include hI hC hcf hF in
/-- The folded canonical interpretation satisfies the positively triggered
rules, the domain rules, the role hierarchy and transitivity. -/
theorem canon_modelsPosTerm : (canon bk T G).modelsPosTerm T := by
  have hdom : ∀ δ ∈ T.domains, ∀ x z : Dom bk G, RelE bk T G x.1 δ.role z.1 →
      δ.cons ∈ G.label x.1 := by
    intro δ hδ x z hrel
    rcases hrel with ⟨k, hy, hrep, r', hr', hsub⟩ | ⟨k, hy, hrep, r', hr', hsub⟩
    · exact hC.domain_mem x.2.1 (hF.ind _ x.2.2) hδ
        ⟨x.2.1, hy, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩
    · have hd := hC.domain_mem hy (hF.child _ _ z.2.2) hδ
        ⟨hy, z.2.1, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
      have hspec := rep_spec hF z.2.1 z.2.2 hy
      rw [hrep] at hspec
      exact hspec.2.2.1 hd
  refine ⟨?_, ?_, ?_, fun n hn => canon_trans hn⟩
  · intro ρ hρ hpos x htrig
    apply truthSC hI hC hcf hF x
    apply hC.rule_mem x.2.1 (hF.ind _ x.2.2) hρ
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [canon] using htrig _ ht
  · intro δ hδ x z hrel
    apply truthSC hI hC hcf hF x
    rcases (canon_rel _ x z).1 hrel with h | ⟨R, _, hRS, ht⟩
    · exact hdom δ hδ x z h
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      exact hdom δ hδ x b (hb.mono hRS)
  · intro a ha x z hrel
    rw [canon_rel] at hrel ⊢
    exact hrel.mono (.step (.refl _) (Or.inl ha))

end Truth

/-- **Model existence for any blocking status satisfying `FoldSpec`.**  A
complete, clash-free graph has a model of the source TBox in which the root
satisfies its label, and a positive named class holds at the root exactly
when it is in the root label.  This is the statement a refinement proof
instantiates with the port's own blocking status. -/
theorem model_of_complete_gen {O : TBox} (hF : Faithful T O) (hI : InvBase cl G)
    (hC : Complete bk T cl G) (hcf : ¬ G.Clash) (hFS : FoldSpec bk T G) :
    ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satSC s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : SC) ∈ G.label []) := by
  let root : Dom bk G := ⟨[], hI.tree.1, hFS.root⟩
  refine ⟨Dom bk G, canon bk T G,
    hF.complete _ _ (canon_modelsPosTerm hI hC hcf hFS), root, ?_, ?_⟩
  · intro s hs
    exact truthSC hI hC hcf hFS root hs
  · intro a
    rfl

/-- **Model existence (ancestor blocking).** -/
theorem model_of_complete {O : TBox} (hF : Faithful T O) (hI : InvBase cl G)
    (hC : Complete (.anc bm) T cl G) (hcf : ¬ G.Clash) (hmode : bm = .equal ∨ NoBackProp T.rias G) :
    ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satSC s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : SC) ∈ G.label []) :=
  model_of_complete_gen hF hI hC hcf (foldSpec_anc hI hC hmode)

end ContextCalculus.KoncludeHT
