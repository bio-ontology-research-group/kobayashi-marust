import ContextCalculus.KoncludeHT.Soundness

/-!
# Model construction from complete clash-free graphs

A complete (no rule applicable), clash-free graph that satisfies the
structural invariant has a model: the *folded* canonical interpretation.

* The domain is the set of unblocked nodes.
* An edge from an unblocked node `x` to a child `y` is redirected to the
  blocker `rep y` of `y` when `y` is blocked.
* A positive named class holds exactly at the nodes whose label contains it.

This is the direction that justifies every *negative* published answer of
the bridge: a satisfiable class, a non-subsumption read off a label
(`bridge_model_refutes_candidate`), and a consistent ontology.

Blocking: in `BlockMode.equal` the theorem holds for every terminology
(inverse roles included).  In `BlockMode.subset` it needs `NoBackProp`: no
universal descriptor in a label propagates backwards over an edge (true when
no inverse roles occur, see `noBackProp_of_inverseFree`).
-/

namespace ContextCalculus.KoncludeHT

open Graph

variable {bm : BlockMode} {T : Terminology} {cl : List SC} {G : Graph}

/-- No universal descriptor in a label applies backwards over an edge. -/
def NoBackProp (H : List RIA) (G : Graph) : Prop :=
  ∀ x ∈ G.nodes, ∀ s ∈ G.label x, ∀ r f, s.allFiller = some (r, f) →
    ∀ z k, z ++ [k] ∈ G.nodes → ∀ r' ∈ G.edge (z ++ [k]), ¬ SubRole H r'.inverse r

/-! ## Saturation facts of a complete graph -/

namespace Complete

variable (hC : Complete bm T cl G)
include hC

theorem not_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {s p : SC}
    (hs : s ∈ G.label x) (hp : s.notPart = some p) : p ∈ G.label x := by
  by_contra h; exact hC ⟨_, .not hx hb hs hp h⟩

theorem and_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {s p q : SC}
    (hs : s ∈ G.label x) (hp : s.andParts = some (p, q)) : p ∈ G.label x ∧ q ∈ G.label x := by
  constructor
  · by_contra h; exact hC ⟨_, .and hx hb hs hp h⟩
  · by_contra h; exact hC ⟨_, .and₂ hx hb hs hp h⟩

theorem or_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {s p q : SC}
    (hs : s ∈ G.label x) (hp : s.orParts = some (p, q)) : p ∈ G.label x ∨ q ∈ G.label x := by
  by_contra h
  push Not at h
  exact hC ⟨_, .or hx hb hs hp h.1 h.2⟩

theorem all_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {s f : SC}
    {r : Role} (hs : s ∈ G.label x) (hf : s.allFiller = some (r, f))
    (hn : G.Nbr T.rias x r y) : f ∈ G.label y := by
  by_contra h; exact hC ⟨_, .all hx hb hs hf hn h⟩

theorem alltrans_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {s f : SC}
    {S R : Role} (hs : s ∈ G.label x) (hf : s.allFiller = some (S, f)) (htr : R.name ∈ T.trans)
    (hsub : SubRole T.rias R S) (hn : G.Nbr T.rias x R y) : s.retarget R ∈ G.label y := by
  by_contra h; exact hC ⟨_, .allTrans hx hb hs hf htr hsub hn h⟩

theorem rule_mem {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x) {ρ : LRule}
    (hρ : ρ ∈ T.rules) (ht : ∀ t ∈ ρ.trig, t ∈ G.label x) : ρ.cons ∈ G.label x := by
  by_contra h; exact hC ⟨_, .rule hx hb hρ ht h⟩

theorem domain_mem {x y : Node} (hx : x ∈ G.nodes) (hb : ¬ G.IndBlocked bm x)
    {δ : DomainRule} (hδ : δ ∈ T.domains) (hn : G.Nbr T.rias x δ.role y) :
    δ.cons ∈ G.label x := by
  by_contra h; exact hC ⟨_, .domain hx hb hδ hn h⟩

theorem some_mem (hI : Inv cl G) {x : Node} (hx : x ∈ G.nodes) (hb : ¬ G.Blocked bm x)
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

end Complete

/-! ## Blockers -/

theorem root_not_blocked (bm : BlockMode) (G : Graph) : ¬ G.Blocked bm [] := by
  rintro ⟨z, hz, a, ha, hne, _⟩
  rw [List.prefix_nil] at hz
  subst hz
  rw [List.prefix_nil] at ha
  exact hne ha

/-- The node an edge into `y` is redirected to: `y` itself, or the blocking
ancestor of `y`. -/
noncomputable def Graph.rep (bm : BlockMode) (G : Graph) (y : Node) : Node := by
  classical
  exact if h : G.Repeats bm y then Classical.choose h else y

theorem rep_of_not_repeats {y : Node} (h : ¬ G.Repeats bm y) : G.rep bm y = y := by
  classical
  simp [Graph.rep, h]

theorem rep_spec (hT : G.Tree) {x : Node} (hxb : ¬ G.Blocked bm x) {k : Nat}
    (hy : x ++ [k] ∈ G.nodes) :
    G.rep bm (x ++ [k]) ∈ G.nodes ∧ ¬ G.Blocked bm (G.rep bm (x ++ [k])) ∧
      bm.blocks (G.label (x ++ [k])) (G.label (G.rep bm (x ++ [k]))) ∧
      (G.rep bm (x ++ [k]) = x ++ [k] ∨ G.Repeats bm (x ++ [k])) := by
  classical
  by_cases h : G.Repeats bm (x ++ [k])
  · have hspec := Classical.choose_spec h
    have hrep : G.rep bm (x ++ [k]) = Classical.choose h := by simp [Graph.rep, h]
    rw [hrep]
    obtain ⟨hpre, hne, hbl⟩ := hspec
    have hpx : Classical.choose h <+: x := by
      rcases (List.prefix_concat_iff).1 hpre with h' | h'
      · exact absurd h' hne
      · exact h'
    refine ⟨hT.prefix hy hpre, fun hb => hxb (blocked_of_prefix hpx hb), hbl, Or.inr h⟩
  · rw [rep_of_not_repeats h]
    refine ⟨hy, fun hb => h ((blocked_child_iff hxb).1 hb), bm.blocks_of_eq rfl, Or.inl rfl⟩

/-! ## The canonical interpretation -/

/-- The domain of the folded model: unblocked nodes. -/
def Dom (bm : BlockMode) (G : Graph) : Type := {x : Node // x ∈ G.nodes ∧ ¬ G.Blocked bm x}

/-- Edges of the folded model, oriented by a role. -/
def RelE (bm : BlockMode) (H : List RIA) (G : Graph) (x : Node) (r : Role) (z : Node) : Prop :=
  (∃ k, x ++ [k] ∈ G.nodes ∧ G.rep bm (x ++ [k]) = z ∧
      ∃ r' ∈ G.edge (x ++ [k]), SubRole H r' r) ∨
    (∃ k, z ++ [k] ∈ G.nodes ∧ G.rep bm (z ++ [k]) = x ∧
      ∃ r' ∈ G.edge (z ++ [k]), SubRole H r'.inverse r)

theorem subRole_inverse_iff {H : List RIA} {r s : Role} :
    SubRole H r.inverse s ↔ SubRole H r s.inverse := by
  constructor
  · intro h; simpa using h.inverse
  · intro h; simpa using h.inverse

theorem RelE.symm {H : List RIA} {x z : Node} {r : Role} :
    RelE bm H G x r z ↔ RelE bm H G z r.inverse x := by
  unfold RelE
  constructor
  · rintro (⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, h2, r', h3, h4.inverse⟩
    · exact Or.inl ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩
  · rintro (⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩)
    · exact Or.inr ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩
    · exact Or.inl ⟨k, h1, h2, r', h3, by simpa using h4.inverse⟩

theorem RelE.mono {H : List RIA} {x z : Node} {r s : Role} (hrs : SubRole H r s)
    (h : RelE bm H G x r z) : RelE bm H G x s z := by
  rcases h with ⟨k, h1, h2, r', h3, h4⟩ | ⟨k, h1, h2, r', h3, h4⟩
  · exact Or.inl ⟨k, h1, h2, r', h3, h4.trans hrs⟩
  · exact Or.inr ⟨k, h1, h2, r', h3, h4.trans hrs⟩

/-- Role edges of the folded model: folded edges, plus transitive closures of
folded edges over transitive subroles. -/
def CanonRel (bm : BlockMode) (H : List RIA) (trans : List Nat) (G : Graph)
    (x : Dom bm G) (r : Role) (z : Dom bm G) : Prop :=
  RelE bm H G x.1 r z.1 ∨
    ∃ R : Role, R.name ∈ trans ∧ SubRole H R r ∧
      Relation.TransGen (fun u v : Dom bm G => RelE bm H G u.1 R v.1) x z

theorem CanonRel.mono {H : List RIA} {trans : List Nat} {x z : Dom bm G} {r s : Role}
    (hrs : SubRole H r s) (h : CanonRel bm H trans G x r z) : CanonRel bm H trans G x s z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (h.mono hrs)
  · exact Or.inr ⟨R, hR, hsub.trans hrs, ht⟩

theorem CanonRel.swap {H : List RIA} {trans : List Nat} {x z : Dom bm G} {r : Role}
    (h : CanonRel bm H trans G z r x) : CanonRel bm H trans G x r.inverse z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (RelE.symm.1 h)
  · refine Or.inr ⟨R.inverse, by simpa using hR, hsub.inverse, ?_⟩
    clear hsub hR
    induction ht with
    | single h => exact .single (RelE.symm.1 h)
    | tail _ h ih => exact Relation.TransGen.head (RelE.symm.1 h) ih

theorem CanonRel.symm {H : List RIA} {trans : List Nat} {x z : Dom bm G} {r : Role} :
    CanonRel bm H trans G z r x ↔ CanonRel bm H trans G x r.inverse z := by
  constructor
  · exact CanonRel.swap
  · intro h; simpa using h.swap

/-- The canonical (folded) interpretation of a graph. -/
def canon (bm : BlockMode) (H : List RIA) (trans : List Nat) (G : Graph) :
    Interp (Dom bm G) where
  atom a x := (⟨.atom a, false⟩ : SC) ∈ G.label x.1
  role n x z := CanonRel bm H trans G x ⟨n, false⟩ z

theorem canon_rel {H : List RIA} {trans : List Nat} (r : Role) (x z : Dom bm G) :
    (canon bm H trans G).rel r x z ↔ CanonRel bm H trans G x r z := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [Interp.rel, canon]
  · simp only [Interp.rel, canon, if_true]
    have := (CanonRel.symm (bm := bm) (G := G) (H := H) (trans := trans) (x := x) (z := z)
      (r := ⟨n, false⟩))
    simpa [Role.inverse] using this

theorem canon_trans {H : List RIA} {trans : List Nat} {n : Nat} (hn : n ∈ trans) :
    (canon bm H trans G).TransRole n := by
  intro x y z h1 h2
  have toT : ∀ {u v : Dom bm G}, CanonRel bm H trans G u ⟨n, false⟩ v →
      Relation.TransGen (fun u v : Dom bm G => RelE bm H G u.1 ⟨n, false⟩ v.1) u v := by
    intro u v h
    rcases h with h | ⟨R, _, hsub, ht⟩
    · exact .single h
    · exact Relation.TransGen.mono (fun a b h => RelE.mono hsub h) ht
  exact Or.inr ⟨⟨n, false⟩, hn, .refl _, (toT h1).trans (toT h2)⟩

/-! ## Truth lemma -/

section Truth

variable (hI : Inv cl G) (hC : Complete bm T cl G) (hcf : ¬ G.Clash)
  (hmode : bm = .equal ∨ NoBackProp T.rias G)

include hI hmode in
/-- Propagation over a folded edge: a property of `s` that every saturated
node propagates to its `r`-neighbours (with `r ⊑ S`, `S` the role of the
universal descriptor `s`) holds at every folded `r`-successor. -/
theorem prop_case (x z : Dom bm G) {s f g : SC} {S r : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (hrS : SubRole T.rias r S)
    (hprop : ∀ u v, u ∈ G.nodes → ¬ G.IndBlocked bm u → s ∈ G.label u →
      G.Nbr T.rias u r v → g ∈ G.label v)
    (hrel : RelE bm T.rias G x.1 r z.1) : g ∈ G.label z.1 := by
  rcases hrel with ⟨k, hy, hrep, r', hr', hsub⟩ | ⟨k, hy, hrep, r', hr', hsub⟩
  · have hn : G.Nbr T.rias x.1 r (x.1 ++ [k]) := ⟨x.2.1, hy, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩
    have hfy := hprop _ _ x.2.1 (not_indBlocked_of_not_blocked x.2.2) hs hn
    have hspec := rep_spec (k := k) hI.tree x.2.2 hy
    rw [hrep] at hspec
    exact BlockMode.blocks_subset hspec.2.2.1 hfy
  · -- backward edge: `x` is the representative of the child `z ++ [k]`
    have hspec := rep_spec (k := k) hI.tree z.2.2 hy
    rw [hrep] at hspec
    have hs' : s ∈ G.label (z.1 ++ [k]) := by
      rcases hspec.2.2.2 with h | h
      · rw [← h]; exact hs
      · rcases hmode with hm | hm
        · subst hm
          have heq : G.label (z.1 ++ [k]) = G.label x.1 := hspec.2.2.1
          rw [heq]; exact hs
        · exact absurd (hsub.trans hrS) (hm x.1 x.2.1 s hs S f hf z.1 k hy r' hr')
    have hn : G.Nbr T.rias (z.1 ++ [k]) r z.1 := ⟨hy, z.2.1, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
    exact hprop _ _ hy (not_indBlocked_child z.2.2) hs' hn

include hI hC hmode in
theorem all_case (x z : Dom bm G) {s f : SC} {r : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (r, f)) (hrel : RelE bm T.rias G x.1 r z.1) : f ∈ G.label z.1 :=
  prop_case hI hmode x z hs hf (.refl _)
    (fun _ _ hu hb hsu hn => hC.all_mem hu hb hsu hf hn) hrel

include hI hC hmode in
theorem alltrans_case (x z : Dom bm G) {s f : SC} {S R : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (htr : R.name ∈ T.trans) (hRS : SubRole T.rias R S)
    (hrel : RelE bm T.rias G x.1 R z.1) : s.retarget R ∈ G.label z.1 :=
  prop_case hI hmode x z hs hf hRS
    (fun _ _ hu hb hsu hn => hC.alltrans_mem hu hb hsu hf htr hRS hn) hrel

include hI hC hmode in
/-- A universal descriptor reaches every canonical successor, including the
successors along transitive closures. -/
theorem all_canon (x z : Dom bm G) {s f : SC} {S : Role} (hs : s ∈ G.label x.1)
    (hf : s.allFiller = some (S, f)) (hrel : CanonRel bm T.rias T.trans G x S z) :
    f ∈ G.label z.1 := by
  rcases hrel with h | ⟨R, htr, hRS, ht⟩
  · exact all_case hI hC hmode x z hs hf h
  · have key : ∀ v, Relation.TransGen (fun u v : Dom bm G => RelE bm T.rias G u.1 R v.1) x v →
        s.retarget R ∈ G.label v.1 ∧ f ∈ G.label v.1 := by
      intro v hv
      induction hv with
      | single h =>
          exact ⟨alltrans_case hI hC hmode x _ hs hf htr hRS h,
            all_case hI hC hmode x _ hs hf (h.mono hRS)⟩
      | tail _ h ih =>
          have hf' := SC.allFiller_retarget hf R
          refine ⟨?_, all_case hI hC hmode _ _ ih.1 hf' h⟩
          have := alltrans_case hI hC hmode _ _ ih.1 hf' htr (.refl _) h
          rwa [SC.retarget_retarget hf] at this
    exact (key z ht).2

include hI hC in
theorem ex_case (x : Dom bm G) {s f : SC} {r : Role} (hs : s ∈ G.label x.1)
    (hf : s.exFiller = some (r, f)) :
    ∃ z : Dom bm G, RelE bm T.rias G x.1 r z.1 ∧ f ∈ G.label z.1 := by
  rcases hC.some_mem hI x.2.1 x.2.2 hs hf with ⟨y, ⟨_, hy, hcase⟩, hfy⟩
  rcases hcase with ⟨k, rfl, r', hr', hsub⟩ | ⟨k, hxe, r', hr', hsub⟩
  · have hspec := rep_spec (k := k) hI.tree x.2.2 hy
    refine ⟨⟨_, hspec.1, hspec.2.1⟩, Or.inl ⟨k, hy, rfl, r', hr', hsub⟩, ?_⟩
    exact BlockMode.blocks_subset hspec.2.2.1 hfy
  · have hyb : ¬ G.Blocked bm y := fun hb =>
      x.2.2 (blocked_of_prefix (hxe ▸ List.prefix_append _ _) hb)
    have hxn : y ++ [k] ∈ G.nodes := hxe ▸ x.2.1
    rw [hxe] at hr'
    refine ⟨⟨y, hy, hyb⟩, Or.inr ⟨k, hxn, ?_, r', hr', hsub⟩, hfy⟩
    rw [← hxe]
    exact rep_of_not_repeats fun h => x.2.2 ⟨_, List.prefix_refl _, h⟩

include hI hC hcf hmode in
/-- **Truth lemma.**  Every descriptor in the label of an unblocked node holds
there in the folded canonical interpretation. -/
theorem truth (c : Concept) : ∀ x : Dom bm G,
    ((⟨c, false⟩ : SC) ∈ G.label x.1 → (canon bm T.rias T.trans G).sat c x) ∧
    ((⟨c, true⟩ : SC) ∈ G.label x.1 → ¬ (canon bm T.rias T.trans G).sat c x) := by
  have nib : ∀ x : Dom bm G, ¬ G.IndBlocked bm x.1 := fun x =>
    not_indBlocked_of_not_blocked x.2.2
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
        obtain ⟨z, hrel, hz⟩ := ex_case hI hC x h (f := ⟨c, false⟩) (r := r) rfl
        exact ⟨z, (canon_rel r x z).2 (Or.inl hrel), (ih z).1 hz⟩
      · rintro h ⟨z, hrel, hz⟩
        have := all_canon hI hC hmode x z h (f := ⟨c, true⟩) (S := r) rfl ((canon_rel r x z).1 hrel)
        exact (ih z).2 this hz
  | all r c ih =>
      intro x
      constructor
      · intro h z hrel
        have := all_canon hI hC hmode x z h (f := ⟨c, false⟩) (S := r) rfl ((canon_rel r x z).1 hrel)
        exact (ih z).1 this
      · intro h hall
        obtain ⟨z, hrel, hz⟩ := ex_case hI hC x h (f := ⟨c, true⟩) (r := r) rfl
        exact (ih z).2 hz (hall z ((canon_rel r x z).2 (Or.inl hrel)))

include hI hC hcf hmode in
theorem truthSC (x : Dom bm G) {s : SC} (hs : s ∈ G.label x.1) :
    (canon bm T.rias T.trans G).satSC s x := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (truth hI hC hcf hmode c x).1 hs
  · simpa using (truth hI hC hcf hmode c x).2 hs

include hI hC hcf hmode in
/-- The folded canonical interpretation satisfies the positively triggered
rules, the domain rules and the role hierarchy. -/
theorem canon_modelsPosTerm : (canon bm T.rias T.trans G).modelsPosTerm T := by
  have hdom : ∀ δ ∈ T.domains, ∀ x z : Dom bm G, RelE bm T.rias G x.1 δ.role z.1 →
      δ.cons ∈ G.label x.1 := by
    intro δ hδ x z hrel
    rcases hrel with ⟨k, hy, hrep, r', hr', hsub⟩ | ⟨k, hy, hrep, r', hr', hsub⟩
    · exact hC.domain_mem x.2.1 (not_indBlocked_of_not_blocked x.2.2) hδ
        ⟨x.2.1, hy, Or.inl ⟨k, rfl, r', hr', hsub⟩⟩
    · have hd := hC.domain_mem hy (not_indBlocked_child z.2.2) hδ
        ⟨hy, z.2.1, Or.inr ⟨k, rfl, r', hr', hsub⟩⟩
      have hspec := rep_spec (k := k) hI.tree z.2.2 hy
      rw [hrep] at hspec
      exact BlockMode.blocks_subset hspec.2.2.1 hd
  refine ⟨?_, ?_, ?_, fun n hn => canon_trans hn⟩
  · intro ρ hρ hpos x htrig
    apply truthSC hI hC hcf hmode x
    apply hC.rule_mem x.2.1 (not_indBlocked_of_not_blocked x.2.2) hρ
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [canon] using htrig _ ht
  · intro δ hδ x z hrel
    apply truthSC hI hC hcf hmode x
    rcases (canon_rel _ x z).1 hrel with h | ⟨R, _, hRS, ht⟩
    · exact hdom δ hδ x z h
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      exact hdom δ hδ x b (hb.mono hRS)
  · intro a ha x z hrel
    rw [canon_rel] at hrel ⊢
    exact hrel.mono (.step (.refl _) (Or.inl ha))

end Truth

/-- The root as an element of the folded model. -/
def rootDom (hT : G.Tree) : Dom bm G := ⟨[], hT.1, root_not_blocked bm G⟩

/-- **Model existence (completeness of the calculus).**  A complete,
clash-free graph reached by the algorithm has a model of the source TBox in
which the root satisfies its label and a positive named class holds at the
root exactly when it is in the root label. -/
theorem model_of_complete {O : TBox} (hF : Faithful T O) (hI : Inv cl G)
    (hC : Complete bm T cl G) (hcf : ¬ G.Clash) (hmode : bm = .equal ∨ NoBackProp T.rias G) :
    ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x : D,
      (∀ s ∈ G.label [], I.satSC s x) ∧
      (∀ a, I.sat (.atom a) x ↔ (⟨.atom a, false⟩ : SC) ∈ G.label []) := by
  refine ⟨Dom bm G, canon bm T.rias T.trans G,
    hF.complete _ _ (canon_modelsPosTerm hI hC hcf hmode), rootDom hI.tree, ?_, ?_⟩
  · intro s hs
    exact truthSC hI hC hcf hmode (rootDom hI.tree) hs
  · intro a
    rfl

end ContextCalculus.KoncludeHT
