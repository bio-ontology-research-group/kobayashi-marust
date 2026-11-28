import ContextCalculus.KoncludeHT.Certified

/-!
# Saturation: the approximate pre-pass of the port

Konclude, and the port (`saturation/`, `bridged_saturate`,
`KM_HT_SATURATION`), answers most subjects before any tableau search by
*saturation*: one shared node per seed descriptor set, deterministic rules
only, existentials linked to (possibly shared) successor nodes whose seed
holds the filler and the universal fillers propagated over the link
(Konclude's successor extensions).  The bridge reads two answers off a
saturation graph:

* a *clashed* node (`CLASHED`) answers its seed unsatisfiable;
* a *sufficient* completed node answers satisfiable with its label as the
  exact subsumer row.

This file models the saturation graph and proves both read-offs:
`clashed_unsat` (soundness of every saturation clash, with clash propagation
over existential links) and `sufficient_exact` (exactness of the label of a
node in a sufficient region).  Sufficiency is stated as explicit,
checkable conditions on the final graph (`SuffRegion`): rule saturation, a
present disjunct for every disjunction, linked existentials, forward and
backward universal propagation over links, domain concepts over links.
That the port's own sufficiency test implies them is a refinement
obligation.
-/

namespace ContextCalculus.KoncludeHT

/-- A saturation graph: node ids, seeds, labels and existential links. -/
structure SatGraph where
  nodes : Finset Nat
  seed : Nat → Finset SC
  label : Nat → Finset SC
  link : Nat → SC → Option Nat

namespace SatGraph

variable {T : Terminology} {G G' : SatGraph}

/-- The fillers a link for the existential descriptor with role `R` must
carry: the filler itself, and every universal filler (and transitive
retarget) of the source label that applies over `R`. -/
def Forced (T : Terminology) (L : Finset SC) (R : Role) (f : SC) (u : SC) : Prop :=
  u = f ∨
  (∃ t ∈ L, ∃ S g, t.allFiller = some (S, g) ∧ SubRole T.rias R S ∧ u = g) ∨
  (∃ t ∈ L, ∃ S g R', t.allFiller = some (S, g) ∧ R'.name ∈ T.trans ∧ SubRole T.rias R R' ∧
    SubRole T.rias R' S ∧ u = t.retarget R')

/-- Labels are entailed by seeds (in every model of the terminology). -/
def Sound (T : Terminology) (G : SatGraph) : Prop :=
  ∀ n ∈ G.nodes, ∀ (D : Type) (I : Interp D), I.modelsTerm T → ∀ x,
    (∀ s ∈ G.seed n, I.satSC s x) → ∀ s ∈ G.label n, I.satSC s x

/-- Every link starts at a labelled existential and goes to a node whose
seed is forced. -/
def LinkSound (T : Terminology) (G : SatGraph) : Prop :=
  ∀ n s m, G.link n s = some m → n ∈ G.nodes ∧ s ∈ G.label n ∧ m ∈ G.nodes ∧
    ∀ R f, s.exFiller = some (R, f) → ∀ u ∈ G.seed m, Forced T (G.label n) R f u

theorem Forced.mono {L L' : Finset SC} (hL : L ⊆ L') {R : Role} {f u : SC}
    (h : Forced T L R f u) : Forced T L' R f u := by
  rcases h with h | ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨t, hL ht, h⟩)
  · exact Or.inr (Or.inr ⟨t, hL ht, h⟩)

/-- A label descriptor derivable at a node by one deterministic rule. -/
def Derived (T : Terminology) (G : SatGraph) (n : Nat) (s : SC) : Prop :=
  s ∈ G.seed n ∨
  (∃ t ∈ G.label n, t.notPart = some s) ∨
  (∃ t ∈ G.label n, ∃ q, t.andParts = some (s, q) ∨ t.andParts = some (q, s)) ∨
  (∃ ρ ∈ T.rules, (∀ u ∈ ρ.trig, u ∈ G.label n) ∧ ρ.cons = s) ∨
  (∃ δ ∈ T.domains, ∃ t ∈ G.label n, ∃ R f, t.exFiller = some (R, f) ∧
    SubRole T.rias R δ.role ∧ δ.cons = s)

def addLabel (G : SatGraph) (n : Nat) (s : SC) : SatGraph where
  nodes := G.nodes
  seed := G.seed
  label := Function.update G.label n (insert s (G.label n))
  link := G.link

def addNode (G : SatGraph) (m : Nat) (sd : Finset SC) : SatGraph where
  nodes := insert m G.nodes
  seed := Function.update G.seed m sd
  label := Function.update G.label m sd
  link := Function.update G.link m (fun _ => none)

def setLink (G : SatGraph) (n : Nat) (s : SC) (m : Nat) : SatGraph where
  nodes := G.nodes
  seed := G.seed
  label := G.label
  link := Function.update G.link n (Function.update (G.link n) s (some m))

/-- One saturation step: add a derived descriptor, create a node for a seed,
or link an existential to a node whose seed is forced (Konclude's successor
creation and successor extension). -/
inductive Step (T : Terminology) (G : SatGraph) : SatGraph → Prop
  | add {n : Nat} {s : SC} : n ∈ G.nodes → Derived T G n s → Step T G (G.addLabel n s)
  | node {m : Nat} (sd : Finset SC) : m ∉ G.nodes → Step T G (G.addNode m sd)
  | link {n m : Nat} {s f : SC} {R : Role} : n ∈ G.nodes → s ∈ G.label n →
      s.exFiller = some (R, f) → m ∈ G.nodes → (∀ u ∈ G.seed m, Forced T (G.label n) R f u) →
      Step T G (G.setLink n s m)

/-- The initial saturation graph for a seed. -/
def init (S : Finset SC) : SatGraph where
  nodes := {0}
  seed _ := S
  label _ := S
  link _ _ := none

/-- Clashes, with propagation over existential links. -/
inductive Clashed (G : SatGraph) : Nat → Prop
  | local {n : Nat} {c : Concept} : (⟨c, false⟩ : SC) ∈ G.label n → (⟨c, true⟩ : SC) ∈ G.label n →
      Clashed G n
  | bottom {n : Nat} : (⟨.bottom, false⟩ : SC) ∈ G.label n → Clashed G n
  | top {n : Nat} : (⟨.top, true⟩ : SC) ∈ G.label n → Clashed G n
  | succ {n m : Nat} {s f : SC} {R : Role} : s ∈ G.label n → s.exFiller = some (R, f) →
      G.link n s = some m → Clashed G m → Clashed G n

/-! ## Soundness -/

theorem forced_sound {D : Type} (I : Interp D) (hI : I.modelsTerm T) {L : Finset SC} {x y : D}
    (hL : ∀ s ∈ L, I.satSC s x) {R : Role} {f u : SC} (hxy : I.rel R x y) (hf : I.satSC f y)
    (hu : Forced T L R f u) : I.satSC u y := by
  rcases hu with rfl | ⟨t, ht, S, g, htf, hsub, rfl⟩ | ⟨t, ht, S, g, R', htf, htr, h1, h2, rfl⟩
  · exact hf
  · exact SC.allFiller_sound I htf (hL t ht) (SubRole.sound I hI.2.2.1 hsub _ _ hxy)
  · exact SC.retarget_sound I hI.2.2.1 htf (hI.2.2.2 _ htr) h2 (hL t ht)
      (SubRole.sound I hI.2.2.1 h1 _ _ hxy)

theorem derived_sound {D : Type} (I : Interp D) (hI : I.modelsTerm T) {n : Nat} {s : SC}
    {x : D} (hseed : ∀ s ∈ G.seed n, I.satSC s x) (hL : ∀ s ∈ G.label n, I.satSC s x)
    (h : Derived T G n s) : I.satSC s x := by
  rcases h with h | ⟨t, ht, hp⟩ | ⟨t, ht, q, hp | hp⟩ | ⟨ρ, hρ, htr, rfl⟩ |
      ⟨δ, hδ, t, ht, R, f, hf, hsub, rfl⟩
  · exact hseed s h
  · exact SC.notPart_sound I hp (hL t ht)
  · exact (SC.andParts_sound I hp (hL t ht)).1
  · exact (SC.andParts_sound I hp (hL t ht)).2
  · exact hI.1 ρ hρ x fun u hu => hL u (htr u hu)
  · obtain ⟨y, hxy, _⟩ := SC.exFiller_sound I hf (hL t ht)
    exact hI.2.1 δ hδ x y (SubRole.sound I hI.2.2.1 hsub _ _ hxy)

/-- The saturation invariant: sound labels, sound links, seeds in labels. -/
structure Inv (T : Terminology) (G : SatGraph) : Prop where
  sound : G.Sound T
  links : G.LinkSound T
  seedLabel : ∀ n ∈ G.nodes, G.seed n ⊆ G.label n

theorem Inv.init (S : Finset SC) : Inv T (init S) where
  sound := by
    intro n hn D I _ x hx s hs
    exact hx s hs
  links := by
    intro n s m h
    simp [SatGraph.init] at h
  seedLabel := by
    intro n _
    exact Finset.Subset.refl _

theorem Step.inv (h : Step T G G') (hI : Inv T G) : Inv T G' := by
  cases h with
  | add hn hd =>
      rename_i n s
      simp only [addLabel]
      have hsub : ∀ k, G.label k ⊆ Function.update G.label n (insert s (G.label n)) k := by
        intro k
        by_cases hkn : k = n
        · subst hkn; simp only [Function.update_self]; exact Finset.subset_insert _ _
        · simp only [Function.update_of_ne hkn]; exact Finset.Subset.refl _
      refine ⟨?_, ?_, ?_⟩
      · intro k hk D I hT x hx u hu
        by_cases hkn : k = n
        · subst hkn
          simp only [Function.update_self, Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact derived_sound (G := G) I hT hx (hI.sound k hk D I hT x hx) hd
          · exact hI.sound k hk D I hT x hx u hu
        · simp only [Function.update_of_ne hkn] at hu
          exact hI.sound k hk D I hT x hx u hu
      · intro k t m hl
        obtain ⟨h1, h2, h3, h4⟩ := hI.links k t m hl
        exact ⟨h1, hsub k h2, h3, fun R f hf u hu => (h4 R f hf u hu).mono (hsub k)⟩
      · intro k hk
        exact (hI.seedLabel k hk).trans (hsub k)
  | node sd hm =>
      rename_i m
      simp only [addNode]
      refine ⟨?_, ?_, ?_⟩
      · intro k hk D I hT x hx u hu
        by_cases hkm : k = m
        · subst hkm
          simp only [Function.update_self] at hx hu
          exact hx u hu
        · simp only [Function.update_of_ne hkm] at hx hu
          exact hI.sound k ((Finset.mem_insert.1 hk).resolve_left hkm) D I hT x hx u hu
      · intro k t m' hl
        by_cases hkm : k = m
        · subst hkm; simp at hl
        · simp only [Function.update_of_ne hkm] at hl
          obtain ⟨h1, h2, h3, h4⟩ := hI.links k t m' hl
          have hm' : m' ≠ m := fun h => hm (h ▸ h3)
          refine ⟨Finset.mem_insert_of_mem h1, ?_, Finset.mem_insert_of_mem h3, ?_⟩
          · simpa [Function.update_of_ne hkm] using h2
          · intro R f hf u hu
            simp only [Function.update_of_ne hm', Function.update_of_ne hkm] at hu ⊢
            exact h4 R f hf u hu
      · intro k hk
        by_cases hkm : k = m
        · subst hkm; simp
        · simp only [Function.update_of_ne hkm]
          exact hI.seedLabel k ((Finset.mem_insert.1 hk).resolve_left hkm)
  | link hn hs hf hm hforced =>
      rename_i n m s f R
      simp only [setLink]
      refine ⟨hI.sound, ?_, hI.seedLabel⟩
      intro k t m' hl
      by_cases hkn : k = n
      · subst hkn
        by_cases hts : t = s
        · subst hts
          simp only [Function.update_self, Option.some.injEq] at hl
          subst hl
          refine ⟨hn, hs, hm, fun R' f' hf' u hu => ?_⟩
          rw [hf] at hf'
          cases hf'
          exact hforced u hu
        · simp only [Function.update_self, Function.update_of_ne hts] at hl
          exact hI.links k t m' hl
      · simp only [Function.update_of_ne hkn] at hl
        exact hI.links k t m' hl

abbrev Reach (T : Terminology) : SatGraph → SatGraph → Prop := Relation.ReflTransGen (Step T)

theorem Reach.inv (h : Reach T G G') (hI : Inv T G) : Inv T G' := by
  induction h with
  | refl => exact hI
  | tail _ hs ih => exact hs.inv ih

/-- **Saturation clashes are sound** (with clash propagation over links). -/
theorem clashed_sound (hI : Inv T G) {n : Nat} (h : Clashed G n) (hn : n ∈ G.nodes)
    {D : Type} (I : Interp D) (hT : I.modelsTerm T) (x : D) :
    ¬ ∀ s ∈ G.seed n, I.satSC s x := by
  induction h generalizing x with
  | «local» h1 h2 =>
      intro hx
      have a := hI.sound _ hn D I hT x hx _ h1
      have b := hI.sound _ hn D I hT x hx _ h2
      simp at a b; exact b a
  | bottom h1 =>
      intro hx
      have := hI.sound _ hn D I hT x hx _ h1
      simp [Interp.sat] at this
  | top h1 =>
      intro hx
      have := hI.sound _ hn D I hT x hx _ h1
      simp [Interp.sat] at this
  | succ hs hf hl _ ih =>
      intro hx
      obtain ⟨_, _, hm, hforced⟩ := hI.links _ _ _ hl
      have hL := hI.sound _ hn D I hT x hx
      obtain ⟨y, hxy, hfy⟩ := SC.exFiller_sound I hf (hL _ hs)
      exact ih hm y fun u hu => forced_sound I hT hL hxy hfy (hforced _ _ hf u hu)

/-- **The `CLASHED` read-off.**  A clashed node of a saturation graph reached
from the initial graph of `S` proves its seed unsatisfiable w.r.t. every TBox
the terminology is faithful to. -/
theorem clashed_unsat {O : TBox} (hF : Faithful T O) {S : Finset SC}
    (hr : Reach T (init S) G) {n : Nat} (hn : n ∈ G.nodes) (h : Clashed G n) :
    ¬ ∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ G.seed n, I.satSC s x := by
  rintro ⟨D, I, hO, x, hx⟩
  exact clashed_sound (hr.inv (Inv.init S)) h hn I (hF.sound D I hO) x hx

/-- Labels are entailed by seeds: every positive named class in the label of
a node is an entailed subsumer of the seed. -/
theorem label_sound {O : TBox} (hF : Faithful T O) {S : Finset SC}
    (hr : Reach T (init S) G) {n : Nat} (hn : n ∈ G.nodes) {s : SC} (hs : s ∈ G.label n)
    {D : Type} (I : Interp D) (hO : I.modelsTBox O) (x : D)
    (hx : ∀ s ∈ G.seed n, I.satSC s x) : I.satSC s x :=
  (hr.inv (Inv.init S)).sound n hn D I (hF.sound D I hO) x hx s hs

/-! ## The sufficient read-off -/

/-- Edges of the saturation model: an existential link, read in either
direction. -/
def SRel (T : Terminology) (G : SatGraph) (m : Nat) (r : Role) (m' : Nat) : Prop :=
  (∃ t ∈ G.label m, ∃ R f, t.exFiller = some (R, f) ∧ G.link m t = some m' ∧
      SubRole T.rias R r) ∨
  (∃ t ∈ G.label m', ∃ R f, t.exFiller = some (R, f) ∧ G.link m' t = some m ∧
      SubRole T.rias R.inverse r)

theorem SRel.symm {m m' : Nat} {r : Role} : SRel T G m r m' ↔ SRel T G m' r.inverse m := by
  unfold SRel
  constructor
  · rintro (⟨t, h1, R, f, h2, h3, h4⟩ | ⟨t, h1, R, f, h2, h3, h4⟩)
    · exact Or.inr ⟨t, h1, R, f, h2, h3, h4.inverse⟩
    · exact Or.inl ⟨t, h1, R, f, h2, h3, by simpa using h4.inverse⟩
  · rintro (⟨t, h1, R, f, h2, h3, h4⟩ | ⟨t, h1, R, f, h2, h3, h4⟩)
    · exact Or.inr ⟨t, h1, R, f, h2, h3, by simpa using h4.inverse⟩
    · exact Or.inl ⟨t, h1, R, f, h2, h3, by simpa using h4.inverse⟩

theorem SRel.mono {m m' : Nat} {r s : Role} (hrs : SubRole T.rias r s) (h : SRel T G m r m') :
    SRel T G m s m' := by
  rcases h with ⟨t, h1, R, f, h2, h3, h4⟩ | ⟨t, h1, R, f, h2, h3, h4⟩
  · exact Or.inl ⟨t, h1, R, f, h2, h3, h4.trans hrs⟩
  · exact Or.inr ⟨t, h1, R, f, h2, h3, h4.trans hrs⟩

/-- A *sufficient region*: a set of nodes closed under existential links on
which every rule is saturated without branching.  `fwd` covers forward
universal propagation over a link and, read over the reversed link,
backward propagation; `dom` covers domain concepts in both directions. -/
structure SuffRegion (T : Terminology) (G : SatGraph) (P : Nat → Prop) : Prop where
  clash : ∀ m, P m → (∀ c, ¬ ((⟨c, false⟩ : SC) ∈ G.label m ∧ (⟨c, true⟩ : SC) ∈ G.label m)) ∧
    (⟨.bottom, false⟩ : SC) ∉ G.label m ∧ (⟨.top, true⟩ : SC) ∉ G.label m
  not : ∀ m, P m → ∀ t ∈ G.label m, ∀ p, t.notPart = some p → p ∈ G.label m
  and : ∀ m, P m → ∀ t ∈ G.label m, ∀ p q, t.andParts = some (p, q) →
    p ∈ G.label m ∧ q ∈ G.label m
  or : ∀ m, P m → ∀ t ∈ G.label m, ∀ p q, t.orParts = some (p, q) →
    p ∈ G.label m ∨ q ∈ G.label m
  rule : ∀ m, P m → ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ u ∈ ρ.trig, u ∈ G.label m) →
    ρ.cons ∈ G.label m
  ex : ∀ m, P m → ∀ t ∈ G.label m, ∀ R f, t.exFiller = some (R, f) →
    ∃ m', G.link m t = some m' ∧ P m' ∧ f ∈ G.label m'
  fwd : ∀ m m' r, P m → P m' → SRel T G m r m' → ∀ u ∈ G.label m, ∀ S g,
    u.allFiller = some (S, g) → SubRole T.rias r S →
    g ∈ G.label m' ∧ (r.name ∈ T.trans → u.retarget r ∈ G.label m')
  dom : ∀ m m', P m → P m' → ∀ δ ∈ T.domains, SRel T G m δ.role m' → δ.cons ∈ G.label m

/-- Domain of the saturation model. -/
def SDom (P : Nat → Prop) : Type := {m : Nat // P m}

/-- Roles of the saturation model: links, plus transitive closures over
transitive subroles. -/
def SCanonRel (T : Terminology) (G : SatGraph) (P : Nat → Prop) (x : SDom P) (r : Role)
    (z : SDom P) : Prop :=
  SRel T G x.1 r z.1 ∨ ∃ R : Role, R.name ∈ T.trans ∧ SubRole T.rias R r ∧
    Relation.TransGen (fun u v : SDom P => SRel T G u.1 R v.1) x z

def scanon (T : Terminology) (G : SatGraph) (P : Nat → Prop) : Interp (SDom P) where
  atom a x := (⟨.atom a, false⟩ : SC) ∈ G.label x.1
  role n x z := SCanonRel T G P x ⟨n, false⟩ z

variable {P : Nat → Prop}

theorem SCanonRel.mono {x z : SDom P} {r s : Role} (hrs : SubRole T.rias r s)
    (h : SCanonRel T G P x r z) : SCanonRel T G P x s z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (h.mono hrs)
  · exact Or.inr ⟨R, hR, hsub.trans hrs, ht⟩

theorem SCanonRel.swap {x z : SDom P} {r : Role} (h : SCanonRel T G P z r x) :
    SCanonRel T G P x r.inverse z := by
  rcases h with h | ⟨R, hR, hsub, ht⟩
  · exact Or.inl (SRel.symm.1 h)
  · refine Or.inr ⟨R.inverse, by simpa using hR, hsub.inverse, ?_⟩
    clear hsub hR
    induction ht with
    | single h => exact .single (SRel.symm.1 h)
    | tail _ h ih => exact Relation.TransGen.head (SRel.symm.1 h) ih

theorem scanon_rel (r : Role) (x z : SDom P) :
    (scanon T G P).rel r x z ↔ SCanonRel T G P x r z := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [Interp.rel, scanon]
  · simp only [Interp.rel, scanon, if_true]
    constructor
    · intro h; simpa [Role.inverse] using h.swap
    · intro h; simpa [Role.inverse] using h.swap

theorem scanon_trans {n : Nat} (hn : n ∈ T.trans) : (scanon T G P).TransRole n := by
  intro x y z h1 h2
  have toT : ∀ {u v : SDom P}, SCanonRel T G P u ⟨n, false⟩ v →
      Relation.TransGen (fun u v : SDom P => SRel T G u.1 ⟨n, false⟩ v.1) u v := by
    intro u v h
    rcases h with h | ⟨R, _, hsub, ht⟩
    · exact .single h
    · exact Relation.TransGen.mono (fun a b h => SRel.mono hsub h) ht
  exact Or.inr ⟨⟨n, false⟩, hn, .refl _, (toT h1).trans (toT h2)⟩

section SuffTruth

variable (hP : SuffRegion T G P)
include hP

theorem s_all_canon (x z : SDom P) {u g : SC} {S : Role} (hu : u ∈ G.label x.1)
    (hg : u.allFiller = some (S, g)) (hrel : SCanonRel T G P x S z) : g ∈ G.label z.1 := by
  rcases hrel with h | ⟨R, htr, hRS, ht⟩
  · exact (hP.fwd _ _ _ x.2 z.2 h u hu S g hg (.refl _)).1
  · have key : ∀ v, Relation.TransGen (fun u v : SDom P => SRel T G u.1 R v.1) x v →
        u.retarget R ∈ G.label v.1 ∧ g ∈ G.label v.1 := by
      intro v hv
      induction hv with
      | single h =>
          rename_i b
          have := hP.fwd _ _ _ x.2 b.2 h u hu S g hg hRS
          exact ⟨this.2 htr, this.1⟩
      | tail _ h ih =>
          rename_i b c _
          have hg' := SC.allFiller_retarget hg R
          have := hP.fwd _ _ _ b.2 c.2 h _ ih.1 R g hg' (.refl _)
          refine ⟨?_, this.1⟩
          have h2 := this.2 htr
          rwa [SC.retarget_retarget hg] at h2
    exact (key z ht).2

theorem s_ex_case (x : SDom P) {t f : SC} {R : Role} (ht : t ∈ G.label x.1)
    (hf : t.exFiller = some (R, f)) :
    ∃ z : SDom P, SRel T G x.1 R z.1 ∧ f ∈ G.label z.1 := by
  obtain ⟨m', hl, hm', hfm⟩ := hP.ex _ x.2 t ht R f hf
  exact ⟨⟨m', hm'⟩, Or.inl ⟨t, ht, R, f, hf, hl, .refl _⟩, hfm⟩

theorem s_truth (c : Concept) : ∀ x : SDom P,
    ((⟨c, false⟩ : SC) ∈ G.label x.1 → (scanon T G P).sat c x) ∧
    ((⟨c, true⟩ : SC) ∈ G.label x.1 → ¬ (scanon T G P).sat c x) := by
  induction c with
  | top =>
      intro x
      exact ⟨fun _ => trivial, fun h _ => (hP.clash _ x.2).2.2 h⟩
  | bottom =>
      intro x
      exact ⟨fun h => (hP.clash _ x.2).2.1 h, fun _ h => h⟩
  | atom a =>
      intro x
      exact ⟨fun h => h, fun h h' => (hP.clash _ x.2).1 _ ⟨h', h⟩⟩
  | not c ih =>
      intro x
      constructor
      · intro h hs
        exact (ih x).2 (hP.not _ x.2 _ h ⟨c, true⟩ rfl) hs
      · intro h hs
        exact hs ((ih x).1 (hP.not _ x.2 _ h ⟨c, false⟩ rfl))
  | and c d ihc ihd =>
      intro x
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hP.and _ x.2 _ h ⟨c, false⟩ ⟨d, false⟩ rfl
        exact ⟨(ihc x).1 h1, (ihd x).1 h2⟩
      · intro h hs
        rcases hP.or _ x.2 _ h ⟨c, true⟩ ⟨d, true⟩ rfl with h1 | h1
        · exact (ihc x).2 h1 hs.1
        · exact (ihd x).2 h1 hs.2
  | or c d ihc ihd =>
      intro x
      constructor
      · intro h
        rcases hP.or _ x.2 _ h ⟨c, false⟩ ⟨d, false⟩ rfl with h1 | h1
        · exact Or.inl ((ihc x).1 h1)
        · exact Or.inr ((ihd x).1 h1)
      · intro h hs
        obtain ⟨h1, h2⟩ := hP.and _ x.2 _ h ⟨c, true⟩ ⟨d, true⟩ rfl
        rcases hs with hs | hs
        · exact (ihc x).2 h1 hs
        · exact (ihd x).2 h2 hs
  | some r c ih =>
      intro x
      constructor
      · intro h
        obtain ⟨z, hrel, hz⟩ := s_ex_case hP x h (f := ⟨c, false⟩) (R := r) rfl
        exact ⟨z, (scanon_rel r x z).2 (Or.inl hrel), (ih z).1 hz⟩
      · rintro h ⟨z, hrel, hz⟩
        exact (ih z).2 (s_all_canon hP x z h (g := ⟨c, true⟩) (S := r) rfl
          ((scanon_rel r x z).1 hrel)) hz
  | all r c ih =>
      intro x
      constructor
      · intro h z hrel
        exact (ih z).1 (s_all_canon hP x z h (g := ⟨c, false⟩) (S := r) rfl
          ((scanon_rel r x z).1 hrel))
      · intro h hall
        obtain ⟨z, hrel, hz⟩ := s_ex_case hP x h (f := ⟨c, true⟩) (R := r) rfl
        exact (ih z).2 hz (hall z ((scanon_rel r x z).2 (Or.inl hrel)))

theorem s_truthSC (x : SDom P) {s : SC} (hs : s ∈ G.label x.1) : (scanon T G P).satSC s x := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (s_truth hP c x).1 hs
  · simpa using (s_truth hP c x).2 hs

theorem scanon_modelsPosTerm : (scanon T G P).modelsPosTerm T := by
  refine ⟨?_, ?_, ?_, fun n hn => scanon_trans hn⟩
  · intro ρ hρ hpos x htrig
    apply s_truthSC hP x
    apply hP.rule _ x.2 ρ hρ hpos
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [scanon] using htrig _ ht
  · intro δ hδ x z hrel
    apply s_truthSC hP x
    rcases (scanon_rel _ x z).1 hrel with h | ⟨R, _, hRS, ht⟩
    · exact hP.dom _ _ x.2 z.2 δ hδ h
    · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 ht
      exact hP.dom _ _ x.2 b.2 δ hδ (hb.mono hRS)
  · intro a ha x z hrel
    rw [scanon_rel] at hrel ⊢
    exact hrel.mono (.step (.refl _) (Or.inl ha))

end SuffTruth

/-- **The sufficient read-off.**  For a node `n` in a sufficient region of a
saturation graph reached from the initial graph of `S`, the label of `n` is
satisfiable together with the seed in a model of the source TBox, and the
positive named classes in the label are exactly the entailed named subsumers
of the seed. -/
theorem sufficient_exact {O : TBox} (hF : Faithful T O) {S : Finset SC}
    (hr : Reach T (init S) G) {n : Nat} (hn : n ∈ G.nodes) (hP : SuffRegion T G P) (hPn : P n) :
    (∃ (D : Type) (I : Interp D), I.modelsTBox O ∧ ∃ x, ∀ s ∈ G.seed n, I.satSC s x) ∧
    ∀ b, (posA b ∈ G.label n ↔
      ∀ (D : Type) (I : Interp D), I.modelsTBox O → ∀ x,
        (∀ s ∈ G.seed n, I.satSC s x) → I.sat (.atom b) x) := by
  have hinv := hr.inv (Inv.init S)
  let root : SDom P := ⟨n, hPn⟩
  have hO := hF.complete _ _ (scanon_modelsPosTerm hP)
  have hseed : ∀ s ∈ G.seed n, (scanon T G P).satSC s root :=
    fun s hs => s_truthSC hP root (hinv.seedLabel n hn hs)
  refine ⟨⟨SDom P, scanon T G P, hO, root, hseed⟩, fun b => ⟨?_, ?_⟩⟩
  · intro hb D I hOI x hx
    have := label_sound hF hr hn hb I hOI x hx
    simpa [posA] using this
  · intro h
    exact h _ (scanon T G P) hO root hseed

/-- Classification form: a sufficient node seeded with `{A}` gives the exact
subsumer row of `A`. -/
theorem sufficient_row {O : TBox} (hF : Faithful T O) {a : Nat}
    (hr : Reach T (init {posA a}) G) {n : Nat} (hn : n ∈ G.nodes) (hseed : G.seed n = {posA a})
    (hP : SuffRegion T G P) (hPn : P n) (b : Nat) :
    posA b ∈ G.label n ↔ EntailsSub O (.atom a) (.atom b) := by
  rw [(sufficient_exact hF hr hn hP hPn).2 b, hseed]
  constructor
  · intro h D I hO x hx
    exact h D I hO x (by intro s hs; simp at hs; subst hs; simpa [posA] using hx)
  · intro h D I hO x hx
    exact h D I hO x (by simpa [posA] using hx (posA a) (by simp))

/-- Classification form of the clash read-off. -/
theorem clashed_row {O : TBox} (hF : Faithful T O) {a : Nat}
    (hr : Reach T (init {posA a}) G) {n : Nat} (hn : n ∈ G.nodes)
    (h : Clashed G n) (hsub : G.seed n ⊆ {posA a}) : EntailsSub O (.atom a) .bottom := by
  intro D I hO x hx
  apply clashed_unsat hF hr hn h
  refine ⟨D, I, hO, x, fun s hs => ?_⟩
  have := hsub hs
  simp at this; subst this
  simpa [posA] using hx

end SatGraph

end ContextCalculus.KoncludeHT
