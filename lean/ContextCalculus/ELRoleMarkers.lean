import ContextCalculus.ELCompletion
import Mathlib.Logic.Relation

/-!
# Role-chain elimination by concept markers (Rust `frontend/preprocess.rs`)

On the EL route the Rust frontend removes every role composition
`r ∘ s ⊑ t` (chains and transitivity `r ∘ r ⊑ r`) from the clause stream
(`augment_with_chains_retaining_role_axioms`) and adds marker clauses over
fresh concepts that carry the consumers `∃t.C ⊑ D` along the removed
compositions. Role inclusions `r ⊑ s` and reflexivity stay. This file models
that rewriting at the normal-form level and proves when it preserves the
classification.

* `Below O w t`: the role word `w` is below `t` by the role axioms of `O`.
* `closeI O J`: a model `J` of the rewritten ontology with every role `t`
  re-read as "some word below `t` connects the two elements".
* `entailsSub_iff_of_encoding` (framework): if every model of `O` extends to
  a model of the rewritten ontology `O'` (the markers are definable), `O'`
  keeps the concept and edge axioms, and in every model of `O'` each consumer
  of `O` fires along every word below its role (`ConsumerOK`), then `O` and
  `O'` entail the same subsumptions and are equiconsistent.
* Instances, one per Rust encoding:
  - simple roles (no composition below them): the raw consumer suffices
    (`consumerOK_simple`);
  - `transitivity_clauses` (`R(x,y) ∧ C(y) → P(x)`, `R(x,y) ∧ P(y) → P(x)`,
    `P(x) → D(x)` for a transitive `R` whose sub-roles compose only by their
    own transitivity): `consumerOK_trans`, `trans_extend`;
  - `chain_clauses` (`S(x,y) ∧ C(y) → Q(x)`, `R(x,y) ∧ Q(y) → D(x)` for a
    chain `R ∘ S ⊑ T` over simple `R`, `S`): `consumerOK_chain`,
    `chain_extend`.
  The regular role automata (`regular_role_automaton_clauses`,
  `chain_consumer_automaton_clauses`) are further marker sets; the framework
  needs exactly `ConsumerOK` from them, which is not proved here.
* `prune_vacuous_entailsSub_iff`: deleting every axiom whose body uses a role
  that no axiom produces (Rust `prune_vacuous_role_clauses`) preserves the
  classification.
-/

namespace ContextCalculus.ELRoleMarkers

open ContextCalculus.ELCompletion

variable {Con Rol : Type}

/-! ## Words below a role -/

/-- `w` is below `t`: `[t]`, closed under role inclusions, compositions and
reflexivity (the empty word). -/
inductive Below (O : Ontology Con Rol) : List Rol → Rol → Prop
  | base (r : Rol) : Below O [r] r
  | sub {w : List Rol} {r s : Rol} : Clause.nf6 r s ∈ O → Below O w r → Below O w s
  | chain {w1 w2 : List Rol} {r s t : Rol} :
      Clause.nf7 r s t ∈ O → Below O w1 r → Below O w2 s → Below O (w1 ++ w2) t
  | refl {t : Rol} : Clause.reflexive t ∈ O → Below O [] t

/-- A path spelling the word `w`. -/
def Path {D : Type} (rel : Rol → D → D → Prop) : List Rol → D → D → Prop
  | [], x, y => x = y
  | r :: w, x, y => ∃ z, rel r x z ∧ Path rel w z y

theorem path_append {D : Type} (rel : Rol → D → D → Prop) :
    ∀ (w1 w2 : List Rol) (x y : D),
      Path rel (w1 ++ w2) x y ↔ ∃ z, Path rel w1 x z ∧ Path rel w2 z y
  | [], w2, x, y => by simp [Path]
  | r :: w1, w2, x, y => by
      simp only [List.cons_append, Path]
      constructor
      · rintro ⟨z, hz, hp⟩
        obtain ⟨u, h1, h2⟩ := (path_append rel w1 w2 z y).mp hp
        exact ⟨u, ⟨z, hz, h1⟩, h2⟩
      · rintro ⟨u, ⟨z, hz, h1⟩, h2⟩
        exact ⟨z, hz, (path_append rel w1 w2 z y).mpr ⟨u, h1, h2⟩⟩

theorem path_single {D : Type} (rel : Rol → D → D → Prop) (r : Rol) (x y : D) :
    Path rel [r] x y ↔ rel r x y := by
  simp [Path]

section Semantics

variable {D : Type} {top bot : Con}

/-- In a model of `O`, a path along a word below `t` is a `t`-edge. -/
theorem below_sound {O : Ontology Con Rol} {I : Interp D Con Rol top bot} (hI : models I O) :
    ∀ {w : List Rol} {t : Rol}, Below O w t → ∀ x y, Path I.role w x y → I.role t x y := by
  intro w t hb
  induction hb with
  | base r => intro x y h; exact (path_single _ r x y).mp h
  | sub h6 _ ih => intro x y h; exact hI _ h6 x y (ih x y h)
  | chain h7 _ _ ih1 ih2 =>
      intro x y h
      obtain ⟨z, h1, h2⟩ := (path_append _ _ _ x y).mp h
      exact hI _ h7 x z y (ih1 x z h1) (ih2 z y h2)
  | refl hr => intro x y h; simp only [Path] at h; subst h; exact hI _ hr x

/-- Re-read every role as "some word below it connects the elements". -/
def closeI (O : Ontology Con Rol) (J : Interp D Con Rol top bot) : Interp D Con Rol top bot where
  concept := J.concept
  role t x y := ∃ w, Below O w t ∧ Path J.role w x y
  top_true := J.top_true
  bottom_false := J.bottom_false

/-- Concept axioms and edges: the axioms the rewriting keeps. -/
def Kept : Clause Con Rol → Prop
  | .nf1 .. | .nf2 .. | .nf3 .. | .nf5 _ => True
  | _ => False

/-- Each consumer `∃t.c ⊑ d` of `O` fires in `J` along every word below `t`. -/
def ConsumerOK (O : Ontology Con Rol) (J : Interp D Con Rol top bot) (t : Rol) (c d : Con) :
    Prop :=
  ∀ w x y, Below O w t → Path J.role w x y → J.concept c y → J.concept d x

theorem closeI_models {O O' : Ontology Con Rol} {J : Interp D Con Rol top bot}
    (hJ : models J O') (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ O')
    (hcons : ∀ t c d, Clause.nf4 t c d ∈ O → ConsumerOK O J t c d) :
    models (closeI O J) O := by
  intro cl hcl
  cases cl with
  | nf1 a b => exact hJ _ (hkeep _ hcl trivial)
  | nf2 a b c => exact hJ _ (hkeep _ hcl trivial)
  | nf5 a => exact hJ _ (hkeep _ hcl trivial)
  | nf3 a r b =>
      intro x hx
      obtain ⟨y, hy, hb⟩ := hJ _ (hkeep _ hcl trivial) x hx
      exact ⟨y, ⟨[r], Below.base r, (path_single _ r x y).mpr hy⟩, hb⟩
  | nf4 t c d =>
      rintro x ⟨y, ⟨w, hw, hp⟩, hc⟩
      exact hcons t c d hcl w x y hw hp hc
  | nf6 r s =>
      rintro x y ⟨w, hw, hp⟩
      exact ⟨w, Below.sub hcl hw, hp⟩
  | nf7 r s t =>
      rintro x y z ⟨w1, hw1, hp1⟩ ⟨w2, hw2, hp2⟩
      exact ⟨w1 ++ w2, Below.chain hcl hw1 hw2, (path_append _ _ _ x z).mpr ⟨y, hp1, hp2⟩⟩
  | reflexive t =>
      intro x
      exact ⟨[], Below.refl hcl, rfl⟩

/-- Definable markers: every model of `O` extends to a model of `O'` that
agrees on the concepts in `keep`. -/
def Extends (O O' : Ontology Con Rol) (keep : Con → Prop) : Prop :=
  ∀ {D : Type} (I : Interp D Con Rol top bot), models I O →
    ∃ I' : Interp D Con Rol top bot, models I' O' ∧ ∀ k, keep k → ∀ x, I'.concept k x ↔ I.concept k x

/-- Every consumer of `O` fires along every word below its role, in every model
of `O'`. -/
def Covers (O O' : Ontology Con Rol) : Prop :=
  ∀ {D : Type} (J : Interp D Con Rol top bot), models J O' →
    ∀ t c d, Clause.nf4 t c d ∈ O → ConsumerOK O J t c d

end Semantics

/-- **Framework theorem.** A rewriting that keeps the concept axioms and
edges, whose markers are definable, and whose markers cover every consumer
preserves the subsumptions between kept concepts. -/
theorem entailsSub_iff_of_encoding {top bot : Con} {O O' : Ontology Con Rol}
    {keep : Con → Prop} (hext : Extends (top := top) (bot := bot) O O' keep)
    (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ O') (hcov : Covers (top := top) (bot := bot) O O')
    {a b : Con} (ha : keep a) (hb : keep b) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot) O' a b := by
  constructor
  · intro h D J hJ x hx
    exact h (closeI O J) (closeI_models hJ hkeep (hcov J hJ)) x hx
  · intro h D I hI x hx
    obtain ⟨I', hI', hagree⟩ := hext I hI
    exact (hagree b hb x).mp (h I' hI' x ((hagree a ha x).mpr hx))

/-- The rewriting is equiconsistent under the same conditions. -/
theorem unsat_iff_of_encoding {top bot : Con} {O O' : Ontology Con Rol}
    {keep : Con → Prop} (hext : Extends (top := top) (bot := bot) O O' keep)
    (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ O') (hcov : Covers (top := top) (bot := bot) O O') :
    Unsatisfiable (top := top) (bottom := bot) O ↔
      Unsatisfiable (top := top) (bottom := bot) O' := by
  constructor
  · intro h D _ J hJ
    exact h (closeI O J) (closeI_models hJ hkeep (hcov J hJ))
  · intro h D _ I hI
    obtain ⟨I', hI', _⟩ := hext I hI
    exact h I' hI'

/-! ## Role-inclusion closure and simple roles -/

/-- `r ⊑* t` through the role inclusions of `O`. -/
inductive SubStar (O : Ontology Con Rol) : Rol → Rol → Prop
  | refl (r : Rol) : SubStar O r r
  | step {r s t : Rol} : Clause.nf6 r s ∈ O → SubStar O s t → SubStar O r t

theorem SubStar.trans {O : Ontology Con Rol} {r s t : Rol} (h1 : SubStar O r s)
    (h2 : SubStar O s t) : SubStar O r t := by
  induction h1 with
  | refl => exact h2
  | step h6 _ ih => exact SubStar.step h6 (ih h2)

/-- No composition has a super-role below `t`. -/
def Simple (O : Ontology Con Rol) (t : Rol) : Prop :=
  ∀ r s u, Clause.nf7 r s u ∈ O → ¬ SubStar O u t

/-- The words below a role without compositions: one sub-role letter, or the
empty word through a reflexive sub-role. -/
def SimpleWord (O : Ontology Con Rol) (t : Rol) (w : List Rol) : Prop :=
  (∃ r, w = [r] ∧ SubStar O r t) ∨ (w = [] ∧ ∃ s, Clause.reflexive s ∈ O ∧ SubStar O s t)

theorem simple_below {O : Ontology Con Rol} {t : Rol} (hs : Simple O t) :
    ∀ {w : List Rol} {t' : Rol}, Below O w t' → SubStar O t' t → SimpleWord O t w := by
  intro w t' hb
  induction hb with
  | base r => intro h; exact Or.inl ⟨r, rfl, h⟩
  | sub h6 _ ih => intro h; exact ih (SubStar.step h6 h)
  | chain h7 _ _ _ _ => intro h; exact absurd h (hs _ _ _ h7)
  | refl hr => intro h; exact Or.inr ⟨rfl, _, hr, h⟩

section Instances

variable {D : Type} {top bot : Con} {O O' : Ontology Con Rol} {J : Interp D Con Rol top bot}

theorem role_of_subStar (hJ : models J O') (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    {r t : Rol} (h : SubStar O r t) : ∀ x y, J.role r x y → J.role t x y := by
  induction h with
  | refl => exact fun _ _ h => h
  | step h6' _ ih => exact fun x y h => ih x y (hJ _ (h6 _ _ h6') x y h)

theorem role_of_simpleWord (hJ : models J O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O')
    {t : Rol} {w : List Rol} (hw : SimpleWord O t w) :
    ∀ x y, Path J.role w x y → J.role t x y := by
  intro x y hp
  rcases hw with ⟨r, rfl, hr⟩ | ⟨rfl, s, hs, hst⟩
  · exact role_of_subStar hJ h6 hr x y ((path_single _ r x y).mp hp)
  · simp only [Path] at hp
    subst hp
    exact role_of_subStar hJ h6 hst x x (hJ _ (hrefl s hs) x)

/-- **Simple roles.** For a role without compositions below it, the raw
consumer (kept by Rust) covers every word. -/
theorem consumerOK_simple (hJ : models J O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O')
    {t : Rol} {c d : Con} (hs : Simple O t) (h4 : Clause.nf4 t c d ∈ O') :
    ConsumerOK O J t c d := by
  intro w x y hb hp hc
  exact hJ _ h4 x ⟨y, role_of_simpleWord hJ h6 hrefl (simple_below hs hb (SubStar.refl t)) x y hp,
    hc⟩

/-! ### Transitivity (`transitivity_clauses`) -/

/-- Every composition whose super-role is below `R` is the transitivity axiom
of that super-role. -/
def TransOnlyBelow (O : Ontology Con Rol) (R : Rol) : Prop :=
  ∀ r s u, Clause.nf7 r s u ∈ O → SubStar O u R → r = u ∧ s = u

theorem trans_below {R : Rol} (ht : TransOnlyBelow O R) :
    ∀ {w : List Rol} {t' : Rol}, Below O w t' → SubStar O t' R →
      (∀ r ∈ w, SubStar O r R) ∧ (w = [] → ∃ s, Clause.reflexive s ∈ O ∧ SubStar O s R) := by
  intro w t' hb
  induction hb with
  | base r => intro h; exact ⟨by simpa using h, by simp⟩
  | sub h6 _ ih => intro h; exact ih (SubStar.step h6 h)
  | chain h7 _ _ ih1 ih2 =>
      intro h
      obtain ⟨rfl, rfl⟩ := ht _ _ _ h7 h
      obtain ⟨l1, e1⟩ := ih1 h
      obtain ⟨l2, _⟩ := ih2 h
      refine ⟨fun r hr => ?_, fun he => e1 (List.append_eq_nil_iff.mp he).1⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact l1 r hr
      · exact l2 r hr
  | refl hr => intro h; exact ⟨by simp, fun _ => ⟨_, hr, h⟩⟩

theorem transGen_of_path (hJ : models J O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O') {R : Rol} :
    ∀ (w : List Rol) (x y : D), w ≠ [] → (∀ r ∈ w, SubStar O r R) → Path J.role w x y →
      Relation.TransGen (J.role R) x y
  | [], _, _, h, _, _ => absurd rfl h
  | [r], x, y, _, hl, hp =>
      Relation.TransGen.single
        (role_of_subStar hJ h6 (hl r (by simp)) x y ((path_single _ r x y).mp hp))
  | r :: r' :: w, x, y, _, hl, hp => by
      obtain ⟨z, hz, hp'⟩ := hp
      exact Relation.TransGen.head (role_of_subStar hJ h6 (hl r (by simp)) x z hz)
        (transGen_of_path hJ h6 (r' :: w) z y (by simp)
          (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hp')

/-- **Transitivity markers are complete.** With the three marker clauses of
`transitivity_clauses` in `O'`, the consumer `∃R.c ⊑ d` fires along every
word below `R`. -/
theorem consumerOK_trans (hJ : models J O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O')
    {R : Rol} {c d p : Con} (ht : TransOnlyBelow O R)
    (m1 : Clause.nf4 R c p ∈ O') (m2 : Clause.nf4 R p p ∈ O') (m3 : Clause.nf1 p d ∈ O') :
    ConsumerOK O J R c d := by
  intro w x y hb hp hc
  obtain ⟨hl, he⟩ := trans_below ht hb (SubStar.refl R)
  have hT : Relation.TransGen (J.role R) x y := by
    by_cases hw : w = []
    · subst hw
      simp only [Path] at hp
      subst hp
      obtain ⟨s, hs, hsR⟩ := he rfl
      exact Relation.TransGen.single (role_of_subStar hJ h6 hsR x x (hJ _ (hrefl s hs) x))
    · exact transGen_of_path hJ h6 w x y hw hl hp
  have hP : J.concept p x := by
    clear hp hb hl he
    induction hT using Relation.TransGen.head_induction_on with
    | single h => exact hJ _ m1 _ ⟨_, h, hc⟩
    | head h _ ih => exact hJ _ m2 _ ⟨_, h, ih⟩
  exact hJ _ m3 x hP

/-! ### One-level chains (`chain_clauses`) -/

/-- Every composition whose super-role is below `T` has simple components
and its two marker clauses `∃s.c ⊑ q`, `∃r.q ⊑ d` in `O'`. -/
def ChainsCovered (O O' : Ontology Con Rol) (T : Rol) (c d : Con) : Prop :=
  ∀ r s u, Clause.nf7 r s u ∈ O → SubStar O u T →
    Simple O r ∧ Simple O s ∧ ∃ q, Clause.nf4 s c q ∈ O' ∧ Clause.nf4 r q d ∈ O'

theorem chain_below {T : Rol} {c d : Con} (hch : ChainsCovered O O' T c d) :
    ∀ {w : List Rol} {t' : Rol}, Below O w t' → SubStar O t' T →
      SimpleWord O T w ∨ ∃ r s u w1 w2, Clause.nf7 r s u ∈ O ∧ SubStar O u T ∧
        w = w1 ++ w2 ∧ SimpleWord O r w1 ∧ SimpleWord O s w2 := by
  intro w t' hb
  induction hb with
  | base r => intro h; exact Or.inl (Or.inl ⟨r, rfl, h⟩)
  | sub h6 _ ih => intro h; exact ih (SubStar.step h6 h)
  | @chain w1 w2 r s u h7 hb1 hb2 _ _ =>
      intro h
      obtain ⟨hr, hs, _⟩ := hch _ _ _ h7 h
      exact Or.inr ⟨r, s, u, w1, w2, h7, h, rfl, simple_below hr hb1 (SubStar.refl r),
        simple_below hs hb2 (SubStar.refl s)⟩
  | refl hr => intro h; exact Or.inl (Or.inr ⟨rfl, _, hr, h⟩)

/-- **Chain markers are complete.** With the raw consumer and the marker
clauses of `chain_clauses` in `O'`, the consumer `∃T.c ⊑ d` fires along every
word below `T`. -/
theorem consumerOK_chain (hJ : models J O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O')
    {T : Rol} {c d : Con} (hch : ChainsCovered O O' T c d) (h4 : Clause.nf4 T c d ∈ O') :
    ConsumerOK O J T c d := by
  intro w x y hb hp hc
  rcases chain_below hch hb (SubStar.refl T) with hw | ⟨r, s, u, w1, w2, h7, hu, rfl, hw1, hw2⟩
  · exact hJ _ h4 x ⟨y, role_of_simpleWord hJ h6 hrefl hw x y hp, hc⟩
  · obtain ⟨_, _, q, mq1, mq2⟩ := hch _ _ _ h7 hu
    obtain ⟨z, hp1, hp2⟩ := (path_append _ _ _ x y).mp hp
    have hq : J.concept q z :=
      hJ _ mq1 z ⟨y, role_of_simpleWord hJ h6 hrefl hw2 z y hp2, hc⟩
    exact hJ _ mq2 x ⟨z, role_of_simpleWord hJ h6 hrefl hw1 x z hp1, hq⟩

end Instances

/-! ## Definability of the markers -/

section Extension

variable {D : Type} {top bot : Con} [DecidableEq Con]

/-- Re-interpret one concept. -/
def setConcept (I : Interp D Con Rol top bot) (p : Con) (S : D → Prop) (hpt : p ≠ top)
    (hpb : p ≠ bot) : Interp D Con Rol top bot where
  concept k x := if k = p then S x else I.concept k x
  role := I.role
  top_true x := by simp [Ne.symm hpt, I.top_true x]
  bottom_false x := by simp [Ne.symm hpb, I.bottom_false x]

/-- Concepts of one axiom. -/
def clauseConcepts : Clause Con Rol → List Con
  | .nf1 a b => [a, b]
  | .nf2 a b c => [a, b, c]
  | .nf3 a _ b => [a, b]
  | .nf4 _ b c => [b, c]
  | .nf5 a => [a]
  | _ => []

theorem sat_setConcept (I : Interp D Con Rol top bot) {p : Con} (S : D → Prop) (hpt : p ≠ top)
    (hpb : p ≠ bot) {cl : Clause Con Rol} (hp : p ∉ clauseConcepts cl) :
    satClause (setConcept I p S hpt hpb) cl ↔ satClause I cl := by
  have hne : ∀ k ∈ clauseConcepts cl, k ≠ p := fun k hk h => hp (h ▸ hk)
  cases cl <;> simp_all [satClause, setConcept, clauseConcepts]

/-- **Transitivity markers are definable**: `p := ∃R.c` for a transitive `R`
with consumer `∃R.c ⊑ d`. -/
theorem trans_extend {O : Ontology Con Rol} (I : Interp D Con Rol top bot) (hI : models I O)
    {R : Rol} {c d p : Con} (htr : Clause.nf7 R R R ∈ O) (h4 : Clause.nf4 R c d ∈ O)
    (hpt : p ≠ top) (hpb : p ≠ bot) (hpc : p ≠ c) (hpd : p ≠ d)
    (hfresh : ∀ cl ∈ O, p ∉ clauseConcepts cl) :
    let I' := setConcept I p (fun x => ∃ y, I.role R x y ∧ I.concept c y) hpt hpb
    models I' O ∧ satClause I' (.nf4 R c p) ∧ satClause I' (.nf4 R p p) ∧
      satClause I' (.nf1 p d) := by
  intro I'
  refine ⟨fun cl hcl => (sat_setConcept I _ hpt hpb (hfresh cl hcl)).mpr (hI cl hcl), ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, hc⟩
    simp only [I', setConcept]
    simp only [I', setConcept, if_neg (Ne.symm hpc)] at hc
    exact ⟨y, hy, hc⟩
  · rintro x ⟨y, hy, hp⟩
    simp only [I', setConcept] at hp ⊢
    obtain ⟨z, hz, hc⟩ := hp
    exact ⟨z, hI _ htr x y z hy hz, hc⟩
  · intro x hp
    simp only [I', setConcept, if_neg (Ne.symm hpd)] at hp ⊢
    exact hI _ h4 x hp

/-- **Chain markers are definable**: `q := ∃s.c` for a chain `r ∘ s ⊑ t` with
consumer `∃t.c ⊑ d`. -/
theorem chain_extend {O : Ontology Con Rol} (I : Interp D Con Rol top bot) (hI : models I O)
    {r s t : Rol} {c d q : Con} (h7 : Clause.nf7 r s t ∈ O) (h4 : Clause.nf4 t c d ∈ O)
    (hqt : q ≠ top) (hqb : q ≠ bot) (hqc : q ≠ c) (hqd : q ≠ d)
    (hfresh : ∀ cl ∈ O, q ∉ clauseConcepts cl) :
    let I' := setConcept I q (fun x => ∃ y, I.role s x y ∧ I.concept c y) hqt hqb
    models I' O ∧ satClause I' (.nf4 s c q) ∧ satClause I' (.nf4 r q d) := by
  intro I'
  refine ⟨fun cl hcl => (sat_setConcept I _ hqt hqb (hfresh cl hcl)).mpr (hI cl hcl), ?_, ?_⟩
  · rintro x ⟨y, hy, hc⟩
    simp only [I', setConcept]
    simp only [I', setConcept, if_neg (Ne.symm hqc)] at hc
    exact ⟨y, hy, hc⟩
  · rintro x ⟨y, hy, hq⟩
    simp only [I', setConcept, if_neg (Ne.symm hqd)] at hq ⊢
    obtain ⟨z, hz, hc⟩ := hq
    exact hI _ h4 x ⟨z, hI _ h7 x y z hy hz, hc⟩

/-- Drop every composition (Rust filters the raw `r ∘ s ⊑ t` clauses). -/
def isComp : Clause Con Rol → Bool
  | .nf7 .. => true
  | _ => false

/-- The transitivity rewriting for one consumer `∃R.c ⊑ d` with marker `p`. -/
def transEncode (O : Ontology Con Rol) (R : Rol) (c d p : Con) : Ontology Con Rol :=
  O.filter (fun cl => !isComp cl) ++ [.nf4 R c p, .nf4 R p p, .nf1 p d]

/-- **The transitivity rewriting preserves the classification** (one
transitive role with one consumer; every other consumer on a simple role):
dropping every composition and adding the three markers changes no
subsumption between concepts other than the marker. -/
theorem transEncode_entailsSub_iff {O : Ontology Con Rol} {R : Rol} {c d p : Con}
    (htr : Clause.nf7 R R R ∈ O) (h4 : Clause.nf4 R c d ∈ O) (hto : TransOnlyBelow O R)
    (hcons : ∀ t c' d', Clause.nf4 t c' d' ∈ O → (t = R ∧ c' = c ∧ d' = d) ∨ Simple O t)
    (hpt : p ≠ top) (hpb : p ≠ bot) (hpc : p ≠ c) (hpd : p ≠ d)
    (hfresh : ∀ cl ∈ O, p ∉ clauseConcepts cl) {a b : Con} (ha : a ≠ p) (hb : b ≠ p) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot) (transEncode O R c d p) a b := by
  have mem_keep : ∀ cl ∈ O, isComp cl = false → cl ∈ transEncode O R c d p := fun cl hcl hc =>
    List.mem_append_left _ (List.mem_filter.mpr ⟨hcl, by simp [hc]⟩)
  refine entailsSub_iff_of_encoding (keep := fun k => k ≠ p) ?_ ?_ ?_ ha hb
  · intro D I hI
    obtain ⟨hO, m1, m2, m3⟩ := trans_extend I hI htr h4 hpt hpb hpc hpd hfresh
    refine ⟨setConcept I p (fun x => ∃ y, I.role R x y ∧ I.concept c y) hpt hpb, ?_,
      fun k hk x => by simp [setConcept, hk]⟩
    intro cl hcl
    rcases List.mem_append.mp hcl with hcl | hcl
    · exact hO cl (List.mem_filter.mp hcl).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl
      · exact m1
      · exact m2
      · exact m3
  · intro cl hcl hk
    apply mem_keep cl hcl
    cases cl <;> simp_all [Kept, isComp]
  · intro D J hJ t c' d' h4'
    have h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ transEncode O R c d p :=
      fun r s h => mem_keep _ h rfl
    have hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ transEncode O R c d p :=
      fun r h => mem_keep _ h rfl
    rcases hcons t c' d' h4' with ⟨rfl, rfl, rfl⟩ | hs
    · exact consumerOK_trans (p := p) hJ h6 hrefl hto (by simp [transEncode]) (by simp [transEncode])
        (by simp [transEncode])
    · exact consumerOK_simple hJ h6 hrefl hs (mem_keep _ h4' rfl)

end Extension

/-! ## Vacuous-role pruning (`elcomplete.rs::prune_vacuous_role_clauses`) -/

section Prune

/-- The roles an axiom can produce an edge of. -/
def headRoles : Clause Con Rol → List Rol
  | .nf3 _ r _ => [r]
  | .nf6 _ s => [s]
  | .nf7 _ _ t => [t]
  | .reflexive r => [r]
  | _ => []

/-- The roles an axiom reads. -/
def bodyRoles : Clause Con Rol → List Rol
  | .nf4 r _ _ => [r]
  | .nf6 r _ => [r]
  | .nf7 r s _ => [r, s]
  | _ => []

/-- A role no axiom produces. -/
def Vacuous (O : Ontology Con Rol) (r : Rol) : Prop := ∀ cl ∈ O, r ∉ headRoles cl

/-- Delete every axiom that reads a role in `V`. -/
def prune (V : Rol → Prop) [DecidablePred V] (O : Ontology Con Rol) : Ontology Con Rol :=
  O.filter fun cl => !(bodyRoles cl).any fun r => decide (V r)

variable {D : Type} {top bot : Con}

/-- Empty every role in `V`. -/
def emptyRoles (V : Rol → Prop) (I : Interp D Con Rol top bot) : Interp D Con Rol top bot where
  concept := I.concept
  role r x y := ¬ V r ∧ I.role r x y
  top_true := I.top_true
  bottom_false := I.bottom_false

theorem prune_models {O : Ontology Con Rol} {V : Rol → Prop} [DecidablePred V]
    (hV : ∀ r, V r → Vacuous O r) {I : Interp D Con Rol top bot} (hI : models I (prune V O)) :
    models (emptyRoles V I) O := by
  intro cl hcl
  by_cases hk : (bodyRoles cl).any (fun r => decide (V r)) = true
  · -- a deleted axiom: its body reads an empty role
    obtain ⟨r, hr, hVr⟩ := List.any_eq_true.mp hk
    have hVr : V r := of_decide_eq_true hVr
    cases cl with
    | nf4 t c d =>
        simp only [bodyRoles, List.mem_singleton] at hr; subst hr
        rintro x ⟨y, ⟨hn, _⟩, _⟩; exact absurd hVr hn
    | nf6 a b =>
        simp only [bodyRoles, List.mem_singleton] at hr; subst hr
        rintro x y ⟨hn, _⟩; exact absurd hVr hn
    | nf7 a b c =>
        simp only [bodyRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rintro x y z ⟨hn, _⟩ _; exact absurd hVr hn
        · rintro x y z _ ⟨hn, _⟩; exact absurd hVr hn
    | nf1 | nf2 | nf3 | nf5 | reflexive => simp [bodyRoles] at hr
  · -- a kept axiom: it produces no empty role
    have hkept : cl ∈ prune V O := List.mem_filter.mpr ⟨hcl, by simpa using hk⟩
    have hsat := hI cl hkept
    have hnoV : ∀ r ∈ bodyRoles cl, ¬ V r := by
      intro r hr hVr
      exact hk (List.any_eq_true.mpr ⟨r, hr, decide_eq_true hVr⟩)
    have hnoH : ∀ r ∈ headRoles cl, ¬ V r := fun r hr hVr => hV r hVr cl hcl hr
    cases cl with
    | nf1 a b => exact hsat
    | nf2 a b c => exact hsat
    | nf5 a => exact hsat
    | nf3 a r b =>
        intro x hx
        obtain ⟨y, hy, hb⟩ := hsat x hx
        exact ⟨y, ⟨hnoH r (by simp [headRoles]), hy⟩, hb⟩
    | nf4 t c d =>
        rintro x ⟨y, ⟨_, hy⟩, hc⟩
        exact hsat x ⟨y, hy, hc⟩
    | nf6 a b =>
        rintro x y ⟨_, hy⟩
        exact ⟨hnoH b (by simp [headRoles]), hsat x y hy⟩
    | nf7 a b c =>
        rintro x y z ⟨_, h1⟩ ⟨_, h2⟩
        exact ⟨hnoH c (by simp [headRoles]), hsat x y z h1 h2⟩
    | reflexive r =>
        intro x
        exact ⟨hnoH r (by simp [headRoles]), hsat x⟩

/-- **Vacuous-role pruning preserves the classification**: deleting every axiom
that reads a role no axiom produces changes no subsumption and no consistency
verdict. -/
theorem prune_vacuous_entailsSub_iff {O : Ontology Con Rol} {V : Rol → Prop} [DecidablePred V]
    (hV : ∀ r, V r → Vacuous O r) (a b : Con) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot) (prune V O) a b := by
  constructor
  · intro h D I hI x hx
    exact h (emptyRoles V I) (prune_models hV hI) x hx
  · intro h D I hI x hx
    exact h I (fun cl hcl => hI cl (List.mem_filter.mp hcl).1) x hx

theorem prune_vacuous_unsat_iff {O : Ontology Con Rol} {V : Rol → Prop} [DecidablePred V]
    (hV : ∀ r, V r → Vacuous O r) :
    Unsatisfiable (top := top) (bottom := bot) O ↔
      Unsatisfiable (top := top) (bottom := bot) (prune V O) := by
  constructor
  · intro h D _ I hI
    exact h (emptyRoles V I) (prune_models hV hI)
  · intro h D _ I hI
    exact h I (fun cl hcl => hI cl (List.mem_filter.mp hcl).1)

end Prune

#print axioms entailsSub_iff_of_encoding
#print axioms unsat_iff_of_encoding
#print axioms consumerOK_simple
#print axioms consumerOK_trans
#print axioms consumerOK_chain
#print axioms trans_extend
#print axioms chain_extend
#print axioms transEncode_entailsSub_iff
#print axioms prune_vacuous_entailsSub_iff
#print axioms prune_vacuous_unsat_iff

end ContextCalculus.ELRoleMarkers
