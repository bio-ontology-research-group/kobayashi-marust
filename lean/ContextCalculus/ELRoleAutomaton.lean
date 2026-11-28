import ContextCalculus.ELRoleMarkers

/-!
# Role automata as concept markers (Rust `regular_role_automaton_clauses`)

The backward role automaton of `frontend/preprocess.rs` replaces the raw
compositions below a consumer `∃t.c ⊑ d` by marker concepts `M_q`, one per
state `q` of an automaton over role letters:

* `c ⊑ M_final`                     (`C(x) → __ria__t__q1__C(x)`)
* `∃r.M_q' ⊑ M_q` per move `q -r-> q'` (`r(x,y) ∧ M_q'(y) → M_q(x)`)
* `M_q' ⊑ M_q` per ε-move `q → q'`     (`M_q'(x) → M_q(x)`)
* `M_start ⊑ d` per consumer head      (`M_0(x) → D(x)`)

`M_q` reads "some path from here spells a word accepted from `q` and ends in
`c`". This file proves, for any family of such automata, the two properties
the framework of `ELRoleMarkers` asks for:

* `gadget_consumerOK`: if the automaton accepts (modulo kept role inclusions
  and reflexivity) every word below `t`, the consumer fires along every such
  word in every model of the rewritten ontology (`ConsumerOK`);
* `family_extends`: if every word the automaton accepts is below `t`, the
  markers are definable (`Extends`): `M_q := ∃ accepting run from q to c`.

`automatonEncode_entailsSub_iff` / `_unsat_iff` combine them: dropping the
compositions and adding the marker clauses of every automaton preserves every
subsumption between non-marker concepts and the consistency verdict, given
the two language properties per automaton. Whether Rust's unfolding has these
properties is a separate question; see `docs/EL-ALGORITHM-PROOF.md`, C8.
-/

namespace ContextCalculus.ELRoleAutomaton

open ContextCalculus.ELCompletion ContextCalculus.ELRoleMarkers

variable {Con Rol : Type}

/-- An automaton over role letters with ε-moves. -/
structure NFA (Rol : Type) where
  moves : List (Nat × Rol × Nat)
  eps : List (Nat × Nat)
  start : Nat
  final : Nat

/-- Word acceptance from state `q` to state `q'`. -/
inductive Acc (A : NFA Rol) : Nat → List Rol → Nat → Prop
  | nil (q : Nat) : Acc A q [] q
  | eps {q q2 q' : Nat} {w : List Rol} : (q, q2) ∈ A.eps → Acc A q2 w q' → Acc A q w q'
  | move {q q2 q' : Nat} {r : Rol} {w : List Rol} :
      (q, r, q2) ∈ A.moves → Acc A q2 w q' → Acc A q (r :: w) q'

theorem acc_append {A : NFA Rol} {q m q' : Nat} {w1 w2 : List Rol} (h1 : Acc A q w1 m)
    (h2 : Acc A m w2 q') : Acc A q (w1 ++ w2) q' := by
  induction h1 with
  | nil => exact h2
  | eps he _ ih => exact Acc.eps he (ih h2)
  | move hm _ ih => exact Acc.move hm (ih h2)

/-- Acceptance modulo the role axioms Rust keeps: a move with letter `r` also
reads a sub-role `u ⊑* r`, or reads nothing through a reflexive sub-role. -/
inductive AccO (O : Ontology Con Rol) (A : NFA Rol) : Nat → List Rol → Nat → Prop
  | nil (q : Nat) : AccO O A q [] q
  | eps {q q2 q' : Nat} {w : List Rol} : (q, q2) ∈ A.eps → AccO O A q2 w q' → AccO O A q w q'
  | move {q q2 q' : Nat} {r u : Rol} {w : List Rol} :
      (q, r, q2) ∈ A.moves → SubStar O u r → AccO O A q2 w q' → AccO O A q (u :: w) q'
  | refl {q q2 q' : Nat} {r s : Rol} {w : List Rol} :
      (q, r, q2) ∈ A.moves → Clause.reflexive s ∈ O → SubStar O s r → AccO O A q2 w q' →
        AccO O A q w q'

theorem accO_of_acc {O : Ontology Con Rol} {A : NFA Rol} {q q' : Nat} {w : List Rol}
    (h : Acc A q w q') : AccO O A q w q' := by
  induction h with
  | nil q => exact AccO.nil q
  | eps he _ ih => exact AccO.eps he ih
  | move hm _ ih => exact AccO.move hm (SubStar.refl _) ih

theorem accO_append {O : Ontology Con Rol} {A : NFA Rol} {q m q' : Nat} {w1 w2 : List Rol}
    (h1 : AccO O A q w1 m) (h2 : AccO O A m w2 q') : AccO O A q (w1 ++ w2) q' := by
  induction h1 with
  | nil => exact h2
  | eps he _ ih => exact AccO.eps he (ih h2)
  | move hm hs _ ih => exact AccO.move hm hs (ih h2)
  | refl hm hr hs _ ih => exact AccO.refl hm hr hs (ih h2)

/-- A run of the automaton through a role structure. -/
inductive Run {D : Type} (A : NFA Rol) (rel : Rol → D → D → Prop) : Nat → D → Nat → D → Prop
  | nil (q : Nat) (x : D) : Run A rel q x q x
  | eps {q q2 q' : Nat} {x y : D} : (q, q2) ∈ A.eps → Run A rel q2 x q' y → Run A rel q x q' y
  | move {q q2 q' : Nat} {r : Rol} {x z y : D} :
      (q, r, q2) ∈ A.moves → rel r x z → Run A rel q2 z q' y → Run A rel q x q' y

/-- A run spells an accepted word along a path. -/
theorem acc_of_run {D : Type} {A : NFA Rol} {rel : Rol → D → D → Prop} {q q' : Nat} {x y : D}
    (h : Run A rel q x q' y) : ∃ w, Acc A q w q' ∧ Path rel w x y := by
  induction h with
  | nil q x => exact ⟨[], Acc.nil q, rfl⟩
  | eps he _ ih =>
      obtain ⟨w, hw, hp⟩ := ih
      exact ⟨w, Acc.eps he hw, hp⟩
  | @move q q2 q' r x z y hm hr _ ih =>
      obtain ⟨w, hw, hp⟩ := ih
      exact ⟨r :: w, Acc.move hm hw, z, hr, hp⟩

section Cover

variable {D : Type} {top bot : Con} {O O' : Ontology Con Rol} {J : Interp D Con Rol top bot}

/-- In a model of the kept role axioms, a path along a word accepted modulo
those axioms gives a run. -/
theorem run_of_accO (hJ : models J O') (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O') {A : NFA Rol}
    {q q' : Nat} {w : List Rol} (h : AccO O A q w q') :
    ∀ x y, Path J.role w x y → Run A J.role q x q' y := by
  induction h with
  | nil q => intro x y hp; simp only [Path] at hp; subst hp; exact Run.nil q x
  | eps he _ ih => intro x y hp; exact Run.eps he (ih x y hp)
  | move hm hs _ ih =>
      intro x y hp
      obtain ⟨z, hz, hp'⟩ := hp
      exact Run.move hm (role_of_subStar hJ h6 hs x z hz) (ih z y hp')
  | refl hm hr hs _ ih =>
      intro x y hp
      exact Run.move hm (role_of_subStar hJ h6 hs x x (hJ _ (hrefl _ hr) x)) (ih x y hp)

end Cover

/-! ## Marker clauses of one automaton -/

/-- One automaton for consumers `∃t.c ⊑ d`, `d ∈ ds` (Rust shares the markers
of a role and filler among all heads). -/
structure Gadget (Con Rol : Type) where
  A : NFA Rol
  t : Rol
  c : Con
  ds : List Con

/-- The marker clauses of a gadget with markers `M q`. -/
def gadgetClauses (M : Nat → Con) (g : Gadget Con Rol) : Ontology Con Rol :=
  Clause.nf1 g.c (M g.A.final) ::
    (g.A.moves.map fun m => Clause.nf4 m.2.1 (M m.2.2) (M m.1)) ++
    (g.A.eps.map fun e => Clause.nf1 (M e.2) (M e.1)) ++
    g.ds.map fun d => Clause.nf1 (M g.A.start) d

theorem final_mem (M : Nat → Con) (g : Gadget Con Rol) :
    Clause.nf1 g.c (M g.A.final) ∈ gadgetClauses M g := by
  simp [gadgetClauses]

theorem move_mem (M : Nat → Con) (g : Gadget Con Rol) {q r q2} (h : (q, r, q2) ∈ g.A.moves) :
    Clause.nf4 r (M q2) (M q) ∈ gadgetClauses M g := by
  simp only [gadgetClauses, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨_, h, rfl⟩))

theorem eps_mem (M : Nat → Con) (g : Gadget Con Rol) {q q2} (h : (q, q2) ∈ g.A.eps) :
    Clause.nf1 (M q2) (M q) ∈ gadgetClauses M g := by
  simp only [gadgetClauses, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨_, h, rfl⟩)

theorem head_mem (M : Nat → Con) (g : Gadget Con Rol) {d} (h : d ∈ g.ds) :
    Clause.nf1 (M g.A.start) d ∈ gadgetClauses M g := by
  simp only [gadgetClauses, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr ⟨_, h, rfl⟩

section Gadget

variable {D : Type} {top bot : Con} {O O' : Ontology Con Rol} {J : Interp D Con Rol top bot}

/-- Markers propagate backwards along a run that ends in the filler. -/
theorem marker_of_run {M : Nat → Con} {g : Gadget Con Rol} (hJ : models J O')
    (hg : ∀ cl ∈ gadgetClauses M g, cl ∈ O') {q q' : Nat} {x y : D}
    (h : Run g.A J.role q x q' y) : q' = g.A.final → J.concept g.c y → J.concept (M q) x := by
  induction h with
  | nil q x => intro hq hc; subst hq; exact hJ _ (hg _ (final_mem M g)) x hc
  | eps he _ ih => intro hq hc; exact hJ _ (hg _ (eps_mem M g he)) _ (ih hq hc)
  | move hm hr _ ih => intro hq hc; exact hJ _ (hg _ (move_mem M g hm)) _ ⟨_, hr, ih hq hc⟩

/-- **Completeness of an automaton encoding.** If the automaton accepts every
word below `t` (modulo the kept role inclusions and reflexivity), the
consumer `∃t.c ⊑ d` fires along every such word in every model of an
ontology containing the marker clauses. -/
theorem gadget_consumerOK {M : Nat → Con} {g : Gadget Con Rol} (hJ : models J O')
    (hg : ∀ cl ∈ gadgetClauses M g, cl ∈ O')
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ O')
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ O')
    (hcov : ∀ w, Below O w g.t → AccO O g.A g.A.start w g.A.final) {d : Con} (hd : d ∈ g.ds) :
    ConsumerOK O J g.t g.c d := by
  intro w x y hb hp hc
  have hrun := run_of_accO hJ h6 hrefl (hcov w hb) x y hp
  exact hJ _ (hg _ (head_mem M g hd)) x (marker_of_run hJ hg hrun rfl hc)

end Gadget

/-- Semantic soundness of a gadget: in every model of `O`, a run from the
start to the final state is a `t`-edge. -/
def RunSound (O : Ontology Con Rol) (g : Gadget Con Rol) : Prop :=
  ∀ {D : Type} {top bot : Con} (I : Interp D Con Rol top bot), models I O →
    ∀ x y, Run g.A I.role g.A.start x g.A.final y → I.role g.t x y

/-- Word-level soundness (every accepted word is below `t`) gives `RunSound`. -/
theorem runSound_of_words {O : Ontology Con Rol} {g : Gadget Con Rol}
    (h : ∀ w, Acc g.A g.A.start w g.A.final → Below O w g.t) : RunSound O g := by
  intro D top bot I hI x y hrun
  obtain ⟨w, hw, hp⟩ := acc_of_run hrun
  exact below_sound hI (h w hw) x y hp

/-! ## Definability of a family of automata -/

section Family

variable {ι : Type} {D : Type} {top bot : Con}

/-- The marker clauses of a family of gadgets, gadget `i` with markers `mk i`. -/
def familyClauses (mk : ι → Nat → Con) (G : ι → Gadget Con Rol) (ids : List ι) :
    Ontology Con Rol :=
  ids.flatMap fun i => gadgetClauses (mk i) (G i)

/-- Two interpretations with the same roles that agree on the concepts of a
clause satisfy it together. -/
theorem sat_congr (I I' : Interp D Con Rol top bot) (hr : ∀ r x y, I'.role r x y ↔ I.role r x y)
    {cl : Clause Con Rol} (hc : ∀ k ∈ clauseConcepts cl, ∀ x, I'.concept k x ↔ I.concept k x) :
    satClause I' cl ↔ satClause I cl := by
  cases cl <;> simp_all [satClause, clauseConcepts]

/-- The marker interpretation: `mk i q` holds at `x` iff a run of gadget `i`
from `q` leads to the filler; every other concept as in `I`. -/
def markI (unmark : Con → Option (ι × Nat)) (G : ι → Gadget Con Rol)
    (I : Interp D Con Rol top bot) (htop : unmark top = none) (hbot : unmark bot = none) :
    Interp D Con Rol top bot where
  concept k x := match unmark k with
    | some (i, q) => ∃ y, Run (G i).A I.role q x (G i).A.final y ∧ I.concept (G i).c y
    | none => I.concept k x
  role := I.role
  top_true x := by simp [htop, I.top_true x]
  bottom_false x := by simp [hbot, I.bottom_false x]

theorem markI_none {unmark : Con → Option (ι × Nat)} {G : ι → Gadget Con Rol}
    {I : Interp D Con Rol top bot} {htop hbot} {k : Con} (hk : unmark k = none) (x : D) :
    (markI unmark G I htop hbot).concept k x ↔ I.concept k x := by
  simp [markI, hk]

theorem markI_mk {mk : ι → Nat → Con} {unmark : Con → Option (ι × Nat)}
    (hmk : ∀ i q, unmark (mk i q) = some (i, q)) {G : ι → Gadget Con Rol}
    {I : Interp D Con Rol top bot} {htop hbot} (i : ι) (q : Nat) (x : D) :
    (markI unmark G I htop hbot).concept (mk i q) x ↔
      ∃ y, Run (G i).A I.role q x (G i).A.final y ∧ I.concept (G i).c y := by
  simp [markI, hmk]

/-- **Definability.** If every word a gadget accepts is below its role and
every head is a consumer of `O` (`RunSound`), the marker interpretation of a model of `O`
is a model of the base clauses (taken from `O`) and of every gadget. -/
theorem family_models {mk : ι → Nat → Con} {unmark : Con → Option (ι × Nat)}
    (hmk : ∀ i q, unmark (mk i q) = some (i, q)) {G : ι → Gadget Con Rol} {ids : List ι}
    {O base : Ontology Con Rol} (hbase : ∀ cl ∈ base, cl ∈ O)
    (hfresh : ∀ cl ∈ O, ∀ k ∈ clauseConcepts cl, unmark k = none)
    (hc : ∀ i ∈ ids, unmark (G i).c = none ∧ ∀ d ∈ (G i).ds, unmark d = none)
    (hsound : ∀ i ∈ ids, RunSound O (G i))
    (hhead : ∀ i ∈ ids, ∀ d ∈ (G i).ds, Clause.nf4 (G i).t (G i).c d ∈ O)
    (I : Interp D Con Rol top bot) (hI : models I O) (htop : unmark top = none)
    (hbot : unmark bot = none) :
    models (markI unmark G I htop hbot) (base ++ familyClauses mk G ids) := by
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · have hO := hbase cl hcl
    exact (sat_congr I (markI unmark G I htop hbot) (fun _ _ _ => Iff.rfl)
      (fun k hk x => markI_none (hfresh cl hO k hk) x)).mpr (hI cl hO)
  · obtain ⟨i, hi, hcl⟩ := List.mem_flatMap.mp hcl
    obtain ⟨hci, hdi⟩ := hc i hi
    simp only [gadgetClauses, List.mem_cons, List.mem_append, List.mem_map] at hcl
    rcases hcl with ((rfl | ⟨⟨q, r, q2⟩, hm, rfl⟩) | ⟨⟨q, q2⟩, he, rfl⟩) | ⟨d, hd, rfl⟩
    · intro x hx
      rw [markI_none hci] at hx
      exact (markI_mk hmk i _ x).mpr ⟨x, Run.nil _ x, hx⟩
    · rintro x ⟨z, hz, hq⟩
      obtain ⟨y, hrun, hy⟩ := (markI_mk hmk i q2 z).mp hq
      exact (markI_mk hmk i q x).mpr ⟨y, Run.move hm hz hrun, hy⟩
    · intro x hq
      obtain ⟨y, hrun, hy⟩ := (markI_mk hmk i q2 x).mp hq
      exact (markI_mk hmk i q x).mpr ⟨y, Run.eps he hrun, hy⟩
    · intro x hs
      obtain ⟨y, hrun, hy⟩ := (markI_mk hmk i _ x).mp hs
      have ht : I.role (G i).t x y := hsound i hi I hI x y hrun
      rw [markI_none (hdi d hd)]
      exact hI _ (hhead i hi d hd) x ⟨y, ht, hy⟩

end Family

/-! ## The encoding theorem -/

/-- **Role automata preserve the classification.** Let `O'` consist of base
clauses taken from `O` (all concept axioms, edges, role inclusions and
reflexivity axioms among them; compositions may be dropped) and the marker
clauses of a family of automata with fresh markers. Suppose every consumer
`∃t.c ⊑ d` of `O` is on a simple role and kept, or is a head of an automaton
for `t` and `c` that accepts every word below `t`; and every word an
automaton accepts is below its role, every head a consumer of `O`. Then `O`
and `O'` entail the same subsumptions between non-marker concepts. -/
theorem automatonEncode_entailsSub_iff {ι : Type} {top bot : Con} {mk : ι → Nat → Con}
    {unmark : Con → Option (ι × Nat)} (hmk : ∀ i q, unmark (mk i q) = some (i, q))
    (htop : unmark top = none) (hbot : unmark bot = none)
    {G : ι → Gadget Con Rol} {ids : List ι} {O base : Ontology Con Rol}
    (hbase : ∀ cl ∈ base, cl ∈ O)
    (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ base)
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ base)
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ base)
    (hfresh : ∀ cl ∈ O, ∀ k ∈ clauseConcepts cl, unmark k = none)
    (hc : ∀ i ∈ ids, unmark (G i).c = none ∧ ∀ d ∈ (G i).ds, unmark d = none)
    (hsound : ∀ i ∈ ids, RunSound O (G i))
    (hhead : ∀ i ∈ ids, ∀ d ∈ (G i).ds, Clause.nf4 (G i).t (G i).c d ∈ O)
    (hcons : ∀ t c d, Clause.nf4 t c d ∈ O →
      (Simple O t ∧ Clause.nf4 t c d ∈ base) ∨
        ∃ i ∈ ids, (G i).t = t ∧ (G i).c = c ∧ d ∈ (G i).ds ∧
          ∀ w, Below O w t → AccO O (G i).A (G i).A.start w (G i).A.final)
    {a b : Con} (ha : unmark a = none) (hb : unmark b = none) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot) (base ++ familyClauses mk G ids) a b := by
  have hsub : ∀ cl ∈ base, cl ∈ base ++ familyClauses mk G ids :=
    fun cl h => List.mem_append_left _ h
  refine entailsSub_iff_of_encoding (keep := fun k => unmark k = none) ?_
    (fun cl hcl hk => hsub cl (hkeep cl hcl hk)) ?_ ha hb
  · intro D I hI
    exact ⟨markI unmark G I htop hbot,
      family_models hmk hbase hfresh hc hsound hhead I hI htop hbot,
      fun k hk x => markI_none hk x⟩
  · intro D J hJ t c d h4
    have h6' := fun r s h => hsub _ (h6 r s h)
    have hrefl' := fun r h => hsub _ (hrefl r h)
    rcases hcons t c d h4 with ⟨hs, hk⟩ | ⟨i, hi, rfl, rfl, hd, hcov⟩
    · exact consumerOK_simple hJ h6' hrefl' hs (hsub _ hk)
    · exact gadget_consumerOK hJ
        (fun cl h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, h⟩)) h6' hrefl' hcov hd

/-- The automaton encoding is equiconsistent under the same conditions. -/
theorem automatonEncode_unsat_iff {ι : Type} {top bot : Con} {mk : ι → Nat → Con}
    {unmark : Con → Option (ι × Nat)} (hmk : ∀ i q, unmark (mk i q) = some (i, q))
    (htop : unmark top = none) (hbot : unmark bot = none)
    {G : ι → Gadget Con Rol} {ids : List ι} {O base : Ontology Con Rol}
    (hbase : ∀ cl ∈ base, cl ∈ O)
    (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ base)
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ base)
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ base)
    (hfresh : ∀ cl ∈ O, ∀ k ∈ clauseConcepts cl, unmark k = none)
    (hc : ∀ i ∈ ids, unmark (G i).c = none ∧ ∀ d ∈ (G i).ds, unmark d = none)
    (hsound : ∀ i ∈ ids, RunSound O (G i))
    (hhead : ∀ i ∈ ids, ∀ d ∈ (G i).ds, Clause.nf4 (G i).t (G i).c d ∈ O)
    (hcons : ∀ t c d, Clause.nf4 t c d ∈ O →
      (Simple O t ∧ Clause.nf4 t c d ∈ base) ∨
        ∃ i ∈ ids, (G i).t = t ∧ (G i).c = c ∧ d ∈ (G i).ds ∧
          ∀ w, Below O w t → AccO O (G i).A (G i).A.start w (G i).A.final) :
    Unsatisfiable (top := top) (bottom := bot) O ↔
      Unsatisfiable (top := top) (bottom := bot) (base ++ familyClauses mk G ids) := by
  have hsub : ∀ cl ∈ base, cl ∈ base ++ familyClauses mk G ids :=
    fun cl h => List.mem_append_left _ h
  refine unsat_iff_of_encoding (keep := fun k => unmark k = none) ?_
    (fun cl hcl hk => hsub cl (hkeep cl hcl hk)) ?_
  · intro D I hI
    exact ⟨markI unmark G I htop hbot,
      family_models hmk hbase hfresh hc hsound hhead I hI htop hbot,
      fun k hk x => markI_none hk x⟩
  · intro D J hJ t c d h4
    have h6' := fun r s h => hsub _ (h6 r s h)
    have hrefl' := fun r h => hsub _ (hrefl r h)
    rcases hcons t c d h4 with ⟨hs, hk⟩ | ⟨i, hi, rfl, rfl, hd, hcov⟩
    · exact consumerOK_simple hJ h6' hrefl' hs (hsub _ hk)
    · exact gadget_consumerOK hJ
        (fun cl h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, h⟩)) h6' hrefl' hcov hd

#print axioms gadget_consumerOK
#print axioms family_models
#print axioms automatonEncode_entailsSub_iff
#print axioms automatonEncode_unsat_iff

end ContextCalculus.ELRoleAutomaton
