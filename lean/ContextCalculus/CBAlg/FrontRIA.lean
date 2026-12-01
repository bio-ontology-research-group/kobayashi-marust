import ContextCalculus.CBAlg.FrontTrans

/-!
# KM's role-inclusion automata (`__ria__`): dropping the RBox loses no answer

For a consumer `Γ(x) ∧ R(x,y) ∧ ⋀C(y) → Δ(x)` over a non-simple role `R`
(a super-role of a transitive role or the target of a role chain), KM's
frontend (`frontend/preprocess.rs`, the `build` automaton and the
`__ria__R__q…` markers) emits, for an automaton with start state `0` and
final state `1`:

* `⋀C(x) → M₁(x)`;
* `S(x,y) ∧ M_{q'}(y) → M_q(x)` for every move `q -S-> q'`;
* `M_{q'}(x) → M_q(x)` for every ε-move `q → q'`;
* `Γ(x) ∧ M₀(x) → Δ(x)`;

and drops the chain and transitivity axioms, keeping the role inclusions as
clauses `S(x,y) → R(x,y)`.

Here an RBox is a list of inclusions `S ⊑ R` and of chains `S₁ ∘ S₂ ⊑ R`
(transitivity of `T` is the chain `T ∘ T ⊑ T`); `Gen Rb R` is the set of
role words that the RBox forces into `R`.  `closeR` replaces every role `R`
by the union of the paths labelled by words of `Gen Rb R`.  Proved
(`closeR_model`): if every clause of the encoded clause set has an admitted
shape (`AdmR`: body roles simple, a consumer with an automaton that accepts
every word of its role, a marker move over a non-simple role whose words
the automaton reads between the move's states, a role inclusion of the
RBox), the closure of any model of it is a model of it and of the RBox,
with the same concepts.  So over concept names the encoded clause set has
the same consequences with and without the RBox axioms
(`entails_ria_iff`, `unsat_ria_iff`).  Acceptance is modulo the told
inclusions: a move over `S` also reads a sub-role `U ⊑* S`.
-/

namespace ContextCalculus.CBAlg.FrontRIA

open ContextCalculus.CBAlg FrontTrans

variable {F Con Rol : Type} [DecidableEq Con]

/-- An RBox: inclusions `S ⊑ R` and chains `S₁ ∘ S₂ ⊑ R`. -/
structure RBox (Rol : Type) where
  sub : List (Rol × Rol)
  chain : List (Rol × Rol × Rol)

/-- The role words that the RBox forces into `R`. -/
inductive Gen (Rb : RBox Rol) : Rol → List Rol → Prop
  | base (R : Rol) : Gen Rb R [R]
  | sub {S R : Rol} {w : List Rol} : (S, R) ∈ Rb.sub → Gen Rb S w → Gen Rb R w
  | chain {S₁ S₂ R : Rol} {w₁ w₂ : List Rol} : (S₁, S₂, R) ∈ Rb.chain → Gen Rb S₁ w₁ →
      Gen Rb S₂ w₂ → Gen Rb R (w₁ ++ w₂)

/-- A simple role: the RBox forces only single letters into it. -/
def Simple (Rb : RBox Rol) (R : Rol) : Prop := ∀ w, Gen Rb R w → ∃ S, w = [S]

/-- Told sub-roles. -/
def SubR (Rb : RBox Rol) : Rol → Rol → Prop := Relation.ReflTransGen fun a b => (a, b) ∈ Rb.sub

theorem gen_ne_nil {Rb : RBox Rol} {R : Rol} {w : List Rol} (h : Gen Rb R w) : w ≠ [] := by
  induction h with
  | base => simp
  | sub _ _ ih => exact ih
  | chain _ _ _ ih₁ _ => simp [ih₁]

/-- An automaton: moves `q -S-> q'` and ε-moves `q → q'`; start `0`, final `1`. -/
structure Aut (Rol : Type) where
  moves : List (ℕ × Rol × ℕ)
  eps : List (ℕ × ℕ)

/-- Runs of the automaton on a word, a move over `S` reading any told
sub-role of `S`. -/
inductive AccW (Rb : RBox Rol) (A : Aut Rol) : ℕ → List Rol → ℕ → Prop
  | nil (q : ℕ) : AccW Rb A q [] q
  | eps {q q' q₂ : ℕ} {w : List Rol} : (q, q') ∈ A.eps → AccW Rb A q' w q₂ → AccW Rb A q w q₂
  | move {q q' q₂ : ℕ} {S U : Rol} {w : List Rol} : (q, S, q') ∈ A.moves → SubR Rb U S →
      AccW Rb A q' w q₂ → AccW Rb A q (U :: w) q₂

theorem accW_append {Rb : RBox Rol} {A : Aut Rol} {q q' q₂ : ℕ} {w₁ w₂ : List Rol}
    (h₁ : AccW Rb A q w₁ q') (h₂ : AccW Rb A q' w₂ q₂) : AccW Rb A q (w₁ ++ w₂) q₂ := by
  induction h₁ with
  | nil => exact h₂
  | eps hq _ ih => exact AccW.eps hq (ih h₂)
  | move hq hU _ ih => exact AccW.move hq hU (ih h₂)

/-- The marker clauses for the moves and ε-moves. -/
def markerMv (A : Aut Rol) (mk : ℕ → Con) : List (OClause F Con Rol) :=
  A.moves.map (fun m => ⟨[.out m.2.1 (.z 0), .cn (mk m.2.2) (.z 0)], [.cx (mk m.1)]⟩) ++
    A.eps.map (fun p => ⟨[.cx (mk p.2)], [.cx (mk p.1)]⟩)

/-- The role inclusion clause `S(x,y) → R(x,y)`. -/
def inclC (S R : Rol) : OClause F Con Rol := ⟨[.out S (.z 0)], [.out R (.z 0)]⟩

/-- The admitted clause shapes. -/
def AdmR (Rb : RBox Rol) (O : List (OClause F Con Rol)) (oc : OClause F Con Rol) : Prop :=
  -- every body role simple
  (∀ a ∈ oc.body, ∀ R, roleOf a = some R → Simple Rb R) ∨
  -- a consumer over `R` with its `__ria__` automaton
  (∃ (Gs Cs Ds : List Con) (R : Rol) (A : Aut Rol) (mk : ℕ → Con), oc = consumer Gs Cs Ds R ∧
    (∀ w, Gen Rb R w → AccW Rb A 0 w 1) ∧
    (⟨onX Cs, [.cx (mk 1)]⟩ : OClause F Con Rol) ∈ O ∧
    (∀ c ∈ (markerMv A mk : List (OClause F Con Rol)), c ∈ O) ∧
    (⟨onX Gs ++ [.cx (mk 0)], onX Ds⟩ : OClause F Con Rol) ∈ O) ∨
  -- a marker move over a role whose words the automaton reads between its states
  (∃ (S : Rol) (A : Aut Rol) (mk : ℕ → Con) (q q' : ℕ), oc = ⟨[.out S (.z 0), .cn (mk q') (.z 0)], [.cx (mk q)]⟩ ∧
    (∀ w, Gen Rb S w → AccW Rb A q w q') ∧
    (∀ c ∈ (markerMv A mk : List (OClause F Con Rol)), c ∈ O)) ∨
  -- a role inclusion of the RBox
  (∃ S R, (S, R) ∈ Rb.sub ∧ oc = inclC S R)

section Sem

variable {D : Type}

/-- Paths labelled by a word. -/
def Path (I : Interp F Con Rol D) : List Rol → D → D → Prop
  | [], d, e => d = e
  | R :: w, d, e => ∃ m, I.role R d m ∧ Path I w m e

theorem path_append (I : Interp F Con Rol D) {w₁ w₂ : List Rol} {d m e : D}
    (h₁ : Path I w₁ d m) (h₂ : Path I w₂ m e) : Path I (w₁ ++ w₂) d e := by
  induction w₁ generalizing d with
  | nil => cases h₁; exact h₂
  | cons R w ih =>
    obtain ⟨m', hR, hp⟩ := h₁
    exact ⟨m', hR, ih hp⟩

/-- `I` satisfies the RBox. -/
def RModel (I : Interp F Con Rol D) (Rb : RBox Rol) : Prop :=
  (∀ p ∈ Rb.sub, ∀ d e, I.role p.1 d e → I.role p.2 d e) ∧
    ∀ p ∈ Rb.chain, ∀ d m e, I.role p.1 d m → I.role p.2.1 m e → I.role p.2.2 d e

/-- Every role replaced by the paths of its words. -/
def closeR (Rb : RBox Rol) (I : Interp F Con Rol D) : Interp F Con Rol D :=
  ⟨I.conc, fun R d e => ∃ w, Gen Rb R w ∧ Path I w d e, I.fn⟩

variable {Rb : RBox Rol} {I : Interp F Con Rol D}

theorem closeR_rmodel : RModel (closeR Rb I) Rb := by
  refine ⟨fun p hp d e ⟨w, hw, hpw⟩ => ⟨w, Gen.sub hp hw, hpw⟩,
    fun p hp d m e ⟨w₁, h₁, hp₁⟩ ⟨w₂, h₂, hp₂⟩ => ⟨w₁ ++ w₂, Gen.chain hp h₁ h₂, path_append I hp₁ hp₂⟩⟩

theorem role_closeR_of {R : Rol} {d e : D} (h : I.role R d e) : (closeR Rb I).role R d e :=
  ⟨[R], Gen.base R, ⟨e, h, rfl⟩⟩

/-- `I` satisfies the told inclusions. -/
def SubModel (I : Interp F Con Rol D) (Rb : RBox Rol) : Prop :=
  ∀ p ∈ Rb.sub, ∀ d e, I.role p.1 d e → I.role p.2 d e

theorem subR_sem (hI : SubModel I Rb) {U S : Rol} (h : SubR Rb U S) {d e : D}
    (hU : I.role U d e) : I.role S d e := by
  induction h with
  | refl => exact hU
  | tail _ hbc ih => exact hI _ hbc d e ih

theorem gen_one (hI : SubModel I Rb) {R : Rol} {w : List Rol} (h : Gen Rb R w) :
    ∀ S, w = [S] → ∀ d e, I.role S d e → I.role R d e := by
  induction h with
  | base R => intro S hS d e he; simp only [List.cons.injEq, and_true] at hS; subst hS; exact he
  | sub hp _ ih => intro S hS d e he; exact hI _ hp d e (ih S hS d e he)
  | @chain S₁ S₂ R w₁ w₂ _ h₁ h₂ _ _ =>
    intro S hS
    have := gen_ne_nil h₁; have := gen_ne_nil h₂
    rcases w₁ with _ | ⟨a, _ | ⟨b, w₁⟩⟩
    · contradiction
    · rcases w₂ with _ | ⟨c, w₂⟩
      · contradiction
      · simp at hS
    · simp at hS

theorem role_closeR_simple (hI : SubModel I Rb) {R : Rol} (hs : Simple Rb R) {d e : D} :
    (closeR Rb I).role R d e ↔ I.role R d e := by
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨S, rfl⟩ := hs w hw
    obtain ⟨m, hm, rfl⟩ := hp
    exact gen_one hI hw S rfl _ _ hm
  · exact role_closeR_of

theorem holdsO_closeR_of {d : D} {e : ℕ → D} {a : OA F Con Rol} (h : holdsO I d e a) :
    holdsO (closeR Rb I) d e a := by
  cases a with
  | cx B => exact h
  | cn B t => cases t <;> exact h
  | out R t => cases t <;> exact role_closeR_of h
  | inn R t => cases t <;> exact role_closeR_of h

theorem holdsO_closeR_iff (hI : SubModel I Rb) {d : D} {e : ℕ → D} {a : OA F Con Rol}
    (h : ∀ R, roleOf a = some R → Simple Rb R) : holdsO (closeR Rb I) d e a ↔ holdsO I d e a := by
  cases a with
  | cx B => exact Iff.rfl
  | cn B t => cases t <;> exact Iff.rfl
  | out R t => cases t <;> exact role_closeR_simple hI (h R rfl)
  | inn R t => cases t <;> exact role_closeR_simple hI (h R rfl)

/-- **Markers follow the runs**: in a model of the marker clauses, a run from
`q` to `q₂` along a path ending in `M_{q₂}` gives `M_q` at its start. -/
theorem marker_run {O : List (OClause F Con Rol)} (hI : Model I O) (hsub : SubModel I Rb)
    {A : Aut Rol} {mk : ℕ → Con} (hmv : ∀ c ∈ (markerMv A mk : List (OClause F Con Rol)), c ∈ O)
    {q q₂ : ℕ} {w : List Rol} (hacc : AccW Rb A q w q₂) :
    ∀ {d e : D}, Path I w d e → I.conc (mk q₂) e → I.conc (mk q) d := by
  induction hacc with
  | nil q => intro d e hp he; cases hp; exact he
  | @eps q q' q₂ w hq _ ih =>
    intro d e hp he
    have hc : (⟨[.cx (mk q')], [.cx (mk q)]⟩ : OClause F Con Rol) ∈ O :=
      hmv _ (List.mem_append_right _ (List.mem_map.2 ⟨(q, q'), hq, rfl⟩))
    obtain ⟨a, ha, hh⟩ := hI _ hc d (fun _ => d) (by
      simp only [List.mem_singleton, forall_eq]; exact ih hp he)
    simp only [List.mem_singleton] at ha; subst ha; exact hh
  | @move q q' q₂ S U w hq hU _ ih =>
    intro d e hp he
    obtain ⟨m, hm, hp'⟩ := hp
    have hc : (⟨[.out S (.z 0), .cn (mk q') (.z 0)], [.cx (mk q)]⟩ : OClause F Con Rol) ∈ O :=
      hmv _ (List.mem_append_left _ (List.mem_map.2 ⟨(q, S, q'), hq, rfl⟩))
    obtain ⟨a, ha, hh⟩ := hI _ hc d (fun _ => m) (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro a (rfl | rfl)
      · exact subR_sem hsub hU hm
      · exact ih hp' he)
    simp only [List.mem_singleton] at ha; subst ha; exact hh

theorem closeR_clause {O : List (OClause F Con Rol)} (hI : Model I O) (hsub : SubModel I Rb)
    {oc : OClause F Con Rol} (hoc : oc ∈ O) (hadm : AdmR Rb O oc) (d : D) (e : ℕ → D)
    (hb : ∀ a ∈ oc.body, holdsO (closeR Rb I) d e a) :
    ∃ a ∈ oc.head, holdsO (closeR Rb I) d e a := by
  rcases hadm with hfree | ⟨Gs, Cs, Ds, R, A, mk, rfl, hacc, h1, hmv, h3⟩ |
    ⟨S, A, mk, q, q', rfl, hacc, hmv⟩ | ⟨S, R, hSR, rfl⟩
  · obtain ⟨a, ha, hh⟩ := hI oc hoc d e
      (fun a ha => (holdsO_closeR_iff hsub (hfree a ha)).1 (hb a ha))
    exact ⟨a, ha, holdsO_closeR_of hh⟩
  · -- consumer
    have hG : ∀ G ∈ Gs, I.conc G d :=
      (holds_onX (closeR Rb I) Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha))
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role R d (e 0) :=
      hb (.out R (.z 0)) (List.mem_append_right _ (List.mem_cons_self ..))
    have hC : ∀ C ∈ Cs, I.conc C (e 0) := (holds_onZ (closeR Rb I) Cs d e).1
      (fun a ha => hb a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))
    have hM1 : I.conc (mk 1) (e 0) := by
      obtain ⟨a, ha, hh⟩ := hI _ h1 (e 0) e ((holds_onX I Cs (e 0) e).2 hC)
      simp only [List.mem_singleton] at ha; subst ha; exact hh
    have hM0 : I.conc (mk 0) d := marker_run hI hsub hmv (hacc w hw) hp hM1
    obtain ⟨a, ha, hh⟩ := hI _ h3 d e (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact (holds_onX I Gs d e).2 hG a ha
      · simp only [List.mem_singleton] at ha; subst ha; exact hM0)
    exact ⟨a, ha, holdsO_closeR_of hh⟩
  · -- marker move
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role S d (e 0) :=
      hb (.out S (.z 0)) (List.mem_cons_self ..)
    have hq' : I.conc (mk q') (e 0) := hb (.cn (mk q') (.z 0)) (by simp)
    exact ⟨.cx (mk q), List.mem_singleton_self _, marker_run hI hsub hmv (hacc w hw) hp hq'⟩
  · -- role inclusion
    obtain ⟨w, hw, hp⟩ : (closeR Rb I).role S d (e 0) := hb _ (List.mem_singleton_self _)
    exact ⟨_, List.mem_singleton_self _, ⟨w, Gen.sub hSR hw, hp⟩⟩

/-- **The closure of a model of the encoded clauses is a model of them and
of the RBox**, with the same concepts. -/
theorem closeR_model {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmR Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (hI : Model I O) :
    Model (closeR Rb I) O ∧ RModel (closeR Rb I) Rb ∧ (closeR Rb I).conc = I.conc := by
  have hsub : SubModel I Rb := by
    intro p hp d e he
    obtain ⟨a, ha, hh⟩ := hI _ (hsubO p hp) d (fun _ => e) (by
      simp only [inclC, List.mem_singleton, forall_eq]; exact he)
    simp only [inclC, List.mem_singleton] at ha; subst ha; exact hh
  exact ⟨fun oc hoc => closeR_clause hI hsub hoc (hadm oc hoc), closeR_rmodel, rfl⟩

end Sem

variable {Rb : RBox Rol}

/-- **Dropping the RBox axioms loses no answer** (subsumption between names). -/
theorem entails_ria_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmR Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (A B : Con) :
    Entails O A B ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O → RModel I Rb →
      ∀ d, I.conc A d → I.conc B d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, hr, -⟩ := closeR_model hadm hsubO hI
    exact h D _ hm hr d hA

theorem unsat_ria_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmR Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) (A : Con) :
    Unsat O A ↔ ∀ (D : Type) (I : Interp F Con Rol D), Model I O → RModel I Rb →
      ∀ d, ¬ I.conc A d := by
  constructor
  · intro h D I hI _ d hA; exact h D I hI d hA
  · intro h D I hI d hA
    obtain ⟨hm, hr, -⟩ := closeR_model hadm hsubO hI
    exact h D _ hm hr d hA

theorem consistent_ria_iff {O : List (OClause F Con Rol)} (hadm : ∀ oc ∈ O, AdmR Rb O oc)
    (hsubO : ∀ p ∈ Rb.sub, inclC p.1 p.2 ∈ O) :
    Consistent O ↔ ∃ (D : Type) (I : Interp F Con Rol D), Nonempty D ∧ Model I O ∧ RModel I Rb := by
  constructor
  · rintro ⟨D, I, hne, hI⟩
    obtain ⟨hm, hr, -⟩ := closeR_model hadm hsubO hI
    exact ⟨D, _, hne, hm, hr⟩
  · rintro ⟨D, I, hne, hI, -⟩; exact ⟨D, I, hne, hI⟩

/-! ## Soundness: the markers are definable -/

section Sound

variable {D : Type} {Rb : RBox Rol} {I : Interp F Con Rol D}

theorem path_split {w₁ w₂ : List Rol} {d e : D} (h : Path I (w₁ ++ w₂) d e) :
    ∃ m, Path I w₁ d m ∧ Path I w₂ m e := by
  induction w₁ generalizing d with
  | nil => exact ⟨d, rfl, h⟩
  | cons R w ih =>
    obtain ⟨m, hR, hp⟩ := h
    obtain ⟨m', h1, h2⟩ := ih hp
    exact ⟨m', ⟨m, hR, h1⟩, h2⟩

/-- In a model of the RBox, the words of `R` are paths of `R`. -/
theorem gen_sound (hR : RModel I Rb) {R : Rol} {w : List Rol} (h : Gen Rb R w) :
    ∀ d e, Path I w d e → I.role R d e := by
  induction h with
  | base R => rintro d e ⟨m, hm, rfl⟩; exact hm
  | sub hp _ ih => intro d e hpe; exact hR.1 _ hp d e (ih d e hpe)
  | chain hp _ _ ih₁ ih₂ =>
    intro d e hpe
    obtain ⟨m, h1, h2⟩ := path_split hpe
    exact hR.2 _ hp d m e (ih₁ d m h1) (ih₂ m e h2)

/-- The intended value of the marker of state `q`: some run from `q` to the
final state along a path to a point with `⋀C`. -/
def mset (I : Interp F Con Rol D) (Rb : RBox Rol) (A : Aut Rol) (Cs : List Con) (q : ℕ) :
    D → Prop :=
  fun d => ∃ w e, AccW Rb A q w 1 ∧ Path I w d e ∧ ∀ C ∈ Cs, I.conc C e

open Classical in
/-- `I` with the marker `mk q` read as `M q`. -/
noncomputable def updR (I : Interp F Con Rol D) (mk : ℕ → Con) (M : ℕ → D → Prop) :
    Interp F Con Rol D :=
  ⟨fun B => if h : ∃ q, mk q = B then M (Classical.choose h) else I.conc B, I.role, I.fn⟩

theorem updR_mk {mk : ℕ → Con} (hmk : Function.Injective mk) (M : ℕ → D → Prop) (q : ℕ) :
    (updR I mk M).conc (mk q) = M q := by
  have h : ∃ q', mk q' = mk q := ⟨q, rfl⟩
  simp only [updR, dif_pos h]
  rw [hmk (Classical.choose_spec h)]

theorem updR_ne {mk : ℕ → Con} (M : ℕ → D → Prop) {B : Con} (hB : ∀ q, mk q ≠ B) :
    (updR I mk M).conc B = I.conc B := by
  have h : ¬ ∃ q, mk q = B := fun ⟨q, hq⟩ => hB q hq
  simp only [updR, dif_neg h]

/-- **The `__ria__` markers are definable.** In every model of the RBox in
which the consumer `Γ(x) ∧ R(x,y) ∧ ⋀C(y) → Δ(x)` holds, reading the marker
of state `q` as `mset q` makes every marker clause true and changes no
other concept, provided the automaton accepts only words of `R` and the
markers are fresh. -/
theorem ria_marker_sound {Gs Cs Ds : List Con} {R : Rol} {A : Aut Rol} {mk : ℕ → Con}
    (hmk : Function.Injective mk) (hfresh : ∀ q, mk q ∉ Gs ∧ mk q ∉ Cs ∧ mk q ∉ Ds)
    (hR : RModel I Rb) (hacc : ∀ w, AccW Rb A 0 w 1 → Gen Rb R w)
    (hc : ∀ d e, (∀ G ∈ Gs, I.conc G d) → I.role R d e → (∀ C ∈ Cs, I.conc C e) →
      ∃ B ∈ Ds, I.conc B d) :
    (∀ B, (∀ q, mk q ≠ B) → (updR I mk (mset I Rb A Cs)).conc B = I.conc B) ∧
    Model (updR I mk (mset I Rb A Cs))
      ((⟨onX Cs, [.cx (mk 1)]⟩ : OClause F Con Rol) :: markerMv A mk ++
        [⟨onX Gs ++ [.cx (mk 0)], onX Ds⟩]) := by
  set J := updR I mk (mset I Rb A Cs)
  have hJ : ∀ (L : List Con), (∀ q, mk q ∉ L) → ∀ d, (∀ B ∈ L, J.conc B d) ↔ ∀ B ∈ L, I.conc B d :=
    fun L hL d => by
      constructor
      · intro h B hB
        have hne : ∀ q, mk q ≠ B := fun q hq => hL q (by rw [hq]; exact hB)
        rw [← updR_ne _ hne]; exact h B hB
      · intro h B hB
        have hne : ∀ q, mk q ≠ B := fun q hq => hL q (by rw [hq]; exact hB)
        rw [updR_ne _ hne]; exact h B hB
  refine ⟨fun B hB => updR_ne _ hB, ?_⟩
  intro oc hoc d e hb
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false] at hoc
  rcases hoc with rfl | hoc | rfl
  · -- start
    have hC := (hJ Cs (fun q => (hfresh q).2.1) d).1 ((holds_onX J Cs d e).1 hb)
    refine ⟨.cx (mk 1), List.mem_singleton_self _, ?_⟩
    show J.conc (mk 1) d
    rw [updR_mk hmk]; exact ⟨[], d, AccW.nil 1, rfl, hC⟩
  · rcases List.mem_append.1 hoc with hoc | hoc
    · obtain ⟨⟨q, S, q'⟩, hm, rfl⟩ := List.mem_map.1 hoc
      have hS : I.role S d (e 0) := hb (.out S (.z 0)) (by simp)
      have hq' : J.conc (mk q') (e 0) := hb (.cn (mk q') (.z 0)) (by simp)
      rw [updR_mk hmk] at hq'
      obtain ⟨w, e', hw, hp, hC⟩ := hq'
      refine ⟨.cx (mk q), List.mem_singleton_self _, ?_⟩
      show J.conc (mk q) d
      rw [updR_mk hmk]
      exact ⟨S :: w, e', AccW.move hm Relation.ReflTransGen.refl hw, ⟨e 0, hS, hp⟩, hC⟩
    · obtain ⟨⟨q, q'⟩, hm, rfl⟩ := List.mem_map.1 hoc
      have hq' : J.conc (mk q') d := hb (.cx (mk q')) (by simp)
      rw [updR_mk hmk] at hq'
      obtain ⟨w, e', hw, hp, hC⟩ := hq'
      refine ⟨.cx (mk q), List.mem_singleton_self _, ?_⟩
      show J.conc (mk q) d
      rw [updR_mk hmk]
      exact ⟨w, e', AccW.eps hm hw, hp, hC⟩
  · -- consumer marker clause
    have hG := (hJ Gs (fun q => (hfresh q).1) d).1
      ((holds_onX J Gs d e).1 (fun a ha => hb a (List.mem_append_left _ ha)))
    have hM : J.conc (mk 0) d := hb (.cx (mk 0)) (by simp)
    rw [updR_mk hmk] at hM
    obtain ⟨w, e', hw, hp, hC⟩ := hM
    obtain ⟨B, hB, hBd⟩ := hc d e' hG (gen_sound hR (hacc w hw) d e' hp) hC
    refine (ex_onX J Ds d e).2 ⟨B, hB, ?_⟩
    have hne : ∀ q, mk q ≠ B := fun q hq => (hfresh q).2.2 (by rw [hq]; exact hB)
    rw [updR_ne _ hne]; exact hBd

end Sound

end ContextCalculus.CBAlg.FrontRIA
