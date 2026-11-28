import ContextCalculus.ELRoleAutomatonBuild

/-!
# Rust's role-automaton unfolding is complete without cut-offs

`unfold_complete`: if Rust's `build` (modelled by `unfold`) never meets a
role of its stack again (`NoCut`), its automaton accepts every word below the
consumer's role, modulo the kept role inclusions and reflexivity (`AccO`).
This is the completeness half of `ELRoleAutomaton.automatonEncode_entailsSub_iff`
for Rust's construction; `unfold_runSound'` is the soundness half.

The tables may be indexed by representatives `ρ` of equivalent roles
(`TablesComplete R O ρ`): `ρ t` is a role above `t` (in the KM fix, the
representative of `t`'s class of roles equivalent through role inclusions),
the tables list, for the representative, the sub-roles and chains of every
role it stands for, mapped to representatives, and a chain whose three roles
have one representative is transitivity. With `ρ = id` these are Rust's
tables before the C10 fix; with `ρ` the representative of a sub-role cycle,
the tables of the fix (`frontend/preprocess.rs`,
`regular_role_automaton_clauses`), under which the unfolding meets its stack
again only through a chain operand, the case that fails closed (C8).

Proof by induction on the derivation of `Below O w t`, for every unfolding of
`ρ t` that is contained in the final automaton.
-/

namespace ContextCalculus.ELRoleAutomaton

open ContextCalculus.ELCompletion ContextCalculus.ELRoleMarkers

variable {Con Rol : Type} [DecidableEq Rol]

/-! ## The pieces of one unfolding step -/

/-- The fresh letter `a -role-> b` with its ε-moves `fr → a`, `b → to`. -/
def entry (role : Rol) (fr to : Nat) (st : St Rol) : St Rol :=
  ⟨st.n + 2, (st.n, role, st.n + 1) :: st.moves, (st.n + 1, to) :: (fr, st.n) :: st.eps⟩

/-- One sub-role step of the fold. -/
def subStep (R : RoleTables Rol) (fuel : Nat) (stack : List Rol) (role : Rol) (a b : Nat)
    (st : St Rol) (v : Rol) : St Rol :=
  if R.nonSimple v then unfold R fuel (role :: stack) v a b st else st

/-- One chain step of the fold. -/
def chainStep (R : RoleTables Rol) (fuel : Nat) (stack : List Rol) (role : Rol) (a b : Nat)
    (st : St Rol) (p : Rol × Rol) : St Rol :=
  if p.1 = role ∧ p.2 = role then st
  else if p.1 = role then unfold R fuel (role :: stack) p.2 b b st
  else if p.2 = role then unfold R fuel (role :: stack) p.1 a a st
  else unfold R fuel (role :: stack) p.2 st.n b
    (unfold R fuel (role :: stack) p.1 a st.n ⟨st.n + 1, st.moves, st.eps⟩)

/-- The transitivity ε-move `b → a`. -/
def finish (R : RoleTables Rol) (role : Rol) (a b : Nat) (st : St Rol) : St Rol :=
  if R.trans role then ⟨st.n, st.moves, (b, a) :: st.eps⟩ else st

theorem unfold_succ_mem {R : RoleTables Rol} {fuel : Nat} {stack : List Rol} {role : Rol}
    {fr to : Nat} {st : St Rol} (h : role ∈ stack) :
    unfold R (fuel + 1) stack role fr to st = entry role fr to st := by
  simp only [unfold, h, if_true]; rfl

theorem unfold_succ {R : RoleTables Rol} {fuel : Nat} {stack : List Rol} {role : Rol}
    {fr to : Nat} {st : St Rol} (h : role ∉ stack) :
    unfold R (fuel + 1) stack role fr to st =
      finish R role st.n (st.n + 1)
        ((R.chains role).foldl (chainStep R fuel stack role st.n (st.n + 1))
          ((R.subs role).foldl (subStep R fuel stack role st.n (st.n + 1))
            (entry role fr to st))) := by
  simp only [unfold, h, if_false]; rfl

/-! ## Monotonicity -/

/-- `s'` contains every move and ε-move of `s`. -/
def Incl (s s' : St Rol) : Prop :=
  (∀ m ∈ s.moves, m ∈ s'.moves) ∧ (∀ e ∈ s.eps, e ∈ s'.eps)

omit [DecidableEq Rol] in
theorem Incl.rfl' (s : St Rol) : Incl s s := ⟨fun _ h => h, fun _ h => h⟩

omit [DecidableEq Rol] in
theorem Incl.trans' {s1 s2 s3 : St Rol} (h1 : Incl s1 s2) (h2 : Incl s2 s3) : Incl s1 s3 :=
  ⟨fun m h => h2.1 m (h1.1 m h), fun e h => h2.2 e (h1.2 e h)⟩

omit [DecidableEq Rol] in
theorem foldl_incl {α : Type} (f : St Rol → α → St Rol) (hf : ∀ s x, Incl s (f s x)) :
    ∀ (l : List α) (s : St Rol), Incl s (l.foldl f s)
  | [], s => Incl.rfl' s
  | x :: l, s => Incl.trans' (hf s x) (foldl_incl f hf l (f s x))

omit [DecidableEq Rol] in
theorem foldl_mem_incl {α : Type} (f : St Rol → α → St Rol) (hf : ∀ s x, Incl s (f s x)) :
    ∀ (l : List α) (s : St Rol) (x : α), x ∈ l → ∃ s', Incl (f s' x) (l.foldl f s)
  | [], _, _, h => absurd h (List.not_mem_nil)
  | y :: l, s, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨s, foldl_incl f hf l (f s x)⟩
      · exact foldl_mem_incl f hf l (f s y) x h

omit [DecidableEq Rol] in
theorem entry_incl (role : Rol) (fr to : Nat) (st : St Rol) : Incl st (entry role fr to st) :=
  ⟨fun _ h => List.mem_cons_of_mem _ h,
    fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

omit [DecidableEq Rol] in
theorem finish_incl (R : RoleTables Rol) (role : Rol) (a b : Nat) (st : St Rol) :
    Incl st (finish R role a b st) := by
  unfold finish; split
  · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  · exact Incl.rfl' st

/-- An unfolding only adds moves and ε-moves. -/
theorem unfold_incl (R : RoleTables Rol) :
    ∀ (fuel : Nat) (stack : List Rol) (role : Rol) (fr to : Nat) (st : St Rol),
      Incl st (unfold R fuel stack role fr to st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ st; exact Incl.rfl' st
  | succ fuel ih =>
    intro stack role fr to st
    by_cases h : role ∈ stack
    · rw [unfold_succ_mem h]; exact entry_incl role fr to st
    rw [unfold_succ h]
    have hs : ∀ s v, Incl s (subStep R fuel stack role st.n (st.n + 1) s v) := by
      intro s v; unfold subStep; split
      · exact ih _ _ _ _ s
      · exact Incl.rfl' s
    have hc : ∀ s p, Incl s (chainStep R fuel stack role st.n (st.n + 1) s p) := by
      intro s p; unfold chainStep
      split
      · exact Incl.rfl' s
      split
      · exact ih _ _ _ _ s
      split
      · exact ih _ _ _ _ s
      · exact Incl.trans' (⟨fun _ h => h, fun _ h => h⟩ : Incl s ⟨s.n + 1, s.moves, s.eps⟩)
          (Incl.trans' (ih _ _ _ _ _) (ih _ _ _ _ _))
    exact Incl.trans' (entry_incl role fr to st) (Incl.trans' (foldl_incl _ hs _ _)
      (Incl.trans' (foldl_incl _ hc _ _) (finish_incl R role _ _ _)))

/-! ## Containment in the final automaton -/

/-- The automaton `A` contains every move and ε-move of `s`. -/
def InA (s : St Rol) (A : NFA Rol) : Prop :=
  (∀ m ∈ s.moves, m ∈ A.moves) ∧ (∀ e ∈ s.eps, e ∈ A.eps)

omit [DecidableEq Rol] in
theorem InA.of_incl {s s' : St Rol} {A : NFA Rol} (h : Incl s s') (h' : InA s' A) : InA s A :=
  ⟨fun m hm => h'.1 m (h.1 m hm), fun e he => h'.2 e (h.2 e he)⟩

/-- A contained unfolding with fuel contains its entry letter and ε-moves. -/
theorem entry_in {R : RoleTables Rol} {fuel : Nat} {stack : List Rol} {role : Rol}
    {fr to : Nat} {st : St Rol} {A : NFA Rol}
    (h : InA (unfold R (fuel + 1) stack role fr to st) A) :
    (st.n, role, st.n + 1) ∈ A.moves ∧ (fr, st.n) ∈ A.eps ∧ (st.n + 1, to) ∈ A.eps := by
  have he : InA (entry role fr to st) A := by
    by_cases hs : role ∈ stack
    · rwa [unfold_succ_mem hs] at h
    · rw [unfold_succ hs] at h
      refine InA.of_incl ?_ h
      have hs' : ∀ s v, Incl s (subStep R fuel stack role st.n (st.n + 1) s v) := by
        intro s v; unfold subStep; split
        · exact unfold_incl R _ _ _ _ _ s
        · exact Incl.rfl' s
      have hc : ∀ s p, Incl s (chainStep R fuel stack role st.n (st.n + 1) s p) := by
        intro s p; unfold chainStep
        split
        · exact Incl.rfl' s
        split
        · exact unfold_incl R _ _ _ _ _ s
        split
        · exact unfold_incl R _ _ _ _ _ s
        · exact Incl.trans' (⟨fun _ h => h, fun _ h => h⟩ : Incl s ⟨s.n + 1, s.moves, s.eps⟩)
            (Incl.trans' (unfold_incl R _ _ _ _ _ _) (unfold_incl R _ _ _ _ _ _))
      exact Incl.trans' (foldl_incl _ hs' _ _)
        (Incl.trans' (foldl_incl _ hc _ _) (finish_incl R role _ _ _))
  exact ⟨he.1 _ (List.mem_cons_self ..), he.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    he.2 _ (List.mem_cons_self ..)⟩

omit [DecidableEq Rol] in
/-- Entering and leaving a sub-unfolding by its ε-moves. -/
theorem accO_wrap {O : Ontology Con Rol} {A : NFA Rol} {a c d b : Nat} {w : List Rol}
    (h1 : (a, c) ∈ A.eps) (h2 : (d, b) ∈ A.eps) (h : AccO O A c w d) : AccO O A a w b := by
  have := accO_append h (AccO.eps h2 (AccO.nil b))
  rw [List.append_nil] at this
  exact AccO.eps h1 this

/-! ## No cut-off -/

/-- The unfolding of `role` never meets a role of its stack again, and its
fuel suffices (Rust's recursion has no fuel; it is bounded by the stack). -/
def NoCut (R : RoleTables Rol) : Nat → List Rol → Rol → Prop
  | 0, _, _ => False
  | fuel + 1, stack, role => role ∉ stack ∧
      (∀ v ∈ R.subs role, R.nonSimple v = true → NoCut R fuel (role :: stack) v) ∧
      (∀ p ∈ R.chains role, ¬ (p.1 = role ∧ p.2 = role) →
        (p.1 ≠ role → NoCut R fuel (role :: stack) p.1) ∧
          (p.2 ≠ role → NoCut R fuel (role :: stack) p.2))

/-- The tables list every role axiom of `O`, over representatives `ρ`. -/
structure TablesComplete (R : RoleTables Rol) (O : Ontology Con Rol) (ρ : Rol → Rol) : Prop where
  rep : ∀ t, SubStar O t (ρ t)
  simple : ∀ r, R.nonSimple (ρ r) = false → Simple O r
  sub : ∀ r s, Clause.nf6 r s ∈ O → ρ r ≠ ρ s → R.nonSimple (ρ r) = true →
    ρ r ∈ R.subs (ρ s)
  chain : ∀ r s t, Clause.nf7 r s t ∈ O → ¬ (ρ r = ρ t ∧ ρ s = ρ t) →
    (ρ r, ρ s) ∈ R.chains (ρ t)
  trans : ∀ r s t, Clause.nf7 r s t ∈ O → ρ r = ρ t → ρ s = ρ t → R.trans (ρ t) = true

/-- **Completeness of the unfolding.** For every unfolding of `ρ t` without
cut-off contained in an automaton `A`, `A` accepts every word below `t`
between the unfolding's own entry and exit states. -/
theorem unfold_complete_inner {R : RoleTables Rol} {O : Ontology Con Rol} {ρ : Rol → Rol}
    (hT : TablesComplete R O ρ) {w : List Rol} {t : Rol} (hb : Below O w t) :
    ∀ (fuel : Nat) (stack : List Rol) (fr to : Nat) (st : St Rol) (A : NFA Rol),
      NoCut R fuel stack (ρ t) → InA (unfold R fuel stack (ρ t) fr to st) A →
        AccO O A st.n w (st.n + 1) := by
  induction hb with
  | base r =>
      intro fuel stack fr to st A hnc hin
      cases fuel with
      | zero => exact hnc.elim
      | succ fuel => exact AccO.move (entry_in hin).1 (hT.rep r) (AccO.nil _)
  | refl hr =>
      rename_i t
      intro fuel stack fr to st A hnc hin
      cases fuel with
      | zero => exact hnc.elim
      | succ fuel => exact AccO.refl (entry_in hin).1 hr (hT.rep t) (AccO.nil _)
  | @sub w r s h6 hbr ih =>
      intro fuel stack fr to st A hnc hin
      cases fuel with
      | zero => exact hnc.elim
      | succ fuel =>
      by_cases hrs : ρ r = ρ s
      · exact ih (fuel + 1) stack fr to st A (by rw [hrs]; exact hnc) (by rw [hrs]; exact hin)
      cases hns : R.nonSimple (ρ r) with
      | false =>
          rcases simple_below (hT.simple r hns) hbr (SubStar.refl r) with ⟨u, rfl, hu⟩ |
            ⟨rfl, s', hs', hsub⟩
          · exact AccO.move (entry_in hin).1 ((hu.trans (SubStar.step h6 (SubStar.refl s))).trans
              (hT.rep s)) (AccO.nil _)
          · exact AccO.refl (entry_in hin).1 hs'
              ((hsub.trans (SubStar.step h6 (SubStar.refl s))).trans (hT.rep s)) (AccO.nil _)
      | true =>
          obtain ⟨hst, hsubs, _⟩ := hnc
          have hmem := hT.sub r s h6 hrs hns
          rw [unfold_succ hst] at hin
          have hs' : ∀ s0 v, Incl s0 (subStep R fuel stack (ρ s) st.n (st.n + 1) s0 v) := by
            intro s0 v; unfold subStep; split
            · exact unfold_incl R _ _ _ _ _ s0
            · exact Incl.rfl' s0
          have hc : ∀ s0 p, Incl s0 (chainStep R fuel stack (ρ s) st.n (st.n + 1) s0 p) := by
            intro s0 p; unfold chainStep
            split
            · exact Incl.rfl' s0
            split
            · exact unfold_incl R _ _ _ _ _ s0
            split
            · exact unfold_incl R _ _ _ _ _ s0
            · exact Incl.trans' (⟨fun _ h => h, fun _ h => h⟩ : Incl s0 ⟨s0.n + 1, s0.moves, s0.eps⟩)
                (Incl.trans' (unfold_incl R _ _ _ _ _ _) (unfold_incl R _ _ _ _ _ _))
          obtain ⟨s1, hs1⟩ := foldl_mem_incl _ hs' _ (entry (ρ s) fr to st) _ hmem
          have hin1 := InA.of_incl (Incl.trans' hs1 (Incl.trans' (foldl_incl _ hc _ _)
            (finish_incl R _ _ _ _))) hin
          simp only [subStep, hns, if_true] at hin1
          have hnc' := hsubs _ hmem hns
          cases fuel with
          | zero => exact hnc'.elim
          | succ fuel =>
          obtain ⟨_, he1, he2⟩ := entry_in hin1
          exact accO_wrap he1 he2 (ih _ _ _ _ s1 A hnc' hin1)
  | @chain w1 w2 r s t h7 hb1 hb2 ih1 ih2 =>
      intro fuel stack fr to st A hnc hin
      cases fuel with
      | zero => exact hnc.elim
      | succ fuel =>
      have hin0 := hin
      obtain ⟨hst, _, hchs⟩ := hnc
      rw [unfold_succ hst] at hin
      have hs' : ∀ s0 v, Incl s0 (subStep R fuel stack (ρ t) st.n (st.n + 1) s0 v) := by
        intro s0 v; unfold subStep; split
        · exact unfold_incl R _ _ _ _ _ s0
        · exact Incl.rfl' s0
      have hc : ∀ s0 p, Incl s0 (chainStep R fuel stack (ρ t) st.n (st.n + 1) s0 p) := by
        intro s0 p; unfold chainStep
        split
        · exact Incl.rfl' s0
        split
        · exact unfold_incl R _ _ _ _ _ s0
        split
        · exact unfold_incl R _ _ _ _ _ s0
        · exact Incl.trans' (⟨fun _ h => h, fun _ h => h⟩ : Incl s0 ⟨s0.n + 1, s0.moves, s0.eps⟩)
            (Incl.trans' (unfold_incl R _ _ _ _ _ _) (unfold_incl R _ _ _ _ _ _))
      have hnc0 : NoCut R (fuel + 1) stack (ρ t) := ⟨hst, by assumption, hchs⟩
      by_cases hall : ρ r = ρ t ∧ ρ s = ρ t
      · -- transitivity: `b → a`
        have htr := hT.trans r s t h7 hall.1 hall.2
        have hba : (st.n + 1, st.n) ∈ A.eps := by
          apply hin.2
          simp only [finish, htr, if_true]
          exact List.mem_cons_self ..
        have a1 := ih1 (fuel + 1) stack fr to st A (by rw [hall.1]; exact hnc0)
          (by rw [hall.1]; exact hin0)
        have a2 := ih2 (fuel + 1) stack fr to st A (by rw [hall.2]; exact hnc0)
          (by rw [hall.2]; exact hin0)
        exact accO_append a1 (AccO.eps hba a2)
      have hmem := hT.chain r s t h7 hall
      obtain ⟨s1, hs1⟩ := foldl_mem_incl _ hc _ _ _ hmem
      have hin1 := InA.of_incl (Incl.trans' hs1 (finish_incl R _ _ _ _)) hin
      have hncs := hchs _ hmem hall
      by_cases h1 : ρ r = ρ t
      · have h2 : ρ s ≠ ρ t := fun h => hall ⟨h1, h⟩
        simp only [chainStep, h1, h2, and_false, if_false, if_true] at hin1
        have hnc2 := hncs.2 h2
        cases fuel with
        | zero => exact hnc2.elim
        | succ fuel =>
        obtain ⟨_, he1, he2⟩ := entry_in hin1
        have a1 := ih1 _ stack fr to st A (by rw [h1]; exact hnc0) (by rw [h1]; exact hin0)
        exact accO_append a1 (accO_wrap he1 he2 (ih2 _ _ _ _ s1 A hnc2 hin1))
      by_cases h2 : ρ s = ρ t
      · simp only [chainStep, h1, h2, and_true, if_false, if_true] at hin1
        have hnc1 := hncs.1 h1
        cases fuel with
        | zero => exact hnc1.elim
        | succ fuel =>
        obtain ⟨_, he1, he2⟩ := entry_in hin1
        have a2 := ih2 _ stack fr to st A (by rw [h2]; exact hnc0) (by rw [h2]; exact hin0)
        exact accO_append (accO_wrap he1 he2 (ih1 _ _ _ _ s1 A hnc1 hin1)) a2
      · simp only [chainStep, h1, h2, and_false, if_false] at hin1
        have hnc1 := hncs.1 h1
        have hnc2 := hncs.2 h2
        cases fuel with
        | zero => exact hnc1.elim
        | succ fuel =>
        have hinner := InA.of_incl (unfold_incl R _ _ _ _ _ _) hin1
        obtain ⟨_, he3, he4⟩ := entry_in hin1
        obtain ⟨_, he1, he2⟩ := entry_in hinner
        exact accO_append (accO_wrap he1 he2 (ih1 _ _ _ _ _ A hnc1 hinner))
          (accO_wrap he3 he4 (ih2 _ _ _ _ _ A hnc2 hin1))

/-- **Rust's automaton is complete without cut-offs.** If the tables list
every role axiom of `O` (over representatives `ρ`) and the unfolding of `ρ t`
never meets its stack again, the automaton of `ρ t` accepts every word below
`t`, modulo kept role inclusions and reflexivity. -/
theorem unfold_complete {R : RoleTables Rol} {O : Ontology Con Rol} {ρ : Rol → Rol}
    (hT : TablesComplete R O ρ) {fuel : Nat} {t : Rol} (hnc : NoCut R fuel [] (ρ t))
    {w : List Rol} (hb : Below O w t) :
    AccO O (roleNFA R fuel (ρ t)) 0 w 1 := by
  cases fuel with
  | zero => exact hnc.elim
  | succ fuel =>
  have hin : InA (unfold R (fuel + 1) [] (ρ t) 0 1 ⟨2, [], []⟩) (roleNFA R (fuel + 1) (ρ t)) :=
    ⟨fun _ h => h, fun _ h => h⟩
  obtain ⟨_, he1, he2⟩ := entry_in hin
  exact accO_wrap he1 he2 (unfold_complete_inner hT hb _ [] 0 1 ⟨2, [], []⟩ _ hnc hin)

/-- **Rust's role automata preserve the classification** when no unfolding
is cut off: soundness (`unfold_runSound'`) and completeness
(`unfold_complete`) of the one automaton for a consumer role `ρ t`,
combined in the encoding theorem. Stated for one non-simple consumer role
`t` with consumers `∃t.c ⊑ d`, `d ∈ ds`; every other consumer on a simple
role is kept. -/
theorem unfold_encode_entailsSub_iff {top bot : Con} {R : RoleTables Rol} {ρ : Rol → Rol}
    {O base : Ontology Con Rol} (hS : TablesSound R O) (hT : TablesComplete R O ρ)
    {fuel : Nat} {t : Rol} {c : Con} {ds : List Con} (hnc : NoCut R fuel [] (ρ t))
    (hρt : ∀ {D : Type} {top bot : Con} (I : Interp D Con Rol top bot), models I O →
      ∀ x y, I.role (ρ t) x y → I.role t x y)
    {mk : Nat → Con} {unmark : Con → Option (Unit × Nat)} (hmk : ∀ q, unmark (mk q) = some ((), q))
    (htop : unmark top = none) (hbot : unmark bot = none)
    (hbase : ∀ cl ∈ base, cl ∈ O) (hkeep : ∀ cl ∈ O, Kept cl → cl ∈ base)
    (h6 : ∀ r s, Clause.nf6 r s ∈ O → Clause.nf6 r s ∈ base)
    (hrefl : ∀ r, Clause.reflexive r ∈ O → Clause.reflexive r ∈ base)
    (hfresh : ∀ cl ∈ O, ∀ k ∈ clauseConcepts cl, unmark k = none)
    (hc : unmark c = none ∧ ∀ d ∈ ds, unmark d = none)
    (hhead : ∀ d ∈ ds, Clause.nf4 t c d ∈ O)
    (hcons : ∀ t' c' d, Clause.nf4 t' c' d ∈ O →
      (Simple O t' ∧ Clause.nf4 t' c' d ∈ base) ∨ (t' = t ∧ c' = c ∧ d ∈ ds))
    {a b : Con} (ha : unmark a = none) (hb : unmark b = none) :
    EntailsSub (top := top) (bottom := bot) O a b ↔
      EntailsSub (top := top) (bottom := bot)
        (base ++ familyClauses (fun _ => mk) (fun _ => ⟨roleNFA R fuel (ρ t), t, c, ds⟩) [()])
        a b := by
  refine automatonEncode_entailsSub_iff (fun i q => hmk q) htop hbot hbase hkeep h6 hrefl hfresh
    (fun _ _ => hc) ?_ (fun _ _ => hhead) ?_ ha hb
  · intro _ _ D top' bot' I hI x y hrun
    exact hρt I hI x y (unfold_runSound' hS fuel (ρ t) c ds I hI x y hrun)
  · intro t' c' d h4
    rcases hcons t' c' d h4 with h | ⟨rfl, rfl, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨(), List.mem_singleton_self _, rfl, rfl, hd,
        fun w hw => unfold_complete hT hnc hw⟩

#print axioms unfold_complete
#print axioms unfold_encode_entailsSub_iff

end ContextCalculus.ELRoleAutomaton
