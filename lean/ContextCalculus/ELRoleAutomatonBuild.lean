import ContextCalculus.ELRoleAutomaton

/-!
# Rust's role-automaton unfolding is sound (`regular_role_automaton_clauses`)

`unfold` models the recursive `build` of `frontend/preprocess.rs`
(`regular_role_automaton_clauses`): an unfolding of `role` between states
`from` and `to` takes two fresh states `a`, `b`, adds `from →ε a`,
`b →ε to` and the letter `a -role-> b`; unless `role` is already on the
stack it then unfolds every non-simple sub-role between `a` and `b`, every
chain `r ∘ s ⊑ role` (`r = role`: `s` as a loop at `b`; `s = role`: `r` as a
loop at `a`; otherwise `r` from `a` to a fresh `mid` and `s` from `mid` to
`b`), and adds `b →ε a` for a transitive role. The recursion depth is
bounded by a fuel argument (Rust's is bounded by the stack of distinct
roles; a smaller fuel only removes moves, which keeps soundness).

`unfold_runSound`: whenever the role tables are read off `O` (sub-roles are
role inclusions, chains are compositions, transitive roles have
`r ∘ r ⊑ r`), every run of the automaton from the start to the final state
is an edge of the consumer's role in every model of `O`. This is the
definability half (`RunSound`) of `ELRoleAutomaton.automatonEncode_entailsSub_iff`
for Rust's construction, with no regularity assumption.

The proof labels every state `q` with the relation `T q` "what the rest of an
accepting run can still read": `T b := Opt ∘ T to`, `T a := Lopt ∘ role ∘ T b`,
`T mid := s ∘ T b`, where `Opt x z` (`Lopt x z`) says every `role`-edge into
`x` (out of `z`) is also one into `z` (out of `x`). Every move and ε-move is
closed under these labels, and `T start` is the consumer's role.
-/

namespace ContextCalculus.ELRoleAutomaton

open ContextCalculus.ELCompletion ContextCalculus.ELRoleMarkers

variable {Con Rol : Type} [DecidableEq Rol]

/-- The role tables Rust's unfolding reads. -/
structure RoleTables (Rol : Type) where
  subs : Rol → List Rol
  chains : Rol → List (Rol × Rol)
  nonSimple : Rol → Bool
  trans : Rol → Bool

/-- The automaton under construction (`Nfa { states, moves, epsilon }`). -/
structure St (Rol : Type) where
  n : Nat
  moves : List (Nat × Rol × Nat)
  eps : List (Nat × Nat)

/-- Rust's `build`. -/
def unfold (R : RoleTables Rol) : Nat → List Rol → Rol → Nat → Nat → St Rol → St Rol
  | 0, _, _, _, _, st => st
  | fuel + 1, stack, role, fr, to, st =>
    let a := st.n
    let b := st.n + 1
    let st1 : St Rol := ⟨st.n + 2, (a, role, b) :: st.moves, (b, to) :: (fr, a) :: st.eps⟩
    if role ∈ stack then st1 else
    let st2 := (R.subs role).foldl (fun st v =>
      if R.nonSimple v then unfold R fuel (role :: stack) v a b st else st) st1
    let st3 := (R.chains role).foldl (fun st p =>
      if p.1 = role ∧ p.2 = role then st
      else if p.1 = role then unfold R fuel (role :: stack) p.2 b b st
      else if p.2 = role then unfold R fuel (role :: stack) p.1 a a st
      else
        let mid := st.n
        unfold R fuel (role :: stack) p.2 mid b
          (unfold R fuel (role :: stack) p.1 a mid ⟨st.n + 1, st.moves, st.eps⟩)) st2
    if R.trans role then ⟨st3.n, st3.moves, (b, a) :: st3.eps⟩ else st3

/-- The automaton of a consumer role `t`: start `0`, final `1`. -/
def roleNFA (R : RoleTables Rol) (fuel : Nat) (t : Rol) : NFA Rol :=
  let st := unfold R fuel [] t 0 1 ⟨2, [], []⟩
  ⟨st.moves, st.eps, 0, 1⟩

/-- The tables are read off `O`. -/
def TablesOf (R : RoleTables Rol) (O : Ontology Con Rol) : Prop :=
  (∀ u v, v ∈ R.subs u → Clause.nf6 v u ∈ O) ∧
    (∀ u r s, (r, s) ∈ R.chains u → Clause.nf7 r s u ∈ O) ∧
    (∀ u, R.trans u = true → Clause.nf7 u u u ∈ O)

/-- The tables are sound in every model of `O`: a listed sub-role, chain or
transitivity holds as a relation inclusion. Weaker than `TablesOf`; it also
covers tables over representatives of equivalent roles. -/
def TablesSound (R : RoleTables Rol) (O : Ontology Con Rol) : Prop :=
  ∀ {D : Type} {top bot : Con} (I : Interp D Con Rol top bot), models I O →
    (∀ u v, v ∈ R.subs u → ∀ x y, I.role v x y → I.role u x y) ∧
    (∀ u r s, (r, s) ∈ R.chains u → ∀ x z y, I.role r x z → I.role s z y → I.role u x y) ∧
    (∀ u, R.trans u = true → ∀ x z y, I.role u x z → I.role u z y → I.role u x y)

theorem tablesSound_of_tablesOf {R : RoleTables Rol} {O : Ontology Con Rol} (h : TablesOf R O) :
    TablesSound R O := by
  intro D top bot I hI
  obtain ⟨h6, h7, htr⟩ := h
  exact ⟨fun u v hv => hI _ (h6 u v hv), fun u r s hrs => hI _ (h7 u r s hrs),
    fun u hu => hI _ (htr u hu)⟩

section Sound

variable {D : Type} {top bot : Con} (I : Interp D Con Rol top bot)

/-- A state labelling closed under every move and ε-move, all states below `n`. -/
def Good (st : St Rol) (T : Nat → D → D → Prop) : Prop :=
  (∀ m ∈ st.moves, ∀ x z y, I.role m.2.1 x z → T m.2.2 z y → T m.1 x y) ∧
    (∀ e ∈ st.eps, ∀ x y, T e.2 x y → T e.1 x y) ∧
    (∀ m ∈ st.moves, m.1 < st.n ∧ m.2.2 < st.n) ∧ (∀ e ∈ st.eps, e.1 < st.n ∧ e.2 < st.n)

/-- After the unfolding the labelling still extends the given one. -/
def Ext (n0 : Nat) (T0 : Nat → D → D → Prop) (st : St Rol) : Prop :=
  ∃ T, (∀ q < n0, T q = T0 q) ∧ Good I st T ∧ n0 ≤ st.n

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, P b → P (f b x)) → P b → P (l.foldl f b)
  | [], _, _, hb => hb
  | x :: l, b, h, hb =>
      foldl_inv P f l (f b x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
        (h x (List.mem_cons_self ..) b hb)

theorem ext_trans {n0 n1 : Nat} {T0 T1 : Nat → D → D → Prop} {st : St Rol}
    (h01 : ∀ q < n0, T1 q = T0 q) (hn : n0 ≤ n1) (h : Ext I n1 T1 st) : Ext I n0 T0 st := by
  obtain ⟨T, hT, hg, hle⟩ := h
  exact ⟨T, fun q hq => (hT q (by omega)).trans (h01 q hq), hg, by omega⟩

variable {O : Ontology Con Rol} {R : RoleTables Rol}

/-- The main invariant: unfolding `role` from `fr` to `to` where the labels
already absorb a `role`-edge (`role ∘ T to ⊆ T fr`) extends a closed labelling
to a closed labelling of the result. -/
theorem unfold_ext (hI : models I O) (hR : TablesSound R O) :
    ∀ (fuel : Nat) (stack : List Rol) (role : Rol) (fr to : Nat) (st : St Rol)
      (T : Nat → D → D → Prop), Good I st T → fr < st.n → to < st.n →
      (∀ x z y, I.role role x z → T to z y → T fr x y) →
      Ext I st.n T (unfold R fuel stack role fr to st) := by
  intro fuel
  induction fuel with
  | zero => intro stack role fr to st T hg _ _ _; exact ⟨T, fun _ _ => rfl, hg, Nat.le_refl _⟩
  | succ fuel ih =>
    intro stack role fr to st T hg hfr hto hc
    obtain ⟨h6, h7, htr⟩ := hR I hI
    -- labels of the two fresh states
    let Opt : D → D → Prop := fun x z => ∀ p, I.role role p x → I.role role p z
    let Lopt : D → D → Prop := fun x z => ∀ p, I.role role z p → I.role role x p
    let Tb : D → D → Prop := fun x y => ∃ z, Opt x z ∧ T to z y
    let Ta : D → D → Prop := fun x y => ∃ z1 z2, Lopt x z1 ∧ I.role role z1 z2 ∧ Tb z2 y
    let a := st.n
    let b := st.n + 1
    let T1 : Nat → D → D → Prop := fun q => if q = a then Ta else if q = b then Tb else T q
    have T1a : T1 a = Ta := by simp [T1]
    have T1b : T1 b = Tb := by simp [T1, b, a]
    have T1old : ∀ q < st.n, T1 q = T q := fun q hq => by
      simp [T1, a, b, show q ≠ st.n by omega, show q ≠ st.n + 1 by omega]
    let st1 : St Rol := ⟨st.n + 2, (a, role, b) :: st.moves, (b, to) :: (fr, a) :: st.eps⟩
    -- closure facts
    have mv : ∀ x z y, I.role role x z → Tb z y → Ta x y :=
      fun x z y h hb => ⟨x, z, fun _ h' => h', h, hb⟩
    have g1 : Good I st1 T1 := by
      obtain ⟨gm, ge, bm, be⟩ := hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm x z y hr ht
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [T1b] at ht; rw [T1a]; exact mv x z y hr ht
        · have := bm m hm
          rw [T1old _ this.1]; rw [T1old _ this.2] at ht; exact gm m hm x z y hr ht
      · intro e he x y ht
        simp only [st1, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · rw [T1b]; rw [T1old _ hto] at ht; exact ⟨x, fun _ h => h, ht⟩
        · rw [T1old _ hfr]; rw [T1a] at ht
          obtain ⟨z1, z2, hl, hr, z, ho, ht'⟩ := ht
          exact hc x z y (ho x (hl z2 hr)) ht'
        · have := be e he
          rw [T1old _ this.1]; rw [T1old _ this.2] at ht; exact ge e he x y ht
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨show st.n < st.n + 2 by omega, show st.n + 1 < st.n + 2 by omega⟩
        · have := bm m hm
          exact ⟨show m.1 < st.n + 2 by omega, show m.2.2 < st.n + 2 by omega⟩
      · intro e he
        simp only [st1, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact ⟨show st.n + 1 < st.n + 2 by omega, show to < st.n + 2 by omega⟩
        · exact ⟨show fr < st.n + 2 by omega, show st.n < st.n + 2 by omega⟩
        · have := be e he
          exact ⟨show e.1 < st.n + 2 by omega, show e.2 < st.n + 2 by omega⟩
    have e1 : Ext I st.n T st1 := ⟨T1, T1old, g1, show st.n ≤ st.n + 2 by omega⟩
    -- every later step keeps the labels of `a` and `b`
    let P : St Rol → Prop := fun st' => Ext I st1.n T1 st'
    have step : ∀ (r : Rol) (f t' : Nat) (st' : St Rol), P st' → f < st1.n → t' < st1.n →
        (∀ (T' : Nat → D → D → Prop), (∀ q < st1.n, T' q = T1 q) →
          ∀ x z y, I.role r x z → T' t' z y → T' f x y) →
        P (unfold R fuel (role :: stack) r f t' st') := by
      intro r f t' st' hp hf ht' hcon
      obtain ⟨T', hT', hg', hle⟩ := hp
      exact ext_trans I hT' hle
        (ih _ r f t' st' T' hg' (by omega) (by omega) (hcon T' hT'))
    have pa : ∀ (T' : Nat → D → D → Prop), (∀ q < st1.n, T' q = T1 q) → T' a = Ta :=
      fun T' h => (h a (show st.n < st.n + 2 by omega)).trans T1a
    have pb : ∀ (T' : Nat → D → D → Prop), (∀ q < st1.n, T' q = T1 q) → T' b = Tb :=
      fun T' h => (h b (show st.n + 1 < st.n + 2 by omega)).trans T1b
    have ha1 : a < st1.n := show st.n < st.n + 2 by omega
    have hb1 : b < st1.n := show st.n + 1 < st.n + 2 by omega
    by_cases hst : role ∈ stack
    · simp only [unfold, hst, if_true]; exact e1
    simp only [unfold, hst, if_false]
    -- sub-roles
    have p2 : P ((R.subs role).foldl (fun st v =>
        if R.nonSimple v then unfold R fuel (role :: stack) v a b st else st) st1) := by
      refine foldl_inv P _ _ _ ?_ ⟨T1, fun _ _ => rfl, g1, Nat.le_refl _⟩
      intro v hv st' hp
      split
      · refine step v a b st' hp ha1 hb1 ?_
        intro T' hT' x z y hr ht
        rw [pa T' hT']; rw [pb T' hT'] at ht
        exact mv x z y (h6 role v hv x z hr) ht
      · exact hp
    -- chains
    have p3 : P ((R.chains role).foldl (fun st p =>
        if p.1 = role ∧ p.2 = role then st
        else if p.1 = role then unfold R fuel (role :: stack) p.2 b b st
        else if p.2 = role then unfold R fuel (role :: stack) p.1 a a st
        else
          unfold R fuel (role :: stack) p.2 st.n b
            (unfold R fuel (role :: stack) p.1 a st.n ⟨st.n + 1, st.moves, st.eps⟩))
        ((R.subs role).foldl (fun st v =>
          if R.nonSimple v then unfold R fuel (role :: stack) v a b st else st) st1)) := by
      refine foldl_inv P _ _ _ ?_ p2
      rintro ⟨r, s⟩ hrs st' hp
      have h7' := h7 role r s hrs
      dsimp only
      split
      · exact hp
      split
      · -- `role ∘ s ⊑ role`: `s` loops at `b`
        rename_i hr
        subst hr
        refine step s b b st' hp hb1 hb1 ?_
        intro T' hT' x z y hs ht
        rw [pb T' hT'] at ht ⊢
        obtain ⟨w, ho, ht⟩ := ht
        exact ⟨w, fun p hp' => ho p (h7' p x z hp' hs), ht⟩
      split
      · -- `r ∘ role ⊑ role`: `r` loops at `a`
        rename_i _ hs
        subst hs
        refine step r a a st' hp ha1 ha1 ?_
        intro T' hT' x z y hr ht
        rw [pa T' hT'] at ht ⊢
        obtain ⟨z1, z2, hl, hrz, hb⟩ := ht
        exact ⟨z1, z2, fun p hp' => h7' x z p hr (hl p hp'), hrz, hb⟩
      · -- `r` from `a` to a fresh `mid`, then `s` from `mid` to `b`
        obtain ⟨T', hT', hg', hle⟩ := hp
        let mid := st'.n
        let Tm : Nat → D → D → Prop := fun q => if q = mid then (fun x y => ∃ z, I.role s x z ∧ Tb z y) else T' q
        have Tmold : ∀ q < st'.n, Tm q = T' q := fun q hq => by simp [Tm, mid, show q ≠ st'.n by omega]
        let stm : St Rol := ⟨st'.n + 1, st'.moves, st'.eps⟩
        have gm : Good I stm Tm := by
          obtain ⟨gmv, gev, bmv, bev⟩ := hg'
          refine ⟨fun m hm x z y hr ht => ?_, fun e he x y ht => ?_, fun m hm => ?_, fun e he => ?_⟩
          · have := bmv m hm; rw [Tmold _ this.1]; rw [Tmold _ this.2] at ht; exact gmv m hm x z y hr ht
          · have := bev e he; rw [Tmold _ this.1]; rw [Tmold _ this.2] at ht; exact gev e he x y ht
          · have := bmv m hm; simp only [stm]; omega
          · have := bev e he; simp only [stm]; omega
        have hTm1 : ∀ q < st1.n, Tm q = T1 q := fun q hq => (Tmold q (by omega)).trans (hT' q hq)
        have hmid : Tm mid = fun x y => ∃ z, I.role s x z ∧ Tb z y := by simp [Tm]
        -- first operand
        obtain ⟨T2, hT2, hg2, hle2⟩ := ih (role :: stack) r a mid stm Tm gm (show st.n < st'.n + 1 by omega)
          (show st'.n < st'.n + 1 by omega) (by
            intro x z y hr ht
            rw [hmid] at ht
            rw [(hTm1 a ha1).trans T1a]
            obtain ⟨w, hs, hb⟩ := ht
            exact mv x w y (h7' x z w hr hs) hb)
        -- second operand
        have hle2' : st'.n + 1 ≤ (unfold R fuel (role :: stack) r a mid stm).n := hle2
        have hT21 : ∀ q < st1.n, T2 q = T1 q := fun q hq =>
          (hT2 q (show q < st'.n + 1 by omega)).trans (hTm1 q hq)
        obtain ⟨T3, hT3, hg3, hle3⟩ := ih (role :: stack) s mid b _ T2 hg2
          (show st'.n < _ by omega) (show st.n + 1 < _ by omega) (by
            intro x z y hs ht
            rw [(hT2 mid (show st'.n < st'.n + 1 by omega)).trans hmid]
            rw [pb T2 hT21] at ht
            exact ⟨z, hs, ht⟩)
        exact ⟨T3, fun q hq => (hT3 q (by omega)).trans (hT21 q hq), hg3,
          Nat.le_trans (show st1.n ≤ _ by omega) hle3⟩
    -- transitivity
    obtain ⟨T', hT', hg', hle⟩ := p3
    refine ext_trans I T1old (show st.n ≤ st.n + 2 by omega) ?_
    split
    · rename_i htrans
      have h77 := htr role htrans
      obtain ⟨gm, ge, bm, be⟩ := hg'
      refine ⟨T', hT', ⟨gm, ?_, bm, ?_⟩, hle⟩
      · intro e he x y ht
        rcases List.mem_cons.mp he with rfl | he
        · dsimp only at ht ⊢
          rw [pb T' hT']; rw [pa T' hT'] at ht
          obtain ⟨z1, z2, hl, hr, w, ho, ht⟩ := ht
          exact ⟨w, fun p hp => ho p (h77 p x z2 hp (hl z2 hr)), ht⟩
        · exact ge e he x y ht
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨Nat.lt_of_lt_of_le hb1 hle, Nat.lt_of_lt_of_le ha1 hle⟩
        · exact be e he
    · exact ⟨T', hT', hg', hle⟩

/-- Every run of a closed labelling into a state labelled with the identity
lies in the label of its start. -/
theorem run_label {st : St Rol} {T : Nat → D → D → Prop} (hg : Good I st T) {f : Nat}
    {q : Nat} {x y : D} (h : Run ⟨st.moves, st.eps, 0, 1⟩ I.role q x f y) :
    (∀ x, T f x x) → T q x y := by
  induction h with
  | nil q x => exact fun hf => hf x
  | eps he _ ih => exact fun hf => hg.2.1 _ he _ _ (ih hf)
  | move hm hr _ ih => exact fun hf => hg.1 _ hm _ _ _ hr (ih hf)

end Sound

/-- **Rust's unfolding is sound.** If the role tables are sound for `O`, every
run of the automaton for `t` from the start to the final state is a `t`-edge
in every model of `O`, for every fuel and consumer. -/
theorem unfold_runSound' {O : Ontology Con Rol} {R : RoleTables Rol} (hR : TablesSound R O)
    (fuel : Nat) (t : Rol) (c : Con) (ds : List Con) :
    RunSound O ⟨roleNFA R fuel t, t, c, ds⟩ := by
  intro D top bot I hI x y hrun
  let T0 : Nat → D → D → Prop := fun q => if q = 0 then I.role t else if q = 1 then Eq else fun _ _ => False
  have hg0 : Good I (⟨2, [], []⟩ : St Rol) T0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨T, hT, hg, _⟩ := unfold_ext I hI hR fuel [] t 0 1 ⟨2, [], []⟩ T0 hg0
    (show 0 < 2 by decide) (show 1 < 2 by decide)
    (by intro x z y hr hz; simp only [T0, if_true, show (1 : Nat) ≠ 0 by decide, if_false] at hz ⊢
        subst hz; exact hr)
  have h0 : T 0 = I.role t := (hT 0 (show 0 < 2 by decide)).trans (by simp [T0])
  have h1 : T 1 = Eq := (hT 1 (show 1 < 2 by decide)).trans (by simp [T0])
  have := run_label I hg (q := 0) (f := 1) hrun (fun x => h1 ▸ rfl)
  rw [h0] at this
  exact this

/-- **Rust's unfolding is sound**, for tables read off `O` literally. -/
theorem unfold_runSound {O : Ontology Con Rol} {R : RoleTables Rol} (hR : TablesOf R O)
    (fuel : Nat) (t : Rol) (c : Con) (ds : List Con) :
    RunSound O ⟨roleNFA R fuel t, t, c, ds⟩ :=
  unfold_runSound' (tablesSound_of_tablesOf hR) fuel t c ds

#print axioms unfold_runSound'
#print axioms unfold_runSound

end ContextCalculus.ELRoleAutomaton
