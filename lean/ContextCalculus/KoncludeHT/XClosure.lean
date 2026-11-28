import ContextCalculus.KoncludeHT.QOWL

/-!
# Closure construction for the full object language

`XC.xsubs tr c` lists the subconcepts of `c`, together with the
role-retargeted universals the transitivity rule can add.  `xcl T E` (both
signs of every such subconcept of TOP, of `E` and of the terminology
consequents) satisfies `XClosed` (`xcl_closed`).  With it the SHIQ decision
holds for every SHIQ TBox without further hypotheses than the syntactic
fragment conditions (`shiq_subsumption_owl`).
-/

namespace ContextCalculus.KoncludeHT

def XC.variants (tr : List Nat) : XC → List XC
  | .all _ d => tr.flatMap fun n => [.all ⟨n, false⟩ d, .all ⟨n, true⟩ d]
  | .some _ d => tr.flatMap fun n => [.some ⟨n, false⟩ d, .some ⟨n, true⟩ d]
  | _ => []

def XC.xsubs (tr : List Nat) : XC → List XC
  | .not c => .not c :: c.xsubs tr
  | .and c d => .and c d :: (c.xsubs tr ++ d.xsubs tr)
  | .or c d => .or c d :: (c.xsubs tr ++ d.xsubs tr)
  | .some r c => .some r c :: ((XC.some r c).variants tr ++ c.xsubs tr)
  | .all r c => .all r c :: ((XC.all r c).variants tr ++ c.xsubs tr)
  | .atLeast n r c => .atLeast n r c :: c.xsubs tr
  | .atMost n r c => .atMost n r c :: c.xsubs tr
  | .allw w c => .allw w c :: c.xsubs tr
  | c => [c]

theorem XC.mem_xsubs_self (tr : List Nat) (c : XC) : c ∈ c.xsubs tr := by
  cases c <;> simp [XC.xsubs]

theorem XC.variants_some {tr : List Nat} {r R : Role} {d e : XC}
    (h : e ∈ (XC.some R d).variants tr) : e ∈ (XC.some r d).variants tr := by
  simpa [XC.variants] using h

theorem XC.variants_all {tr : List Nat} {r R : Role} {d e : XC}
    (h : e ∈ (XC.all R d).variants tr) : e ∈ (XC.all r d).variants tr := by
  simpa [XC.variants] using h

theorem XC.mem_variants {tr : List Nat} {c e : XC} (h : e ∈ c.variants tr) :
    (∃ r R d, c = .some r d ∧ e = .some R d) ∨ (∃ r R d, c = .all r d ∧ e = .all R d) := by
  cases c <;> simp [XC.variants] at h
  · rename_i r d
    obtain ⟨n, _, rfl | rfl⟩ := h
    · exact Or.inl ⟨r, _, d, rfl, rfl⟩
    · exact Or.inl ⟨r, _, d, rfl, rfl⟩
  · rename_i r d
    obtain ⟨n, _, rfl | rfl⟩ := h
    · exact Or.inr ⟨r, _, d, rfl, rfl⟩
    · exact Or.inr ⟨r, _, d, rfl, rfl⟩

theorem XC.xsubs_trans (tr : List Nat) : ∀ {c d e : XC}, d ∈ c.xsubs tr → e ∈ d.xsubs tr →
    e ∈ c.xsubs tr := by
  intro c
  induction c with
  | not c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (ih h h')
  | and c₁ c₂ ih₁ ih₂ =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (Or.inl (ih₁ h h'))
      · exact Or.inr (Or.inr (ih₂ h h'))
  | or c₁ c₂ ih₁ ih₂ =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (Or.inl (ih₁ h h'))
      · exact Or.inr (Or.inr (ih₂ h h'))
  | some r c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [XC.xsubs] using h'
      · rcases XC.mem_variants h with ⟨_, R, d', h1, rfl⟩ | ⟨_, _, _, h1, _⟩
        · cases h1
          simp only [XC.xsubs, List.mem_cons, List.mem_append] at h'
          rcases h' with rfl | h' | h'
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inl (XC.variants_some h'))
          · exact Or.inr (Or.inr h')
        · cases h1
      · exact Or.inr (Or.inr (ih h h'))
  | all r c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons, List.mem_append] at h ⊢
      rcases h with rfl | h | h
      · simpa [XC.xsubs] using h'
      · rcases XC.mem_variants h with ⟨_, _, _, h1, _⟩ | ⟨_, R, d', h1, rfl⟩
        · cases h1
        · cases h1
          simp only [XC.xsubs, List.mem_cons, List.mem_append] at h'
          rcases h' with rfl | h' | h'
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inl (XC.variants_all h'))
          · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inr (ih h h'))
  | atLeast n r c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (ih h h')
  | atMost n r c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (ih h h')
  | allw w c ih =>
      intro d e h h'
      simp only [XC.xsubs, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · simpa [XC.xsubs] using h'
      · exact Or.inr (ih h h')
  | top => intro d e h h'; simp [XC.xsubs] at h; subst h; exact h'
  | bottom => intro d e h h'; simp [XC.xsubs] at h; subst h; exact h'
  | atom => intro d e h h'; simp [XC.xsubs] at h; subst h; exact h'
  | nom => intro d e h h'; simp [XC.xsubs] at h; subst h; exact h'
  | self => intro d e h h'; simp [XC.xsubs] at h; subst h; exact h'

def xsigned (l : List XC) : List XS := l.flatMap fun c => [⟨c, false⟩, ⟨c, true⟩]

theorem mem_xsigned {l : List XC} {s : XS} : s ∈ xsigned l ↔ s.c ∈ l := by
  rcases s with ⟨c, b⟩; cases b <;> simp [xsigned]

def xbase (T : XTerm) (E : List XC) : List XC :=
  .top :: E ++ T.rules.map (·.cons.c) ++ T.domains.map (·.cons.c)

def xcl (T : XTerm) (E : List XC) : List XS := xsigned ((xbase T E).flatMap (XC.xsubs T.trans))

theorem mem_xcl {T : XTerm} {E : List XC} {s : XS} :
    s ∈ xcl T E ↔ ∃ e ∈ xbase T E, s.c ∈ e.xsubs T.trans := by
  simp [xcl, mem_xsigned]

theorem xcl_of_sub {T : XTerm} {E : List XC} {s : XS} (hs : s ∈ xcl T E) {d : XC}
    (hd : d ∈ s.c.xsubs T.trans) (b : Bool) : (⟨d, b⟩ : XS) ∈ xcl T E := by
  obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
  exact mem_xcl.2 ⟨e, he, XC.xsubs_trans _ hse hd⟩

theorem xcl_base {T : XTerm} {E : List XC} {c : XC} (hc : c ∈ xbase T E) (b : Bool) :
    (⟨c, b⟩ : XS) ∈ xcl T E := mem_xcl.2 ⟨c, hc, XC.mem_xsubs_self _ c⟩

theorem xcl_closed (T : XTerm) (E : List XC) : XClosed T (xcl T E) where
  not := by
    intro s hs p hp
    rcases s with ⟨c, b⟩
    cases c <;> simp [XS.notPart] at hp
    subst hp; exact xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _
  and := by
    intro s hs p q hp
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [XS.andParts] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      exact ⟨xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _,
        xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _⟩
  or := by
    intro s hs p q hp
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [XS.orParts] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
      exact ⟨xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _,
        xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _⟩
  all := by
    intro s hs r f hf
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [XS.allFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;>
      exact xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _
  trans := by
    intro s hs S f hf R hR
    rcases s with ⟨c, b⟩
    cases c <;> cases b <;> simp [XS.allFiller] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;>
      simp only [XS.retarget] <;>
      exact xcl_of_sub hs (by
        simp only [XC.xsubs, XC.variants, List.mem_cons, List.mem_append, List.mem_flatMap]
        right; left; exact ⟨R.name, hR, by cases R; rename_i _ inv; cases inv <;> simp⟩) _
  rule := by
    intro ρ hρ
    exact xcl_base (by simp [xbase]; right; right; left; exact ⟨ρ, hρ, rfl⟩) _
  domain := by
    intro δ hδ
    exact xcl_base (by simp [xbase]; right; right; right; exact ⟨δ, hδ, rfl⟩) _
  choose := by
    intro s hs n r c hp
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp [XS.atMostPart] at hp
    · rename_i m _ _
      cases m with
      | zero => simp at hp
      | succ m =>
          simp at hp; obtain ⟨rfl, rfl, rfl⟩ := hp
          exact ⟨xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _,
            xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hp
      exact ⟨xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _,
        xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _⟩
  gen := by
    intro s hs n r f hp
    unfold XS.genPart at hp
    split at hp
    · rename_i r' f' he
      cases hp
      rcases s with ⟨c, b⟩
      cases c <;> cases b <;> simp [XS.exFiller] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
        exact xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _
    · rcases s with ⟨c, b⟩
      cases c <;> cases b <;> simp [XS.atLeastPart] at hp <;> obtain ⟨rfl, rfl, rfl⟩ := hp <;>
        exact xcl_of_sub hs (by simp [XC.xsubs, XC.mem_xsubs_self]) _

end ContextCalculus.KoncludeHT

namespace ContextCalculus.KoncludeHT

/-- The SHIQ fragment condition on a TBox: no nominals, `Self` or automaton
concepts, and cardinality restrictions only on simple roles. -/
def XTBox.ShiqFrag (O : XTBox) : Prop :=
  O.chains = [] ∧ ∀ g ∈ O.gcis, ∀ d ∈ g.lhs.xsubs O.trans ++ g.rhs.xsubs O.trans,
    (⟨d, false⟩ : XS).Shiq ∧ ∀ n r c, (d = .atMost n r c ∨ d = .atLeast n r c) → Simple (xtop O) r

theorem shiq_frag_cl {O : XTBox} (hO : O.ShiqFrag) (a b : Nat) :
    let cl := xcl (xtop O) [.atom a, .atom b]
    (∀ s ∈ cl, s.Shiq) ∧
      ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple (xtop O) r := by
  intro cl
  have key : ∀ s ∈ cl, (⟨s.c, false⟩ : XS).Shiq ∧
      ∀ n r c, (s.c = .atMost n r c ∨ s.c = .atLeast n r c) → Simple (xtop O) r := by
    intro s hs
    obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
    simp only [xbase, xtop, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
      false_and, exists_false, or_false] at he
    rcases he with (rfl | rfl | rfl) | ⟨ρ, ⟨g, hg, rfl⟩, rfl⟩
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hse
      rcases hse with h | (h | h) | h
      · rw [h]; exact ⟨trivial, by intro n r c h; simp at h⟩
      · rw [h]; exact ⟨trivial, by intro n r c h; simp at h⟩
      · exact hO.2 g hg _ (List.mem_append_left _ h)
      · exact hO.2 g hg _ (List.mem_append_right _ h)
  refine ⟨fun s hs => ?_, fun s hs n r c hp => ?_⟩
  · have := (key s hs).1; simpa [XS.Shiq] using this
  · have k2 := (key s hs).2
    rcases s with ⟨c', b⟩
    cases c' <;> cases b <;> simp [XS.atMostPart] at hp
    · rename_i m _ _
      cases m with
      | zero => simp at hp
      | succ m => simp at hp; obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inr rfl)
    · obtain ⟨rfl, rfl, rfl⟩ := hp; exact k2 _ _ _ (Or.inl rfl)

/-- **Exact SHIQ subsumption for every SHIQ TBox, against OWL semantics.**
The SHIQ search (any strategy, merging and pruning, pairwise blocking) on
`A ⊓ ¬B` over the TOP encoding of `O` terminates, and closes exactly when
`A ⊑ B` is entailed under the OWL 2 direct semantics. -/
theorem shiq_subsumption_owl {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) (a b : Nat) :
    QCloses (xtop O) (xcl (xtop O) [.atom a, .atom b])
        (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  obtain ⟨h1, h2⟩ := shiq_frag_cl hO a b
  exact owl_q_subsumption_exact hcn hrn hinm hO.1 (xcl_closed _ _) h1 h2
    (xcl_base (by simp [xbase]) _) (xcl_base (by simp [xbase]) _)

/-- **Termination of the SHIQ search for every TBox.** -/
theorem shiq_terminates (O : XTBox) (E : List XC) :
    WellFounded (fun S' S => QInv (xcl (xtop O) E) S ∧ QNext (xtop O) (xcl (xtop O) E) S S') :=
  qnext_wellFounded (xcl_closed _ _)

end ContextCalculus.KoncludeHT
