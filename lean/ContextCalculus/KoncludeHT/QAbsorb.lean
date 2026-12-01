import ContextCalculus.KoncludeHT.QKPSet

/-!
# SHIQ absorption and the known-subsumer shortcut

`xabsorb` is the absorption of `Absorption.lean` restated for the full object
language (`XC`, `XTBox`, `XTerm`): binary absorption of a conjunction of named
classes (`CCIMPLTRIG`, a single class being the `CCSUB` lazy unfolding),
domain absorption of `∃R.⊤ ⊑ C`, role absorption of `∃R.A ⊑ C` into
`A ⊑ ∀R⁻.C`, the TOP fallback `¬L ⊔ C`, and the negative unfolding
`¬A ⇒ ¬L` of every GCI with a named right side.  It is sound for every TBox
(`xabsorb_sound`) and its positively triggered rules axiomatise the TBox
(`xabsorb_complete`), so every SHIQ theorem proved for the TOP encoding also
holds for the absorbed terminology (`shiq_absorb_subsumption_owl`,
`qanswerT_exact` instantiated in `qanswerA_exact`).

The known-subsumer shortcut (`q_known_subsumer_sound`): a named class in the
root label after deterministic SHIQ steps only (one alternative each; merges
with a single alternative included) is an entailed subsumer.  The KP-set
answer with this shortcut (`QAnswerT`) is exact and total for every SHIQ TBox
under both encodings.
-/

namespace ContextCalculus.KoncludeHT

/-! ## Absorption -/

def xatomConj : XC → Option (List Nat)
  | .atom a => some [a]
  | .and c d =>
      match xatomConj c, xatomConj d with
      | some l, some m => some (l ++ m)
      | _, _ => none
  | _ => none

theorem xatomConj_sat {D : Type} (I : XInterp D) :
    ∀ {c : XC} {l : List Nat}, xatomConj c = some l →
      ∀ x, (I.sat c x ↔ ∀ a ∈ l, I.atom a x)
  | .atom a, l, h, x => by
      simp [xatomConj] at h; subst h; simp [XInterp.sat]
  | .and c d, l, h, x => by
      simp only [xatomConj] at h
      split at h
      · rename_i l₁ m₁ h₁ h₂
        cases h
        rw [XInterp.sat, xatomConj_sat I h₁ x, xatomConj_sat I h₂ x]
        simp only [List.mem_append]
        constructor
        · rintro ⟨h1, h2⟩ a (ha | ha)
          · exact h1 a ha
          · exact h2 a ha
        · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
      · cases h
  | .top, _, h, _ | .bottom, _, h, _ | .nom _, _, h, _ | .not _, _, h, _ | .or _ _, _, h, _
  | .some _ _, _, h, _ | .all _ _, _, h, _ | .atLeast _ _ _, _, h, _ | .atMost _ _ _, _, h, _
  | .self _, _, h, _ | .allw _ _, _, h, _ => by simp [xatomConj] at h

def xposA (a : Nat) : XS := ⟨.atom a, false⟩

def xprimary (g : XGCI) : XLRule ⊕ XDomainRule :=
  match xatomConj g.lhs with
  | some l => .inl ⟨l.map xposA, ⟨g.rhs, false⟩⟩
  | none =>
      match g.lhs with
      | .top => .inl ⟨[], ⟨g.rhs, false⟩⟩
      | .some r .top => .inr ⟨r, ⟨g.rhs, false⟩⟩
      | .some r (.atom a) => .inl ⟨[xposA a], ⟨.all r.inverse g.rhs, false⟩⟩
      | lhs => .inl ⟨[], ⟨.or (.not lhs) g.rhs, false⟩⟩

def xnegative (g : XGCI) : List XLRule :=
  match g.rhs with
  | .atom a => [⟨[⟨.atom a, true⟩], ⟨g.lhs, true⟩⟩]
  | _ => []

def xgciRules (g : XGCI) : List XLRule :=
  (match xprimary g with
    | .inl ρ => [ρ]
    | .inr _ => []) ++ xnegative g

def xgciDomains (g : XGCI) : List XDomainRule :=
  match xprimary g with
  | .inl _ => []
  | .inr δ => [δ]

/-- The absorbed terminology of a TBox of the full object language. -/
def xabsorb (O : XTBox) : XTerm where
  rules := O.gcis.flatMap xgciRules
  domains := O.gcis.flatMap xgciDomains
  rias := O.rias
  trans := O.trans
  chains := O.chains

section Faithful

variable {D : Type} (I : XInterp D)

theorem xprimary_cases (g : XGCI) :
    (∃ l, xatomConj g.lhs = some l ∧ xprimary g = .inl ⟨l.map xposA, ⟨g.rhs, false⟩⟩) ∨
    (g.lhs = .top ∧ xprimary g = .inl ⟨[], ⟨g.rhs, false⟩⟩) ∨
    (∃ r, g.lhs = .some r .top ∧ xprimary g = .inr ⟨r, ⟨g.rhs, false⟩⟩) ∨
    (∃ r a, g.lhs = .some r (.atom a) ∧
      xprimary g = .inl ⟨[xposA a], ⟨.all r.inverse g.rhs, false⟩⟩) ∨
    xprimary g = .inl ⟨[], ⟨.or (.not g.lhs) g.rhs, false⟩⟩ := by
  rcases g with ⟨lhs, rhs⟩
  rcases Option.eq_none_or_eq_some (xatomConj lhs) with hl | ⟨l, hl⟩
  case inr => exact Or.inl ⟨l, hl, by simp [xprimary, hl]⟩
  case inl =>
    right
    cases lhs with
    | top => exact Or.inl ⟨rfl, by simp [xprimary, hl]⟩
    | some r c =>
        cases c with
        | top => exact Or.inr (Or.inl ⟨r, rfl, by simp [xprimary, hl]⟩)
        | atom a => exact Or.inr (Or.inr (Or.inl ⟨r, a, rfl, by simp [xprimary, hl]⟩))
        | _ => exact Or.inr (Or.inr (Or.inr (by simp [xprimary, hl])))
    | _ => exact Or.inr (Or.inr (Or.inr (by simp [xprimary, hl])))

theorem xprimary_sound (g : XGCI) (hg : ∀ x, I.sat g.lhs x → I.sat g.rhs x) :
    (∀ ρ, xprimary g = .inl ρ → I.modelsRule ρ) ∧
    (∀ δ, xprimary g = .inr δ → I.modelsDomain δ) := by
  rcases xprimary_cases g with ⟨l, hl, hp⟩ | ⟨hl, hp⟩ | ⟨r, hl, hp⟩ | ⟨r, a, hl, hp⟩ | hp <;>
    rw [hp] <;> refine ⟨fun ρ h => ?_, fun δ h => ?_⟩ <;> cases h
  · intro x hx
    simp only [XInterp.satS_pos]
    apply hg
    rw [xatomConj_sat I hl x]
    intro a ha
    simpa [xposA] using hx (xposA a) (List.mem_map.2 ⟨a, ha, rfl⟩)
  · intro x _; simpa using hg x (by rw [hl]; trivial)
  · intro x y hxy
    simpa using hg x (by rw [hl]; exact ⟨y, hxy, trivial⟩)
  · intro x hx
    simp only [XInterp.satS_pos, XInterp.sat]
    intro y hy
    apply hg y
    rw [hl]
    refine ⟨x, (I.rel_inverse r x y).1 hy, ?_⟩
    simpa [xposA] using hx (xposA a) (by simp)
  · intro x _
    simp only [XInterp.satS_pos, XInterp.sat]
    by_cases h : I.sat g.lhs x
    · exact Or.inr (hg x h)
    · exact Or.inl h

theorem xprimary_complete (g : XGCI)
    (hr : ∀ ρ, xprimary g = .inl ρ → ρ.PosTrig → I.modelsRule ρ)
    (hd : ∀ δ, xprimary g = .inr δ → I.modelsDomain δ) :
    ∀ x, I.sat g.lhs x → I.sat g.rhs x := by
  intro x hx
  rcases xprimary_cases g with ⟨l, hl, hp⟩ | ⟨hl, hp⟩ | ⟨r, hl, hp⟩ | ⟨r, a, hl, hp⟩ | hp
  · have := hr _ hp (by intro t ht; obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht; exact ⟨a, rfl⟩)
    have h := this x (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      simpa [xposA] using (xatomConj_sat I hl x).1 hx a ha)
    simpa using h
  · simpa using hr _ hp (by simp [XLRule.PosTrig]) x (by simp)
  · rw [hl] at hx
    obtain ⟨y, hxy, _⟩ := hx
    simpa using hd _ hp x y hxy
  · rw [hl] at hx
    obtain ⟨y, hxy, hy⟩ := hx
    have := hr _ hp (by intro t ht; simp at ht; subst ht; exact ⟨a, rfl⟩) y
      (by intro t ht; simp at ht; subst ht; simpa [xposA] using hy)
    simp only [XInterp.satS_pos, XInterp.sat] at this
    exact this x ((I.rel_inverse r y x).2 hxy)
  · have := hr _ hp (by simp [XLRule.PosTrig]) x (by simp)
    simp only [XInterp.satS_pos, XInterp.sat] at this
    rcases this with h | h
    · exact absurd hx h
    · exact h

theorem xnegative_sound (g : XGCI) (hg : ∀ x, I.sat g.lhs x → I.sat g.rhs x) :
    ∀ ρ ∈ xnegative g, I.modelsRule ρ := by
  unfold xnegative
  split
  · rename_i a h
    intro ρ hρ
    simp at hρ; subst hρ
    intro x hx
    have hna := hx ⟨.atom a, true⟩ (by simp)
    simp only [XInterp.satS_neg] at hna
    simp only [XInterp.satS_neg]
    intro hl
    have := hg x hl
    rw [h] at this
    exact hna this
  · simp

end Faithful

/-- **Soundness of the SHIQ absorption** (every TBox of the object language). -/
theorem xabsorb_sound (O : XTBox) : XSound (xabsorb O) O := by
  intro D I hO
  refine ⟨?_, ?_, hO.2.1, hO.2.2.1, hO.2.2.2⟩
  · intro ρ hρ
    obtain ⟨g, hg, hρ⟩ := List.mem_flatMap.1 hρ
    have hgs := hO.1 g hg
    unfold xgciRules at hρ
    rcases List.mem_append.1 hρ with hρ | hρ
    · split at hρ
      · rename_i ρ' h
        simp at hρ; subst hρ
        exact (xprimary_sound I g hgs).1 _ h
      · simp at hρ
    · exact xnegative_sound I g hgs ρ hρ
  · intro δ hδ
    obtain ⟨g, hg, hδ⟩ := List.mem_flatMap.1 hδ
    unfold xgciDomains at hδ
    split at hδ
    · simp at hδ
    · rename_i δ' h
      simp at hδ; subst hδ
      exact (xprimary_sound I g (hO.1 g hg)).2 _ h

/-- **Completeness of the SHIQ absorption**: the positively triggered rules,
the domain rules and the RBox axiomatise the TBox. -/
theorem xabsorb_complete (O : XTBox) :
    ∀ (D : Type) (I : XInterp D), I.modelsPosTerm (xabsorb O) → I.modelsTBox O := by
  intro D I hT
  refine ⟨?_, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2⟩
  intro g hg
  apply xprimary_complete I g
  · intro ρ h hpos
    apply hT.1 ρ _ hpos
    refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
    unfold xgciRules
    rw [h]
    simp
  · intro δ h
    apply hT.2.1 δ
    refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
    unfold xgciDomains
    rw [h]
    simp

/-! ## SHIQ closure conditions for any encoding -/

/-- A concept whose subconcepts are all SHIQ, with cardinalities on simple
roles. -/
def ShiqGood (T : XTerm) (d : XC) : Prop :=
  (⟨d, false⟩ : XS).Shiq ∧ ∀ n r c, (d = .atMost n r c ∨ d = .atLeast n r c) → Simple T r

theorem shiq_cl_of {T : XTerm} {E : List XC}
    (hE : ∀ e ∈ E, ∀ d ∈ e.xsubs T.trans, ShiqGood T d)
    (hT : ∀ e ∈ T.rules.map (·.cons.c) ++ T.domains.map (·.cons.c),
      ∀ d ∈ e.xsubs T.trans, ShiqGood T d) :
    (∀ s ∈ xcl T E, s.Shiq) ∧
      ∀ s ∈ xcl T E, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r := by
  have key : ∀ s ∈ xcl T E, ShiqGood T s.c := by
    intro s hs
    obtain ⟨e, he, hse⟩ := mem_xcl.1 hs
    simp only [xbase, List.mem_cons, List.mem_append] at he
    rcases he with ((rfl | he) | he) | he
    · simp [XC.xsubs] at hse; rw [hse]; exact ⟨trivial, by intro n r c h; simp at h⟩
    · exact hE e he _ hse
    · exact hT e (List.mem_append_left _ he) _ hse
    · exact hT e (List.mem_append_right _ he) _ hse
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

theorem shiqGood_atoms {T : XTerm} (Q : List Nat) :
    ∀ e ∈ Q.map XC.atom, ∀ d ∈ e.xsubs T.trans, ShiqGood T d := by
  intro e he d hd
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
  simp [XC.xsubs] at hd; subst hd
  exact ⟨trivial, by intro n r c h; simp at h⟩

theorem ShiqFrag.good {O : XTBox} (hO : O.ShiqFrag) {g : XGCI} (hg : g ∈ O.gcis) :
    (∀ d ∈ g.lhs.xsubs O.trans, ShiqGood (xabsorb O) d) ∧
      ∀ d ∈ g.rhs.xsubs O.trans, ShiqGood (xabsorb O) d :=
  ⟨fun d hd => hO.2 g hg d (List.mem_append_left _ hd),
    fun d hd => hO.2 g hg d (List.mem_append_right _ hd)⟩

theorem shiqGood_triv {T : XTerm} {d : XC} (h : (⟨d, false⟩ : XS).Shiq)
    (h2 : ∀ n r c, ¬ d = .atMost n r c) (h3 : ∀ n r c, ¬ d = .atLeast n r c) : ShiqGood T d :=
  ⟨h, by intro n r c hc; rcases hc with hc | hc; exacts [absurd hc (h2 _ _ _), absurd hc (h3 _ _ _)]⟩

theorem xabsorb_good {O : XTBox} (hO : O.ShiqFrag) :
    ∀ e ∈ (xabsorb O).rules.map (·.cons.c) ++ (xabsorb O).domains.map (·.cons.c),
      ∀ d ∈ e.xsubs (xabsorb O).trans, ShiqGood (xabsorb O) d := by
  intro e he d hd
  change d ∈ e.xsubs O.trans at hd
  simp only [List.mem_append, List.mem_map] at he
  rcases he with ⟨ρ, hρ, rfl⟩ | ⟨δ, hδ, rfl⟩
  · obtain ⟨g, hg, hρ⟩ := List.mem_flatMap.1 hρ
    obtain ⟨hl, hr⟩ := ShiqFrag.good hO hg
    unfold xgciRules at hρ
    rcases List.mem_append.1 hρ with hρ | hρ
    · split at hρ
      · rename_i ρ' h
        simp at hρ; subst hρ
        rcases xprimary_cases g with ⟨l, _, hp⟩ | ⟨_, hp⟩ | ⟨r, _, hp⟩ | ⟨r, a, _, hp⟩ | hp <;>
          rw [hp] at h <;> cases h
        · exact hr d hd
        · exact hr d hd
        · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
          rcases hd with rfl | hd | hd
          · exact shiqGood_triv trivial (by simp) (by simp)
          · obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 hd
            simp at hn; rcases hn with rfl | rfl <;> exact shiqGood_triv trivial (by simp) (by simp)
          · exact hr d hd
        · simp only [XC.xsubs, List.mem_cons, List.mem_append] at hd
          rcases hd with rfl | (rfl | hd) | hd
          · exact shiqGood_triv trivial (by simp) (by simp)
          · exact shiqGood_triv trivial (by simp) (by simp)
          · exact hl d hd
          · exact hr d hd
      · simp at hρ
    · unfold xnegative at hρ
      split at hρ
      · simp at hρ; subst hρ; exact hl d hd
      · simp at hρ
  · obtain ⟨g, hg, hδ⟩ := List.mem_flatMap.1 hδ
    obtain ⟨-, hr⟩ := ShiqFrag.good hO hg
    unfold xgciDomains at hδ
    split at hδ
    · simp at hδ
    · rename_i δ' h
      simp at hδ; subst hδ
      rcases xprimary_cases g with ⟨l, _, hp⟩ | ⟨_, hp⟩ | ⟨r, _, hp⟩ | ⟨r, a, _, hp⟩ | hp <;>
        rw [hp] at h <;> cases h
      exact hr d hd

/-! ## The known-subsumer shortcut -/

/-- Deterministic SHIQ steps: every step has exactly one alternative. -/
def QDet (T : XTerm) (cl : List XS) : QS → QS → Prop :=
  Relation.ReflTransGen fun S S' => QStep T cl S [S']

theorem QDet.realizes {T : XTerm} {cl : List XS} {S S' : QS} (h : QDet T cl S S') (h0 : S.Inv0)
    {D : Type} (I : XInterp D) (hI : I.modelsTerm T) {f : QNode → D} (hR : S.Realizes I f) :
    S'.Inv0 ∧ ∃ f' : QNode → D, S'.Realizes I f' ∧ f' [] = f [] := by
  induction h with
  | refl => exact ⟨h0, f, hR, rfl⟩
  | tail _ hs ih =>
      obtain ⟨h0', f₁, hR₁, hr₁⟩ := ih
      obtain ⟨S₂, hS₂, f₂, hR₂, hr₂⟩ := hs.sound h0' I hI hR₁
      simp at hS₂; subst hS₂
      exact ⟨hs.inv0 h0' _ (by simp), f₂, hR₂, hr₂.trans hr₁⟩

/-- **Known subsumers are entailed.**  Every named class in the root label
after deterministic SHIQ steps from `{A}` is an entailed subsumer of `A`. -/
theorem q_known_subsumer_sound {T : XTerm} {O : XTBox} (hT : XSound T O) {cl : List XS}
    {a b : Nat} {S : QS} (h : QDet T cl (QS.init {⟨.atom a, false⟩}) S)
    (hb : (⟨.atom b, false⟩ : XS) ∈ S.label []) :
    ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.sat (.atom a) x → I.sat (.atom b) x := by
  intro D I hO x hx
  have hR : (QS.init {⟨.atom a, false⟩}).Realizes I (fun _ => x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv t ht
      simp [QS.init] at hv; subst hv
      simp [QS.init] at ht; subst ht; simpa using hx
    · intro u k hv; simp [QS.init] at hv
    · intro p hp; simp [QS.init] at hp
  obtain ⟨h0, f', hR', hroot⟩ := h.realizes (QS.Inv0.init _) I (hT D I hO) hR
  have := hR'.1 [] h0.root _ hb
  simpa [hroot] using this

/-! ## KP-set classification with the shortcut, for any sound and complete encoding -/

/-- The per-subject answer: unsatisfiable by a closed test, or a
deterministic prefix `S₁` (known subsumers), a completed clash-free state
`S` (possible subsumers) and a closed `A ⊓ ¬B` test for each published
possible subsumer that is not known. -/
def QAnswerT (T : XTerm) (cl : List XS) (Q : List Nat) (a : Nat) (unsat : Bool)
    (subs : Nat → Prop) : Prop :=
  (unsat = true ∧ QCloses T cl (QS.init {⟨.atom a, false⟩})) ∨
  (unsat = false ∧ ∃ S₁ S, QDet T cl (QS.init {⟨.atom a, false⟩}) S₁ ∧
      Relation.ReflTransGen (QNext T cl) (QS.init {⟨.atom a, false⟩}) S ∧
      QComplete T cl S ∧ ¬ S.Clash T.rias ∧ QAll T cl S ∧
      ∀ b ∈ Q, subs b ↔ ((⟨.atom b, false⟩ : XS) ∈ S₁.label [] ∨
        ((⟨.atom b, false⟩ : XS) ∈ S.label [] ∧
          QCloses T cl (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}))))

section Generic

variable {T : XTerm} {O : XTBox} {cl : List XS}

/-- **Exactness of the KP-set answer with known subsumers** (X semantics). -/
theorem qanswerT_exact (hT : XSound T O)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O)
    (hch : T.chains = []) (hcl : XClosed T cl) (hshiq : ∀ s ∈ cl, s.Shiq)
    (hsimple : ∀ s ∈ cl, ∀ n r c, s.atMostPart = some (n, r, c) → Simple T r)
    {Q : List Nat} (hQ : ∀ b ∈ Q, ∀ t, (⟨.atom b, t⟩ : XS) ∈ cl) {a : Nat} (ha : a ∈ Q)
    {u : Bool} {subs : Nat → Prop} (h : QAnswerT T cl Q a u subs) :
    (u = true ↔ ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, I.sat (.atom a) x) ∧
    (u = false → ∀ b ∈ Q, subs b ↔
      ∀ (D : Type) (I : XInterp D), I.modelsTBox O → ∀ x, I.sat (.atom a) x → I.sat (.atom b) x) := by
  have hL : ∀ s ∈ ({⟨.atom a, false⟩} : Finset XS), s ∈ cl := by
    intro s hs; simp at hs; subst hs; exact hQ a ha false
  have hunsat : QCloses T cl (QS.init {⟨.atom a, false⟩}) ↔
      ¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, I.sat (.atom a) x := by
    rw [q_closes_iff_unsat hT hcomp hch hcl hshiq hsimple hL]
    simp
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, S₁, S, hdet, hr, hc, hnc, hq, hsubs⟩
  · exact ⟨⟨fun _ => hunsat.1 hc, fun _ => rfl⟩, by simp⟩
  · obtain ⟨D, I, hOI, x, hx, hat⟩ := qmodel_of_complete hq hc hnc hshiq hsimple hch hcomp
    have hroot := (QReach.root_label hcl hr (QAll.init (T := T) hL)).1
    have hxa : I.sat (.atom a) x := by
      have := hx ⟨.atom a, false⟩ (hroot (by simp [QS.init])); simpa using this
    refine ⟨?_, fun _ b hb => ?_⟩
    · simp only [Bool.false_eq_true, false_iff, not_not]
      exact ⟨D, I, hOI, x, hxa⟩
    · have hex := q_subsumption_exact hT hcomp hch hcl hshiq hsimple (hQ a ha false) (hQ b hb true)
      rw [hsubs b hb]
      constructor
      · rintro (h1 | ⟨-, h2⟩)
        · exact q_known_subsumer_sound hT hdet h1
        · exact hex.1 h2
      · intro h
        exact Or.inr ⟨(hat b).1 (h D I hOI x hxa), hex.2 h⟩

/-- **Totality** of the answer with known subsumers. -/
theorem qanswerT_exists (hcl : XClosed T cl) {Q : List Nat} {a : Nat}
    (ha : (⟨.atom a, false⟩ : XS) ∈ cl) : ∃ u subs, QAnswerT T cl Q a u subs := by
  classical
  rcases q_decide hcl (QAll.init (T := T) (cl := cl) (L := {⟨.atom a, false⟩})
      (by intro s hs; simp at hs; subst hs; exact ha)) with h | ⟨S, hr, hc, hnc, hq⟩
  · exact ⟨true, fun _ => True, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, fun b => (⟨.atom b, false⟩ : XS) ∈ (QS.init {⟨.atom a, false⟩}).label [] ∨
      ((⟨.atom b, false⟩ : XS) ∈ S.label [] ∧
        QCloses T cl (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩})),
      Or.inr ⟨rfl, _, S, Relation.ReflTransGen.refl, hr, hc, hnc, hq, fun _ _ => Iff.rfl⟩⟩

end Generic

/-! ## Instantiation: the absorbed terminology, against OWL semantics -/

variable {cn rn inm : Nat → OWL.IRI}

abbrev acl (O : XTBox) (Q : List Nat) : List XS := xcl (xabsorb O) (Q.map .atom)

theorem acl_atom {O : XTBox} {Q : List Nat} {a : Nat} (ha : a ∈ Q) (b : Bool) :
    (⟨.atom a, b⟩ : XS) ∈ acl O Q := xcl_base (by simp [xbase, ha]) _

theorem shiq_frag_acl {O : XTBox} (hO : O.ShiqFrag) (Q : List Nat) :
    (∀ s ∈ acl O Q, s.Shiq) ∧
      ∀ s ∈ acl O Q, ∀ n r c, s.atMostPart = some (n, r, c) → Simple (xabsorb O) r :=
  shiq_cl_of (shiqGood_atoms Q) (xabsorb_good hO)

theorem x_unsat_iff_owl (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) (O : XTBox) (a : Nat) :
    (¬ ∃ (D : Type) (I : XInterp D), I.modelsTBox O ∧ ∃ x, I.sat (.atom a) x) ↔
      OWL.Unsatisfiable (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) := by
  constructor
  · intro h Dm Domain _ J hJ x hx
    exact h ⟨Domain, xofOWL (cn := cn) (rn := rn) (inm := inm) J, (xofOWL_models J hJ).1, x,
      by simpa [XInterp.sat, xofOWL] using hx⟩
  · rintro h ⟨D, I, hOI, x, hx⟩
    have hm := xtoOWL_model hcn hrn hinm I x hOI
    exact @h OWL.DatatypeMap.trivial D ⟨x⟩ _ hm x ⟨a, rfl, hx⟩

/-- **Exact SHIQ subsumption over the absorbed terminology, against OWL.** -/
theorem shiq_absorb_subsumption_owl (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox}
    (hO : O.ShiqFrag) (a b : Nat) :
    QCloses (xabsorb O) (acl O [a, b]) (QS.init {⟨.atom a, false⟩, ⟨.atom b, true⟩}) ↔
      OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  obtain ⟨h1, h2⟩ := shiq_frag_acl hO [a, b]
  rw [q_subsumption_exact (xabsorb_sound O) (xabsorb_complete O) (by simp [xabsorb, hO.1])
    (xcl_closed _ _) h1 h2 (acl_atom (by simp) _) (acl_atom (by simp) _)]
  exact x_entails_iff_owl hcn hrn hinm O a b

/-- **Termination of the SHIQ search over the absorbed terminology.** -/
theorem shiq_absorb_terminates (O : XTBox) (E : List XC) :
    WellFounded (fun S' S => QInv (xcl (xabsorb O) E) S ∧
      QNext (xabsorb O) (xcl (xabsorb O) E) S S') :=
  qnext_wellFounded (xcl_closed _ _)

/-- **KP-set classification with known subsumers over the absorbed
terminology: exact against OWL** for every SHIQ TBox. -/
theorem qanswerA_exact (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) {O : XTBox} (hO : O.ShiqFrag) {Q : List Nat} {a : Nat}
    (ha : a ∈ Q) {u : Bool} {subs : Nat → Prop} (h : QAnswerT (xabsorb O) (acl O Q) Q a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) := by
  obtain ⟨h1, h2⟩ := shiq_frag_acl hO Q
  have := qanswerT_exact (xabsorb_sound O) (xabsorb_complete O) (by simp [xabsorb, hO.1])
    (xcl_closed _ _) h1 h2 (fun b hb t => acl_atom hb t) ha h
  refine ⟨this.1.trans (x_unsat_iff_owl hcn hrn hinm O a), fun hu b hb => ?_⟩
  exact (this.2 hu b hb).trans (x_entails_iff_owl hcn hrn hinm O a b)

theorem qanswerA_exists (O : XTBox) {Q : List Nat} {a : Nat} (ha : a ∈ Q) :
    ∃ u subs, QAnswerT (xabsorb O) (acl O Q) Q a u subs :=
  qanswerT_exists (xcl_closed _ _) (acl_atom ha false)

/-- The same answer over the TOP encoding (`xtop`), with known subsumers. -/
theorem qanswerTop_exact (hcn : Function.Injective cn) (hrn : Function.Injective rn)
    (hinm : Function.Injective inm) {O : XTBox} (hO : O.ShiqFrag) {Q : List Nat} {a : Nat}
    (ha : a ∈ Q) {u : Bool} {subs : Nat → Prop} (h : QAnswerT (xtop O) (qcl O Q) Q a u subs) :
    (u = true ↔ OWL.Unsatisfiable (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a)) ∧
    (u = false → ∀ b ∈ Q, subs b ↔ OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b)) := by
  obtain ⟨h1, h2⟩ := shiq_frag_qcl hO Q
  have := qanswerT_exact (xtop_sound O) (xtop_complete O) (by simp [xtop, hO.1])
    (xcl_closed _ _) h1 h2 (fun b hb t => qcl_atom hb t) ha h
  refine ⟨this.1.trans (x_unsat_iff_owl hcn hrn hinm O a), fun hu b hb => ?_⟩
  exact (this.2 hu b hb).trans (x_entails_iff_owl hcn hrn hinm O a b)

/-- **Non-subsumption read-off under Konclude's optimized blocking, against
OWL**, for the absorbed terminology of any chain-free TBox. -/
theorem opt_nonsubsumption_owl {cn rn inm : Nat → OWL.IRI} (hcn : Function.Injective cn)
    (hrn : Function.Injective rn) (hinm : Function.Injective inm) {O : XTBox} (hO : O.chains = [])
    {G : QGraph} {cb : QNode → Prop} (hG : OFinal (xabsorb O) G cb) {a b : Nat}
    (ha : (⟨.atom a, false⟩ : XS) ∈ G.label []) (hb : (⟨.atom b, false⟩ : XS) ∉ G.label []) :
    ¬ OWL.EntailsSub (O.toOWL cn rn inm ⟨[], [], []⟩) (cn a) (cn b) := by
  obtain ⟨D, I, hI, x, hx, hat⟩ := opt_model hG (by simp [xabsorb, hO]) (xabsorb_complete O)
  intro h
  have := (x_entails_iff_owl hcn hrn hinm O a b).2 h D I hI x (by simpa using hx _ ha)
  exact hb ((hat b).1 this)

end ContextCalculus.KoncludeHT
