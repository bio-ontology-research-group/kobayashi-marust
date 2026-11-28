import ContextCalculus.KoncludeHT.QTab

/-!
# Role chains: tableaux with automaton states and their model

Completeness core for complex role inclusions (SROIQ RIAs).  A `CTab` is a
tableau as in `QTab.lean` whose labels may carry the automaton states of
Konclude's role automata, written `∀w.C` (`XC.allw`: `∀` along the role word
`w`), saturated under the automaton rules:

* `allToW` — `∀S.C` starts the automaton: `∀[S].C`;
* `allwNil` — an accepting state: `∀[].C` gives `C`;
* `allwStep` — read an edge: `∀(R·w).C` and an `R`-edge give `∀w.C`;
* `allwSub` — `ε`-transition for the role hierarchy: `R' ⊑ R`;
* `allwTrans` — the loop of a transitive `R`: `∀(R·w).C` stays over `R`-edges;
* `allwChain` — expand a chain `R₁…Rₙ ⊑ S` with `S ⊑ R`: `∀(R₁…Rₙ·w).C`,
  and `∀(R₁…Rₙ·R·w).C` when `R` is transitive.

The model interprets each role by the least relation that contains the
edges and is closed under the role hierarchy, transitivity and the chains
(`RC`); chains must be closed under inversion (`ChainsInv`), as the
automata of a regular RBox are.  `ctab_model`: every such tableau is a
model of the terminology *including its role chains*.  Cardinalities and
`¬∃R.Self` need roles that are simple in the presence of chains
(`SimpleC`), domain rules a role that no chain reaches.

The rules above are exactly what Konclude's `CCAQALL` propagation does when
the automaton states are read as the words still to be read.  Over a
*regular* RBox whose chains are not recursive (no `R ∘ S ⊑ R` or
`S ∘ R ⊑ R` other than transitivity) the set of such words is finite, so a
finished finite tableau can exist; for recursive chains the word states are
infinite and the automaton loops of Konclude are needed (not modelled).
-/

namespace ContextCalculus.KoncludeHT

/-- Simple in the presence of chains: no transitive and no chain sub-role. -/
def SimpleC (T : XTerm) (r : Role) : Prop :=
  Simple T r ∧ ∀ ch ∈ T.chains, ¬ SubRole T.rias ch.sup r

/-- The inverse chain. -/
def Chain.inv (ch : Chain) : Chain := ⟨ch.word.reverse.map Role.inverse, ch.sup.inverse⟩

/-- The chains are closed under inversion. -/
def XTerm.ChainsInv (T : XTerm) : Prop := ∀ ch ∈ T.chains, ch.inv ∈ T.chains

structure CTab (T : XTerm) (D : Type) where
  L : D → Finset XS
  E : D → Role → D → Prop
  ind : Nat → D
  symm : ∀ p r q, E p r q → E q r.inverse p
  mono : ∀ p r s q, SubRole T.rias r s → E p r q → E p s q
  noNegW : ∀ p w c, (⟨.allw w c, true⟩ : XS) ∉ L p
  nomPos : ∀ p i, (⟨.nom i, false⟩ : XS) ∈ L p → p = ind i
  nomNeg : ∀ p i, (⟨.nom i, true⟩ : XS) ∈ L p → p ≠ ind i
  selfPos : ∀ p r, (⟨.self r, false⟩ : XS) ∈ L p → E p r p
  selfNeg : ∀ p r, (⟨.self r, true⟩ : XS) ∈ L p → SimpleC T r ∧ ¬ E p r p
  clash : ∀ p, (∀ c, ¬ ((⟨c, false⟩ : XS) ∈ L p ∧ (⟨c, true⟩ : XS) ∈ L p)) ∧
    (⟨.bottom, false⟩ : XS) ∉ L p ∧ (⟨.top, true⟩ : XS) ∉ L p ∧
    ∀ r c, (⟨.atLeast 0 r c, true⟩ : XS) ∉ L p
  not : ∀ p, ∀ s ∈ L p, ∀ t, s.notPart = some t → t ∈ L p
  and : ∀ p, ∀ s ∈ L p, ∀ t u, s.andParts = some (t, u) → t ∈ L p ∧ u ∈ L p
  or : ∀ p, ∀ s ∈ L p, ∀ t u, s.orParts = some (t, u) → t ∈ L p ∨ u ∈ L p
  rule : ∀ p, ∀ ρ ∈ T.rules, ρ.PosTrig → (∀ t ∈ ρ.trig, t ∈ L p) → ρ.cons ∈ L p
  domain : ∀ p, ∀ δ ∈ T.domains, ∀ q, E p δ.role q → δ.cons ∈ L p
  ex : ∀ p, ∀ s ∈ L p, ∀ r f, s.exFiller = some (r, f) → ∃ q, E p r q ∧ f ∈ L q
  atLeast : ∀ p, ∀ s ∈ L p, ∀ n r f, s.atLeastPart = some (n, r, f) →
    ∃ l : List D, l.Nodup ∧ l.length = n ∧ ∀ q ∈ l, E p r q ∧ f ∈ L q
  atMost : ∀ p, ∀ s ∈ L p, ∀ n r c, s.atMostPart = some (n, r, c) → SimpleC T r ∧
    ∀ l : List D, l.Nodup → (∀ q ∈ l, E p r q ∧ (⟨c, true⟩ : XS) ∉ L q) → l.length ≤ n
  allToW : ∀ p, ∀ s ∈ L p, ∀ S f, s.allFiller = some (S, f) →
    (⟨.allw [S] f.toC, false⟩ : XS) ∈ L p
  allwNil : ∀ p c, (⟨.allw [] c, false⟩ : XS) ∈ L p → (⟨c, false⟩ : XS) ∈ L p
  allwStep : ∀ p r w c q, (⟨.allw (r :: w) c, false⟩ : XS) ∈ L p → E p r q →
    (⟨.allw w c, false⟩ : XS) ∈ L q
  allwSub : ∀ p r w c r', (⟨.allw (r :: w) c, false⟩ : XS) ∈ L p → SubRole T.rias r' r →
    (⟨.allw (r' :: w) c, false⟩ : XS) ∈ L p
  allwTrans : ∀ p r w c q, (⟨.allw (r :: w) c, false⟩ : XS) ∈ L p → r.name ∈ T.trans →
    E p r q → (⟨.allw (r :: w) c, false⟩ : XS) ∈ L q
  allwChain : ∀ p r w c, (⟨.allw (r :: w) c, false⟩ : XS) ∈ L p → ∀ ch ∈ T.chains,
    SubRole T.rias ch.sup r → (⟨.allw (ch.word ++ w) c, false⟩ : XS) ∈ L p ∧
      (r.name ∈ T.trans → (⟨.allw (ch.word ++ r :: w) c, false⟩ : XS) ∈ L p)

/-- Paths along a role word in a role relation. -/
def WordR {D : Type} (X : Role → D → D → Prop) : List Role → D → D → Prop
  | [], p, q => p = q
  | r :: w, p, q => ∃ m, X r p m ∧ WordR X w m q

theorem WordR.mono {D : Type} {X Y : Role → D → D → Prop} (h : ∀ r p q, X r p q → Y r p q) :
    ∀ {w : List Role} {p q : D}, WordR X w p q → WordR Y w p q := by
  intro w
  induction w with
  | nil => intro p q h; exact h
  | cons r w ih => rintro p q ⟨m, h1, h2⟩; exact ⟨m, h _ _ _ h1, ih h2⟩

theorem WordR.append {D : Type} {X : Role → D → D → Prop} :
    ∀ {u v : List Role} {p q : D}, WordR X (u ++ v) p q ↔ ∃ m, WordR X u p m ∧ WordR X v m q := by
  intro u
  induction u with
  | nil => intro v p q; simp [WordR]
  | cons r u ih =>
      intro v p q
      simp only [List.cons_append, WordR]
      constructor
      · rintro ⟨m, h1, h2⟩
        obtain ⟨m', h3, h4⟩ := ih.1 h2
        exact ⟨m', ⟨m, h1, h3⟩, h4⟩
      · rintro ⟨m', ⟨m, h1, h3⟩, h4⟩
        exact ⟨m, h1, ih.2 ⟨m', h3, h4⟩⟩

namespace CTab

variable {T : XTerm} {D : Type} (U : CTab T D)

/-- Closure conditions of the role relation. -/
structure Closed (X : Role → D → D → Prop) : Prop where
  edge : ∀ p r q, U.E p r q → X r p q
  sub : ∀ r s p q, X r p q → SubRole T.rias r s → X s p q
  trans : ∀ r p q z, r.name ∈ T.trans → X r p q → X r q z → X r p z
  chain : ∀ ch ∈ T.chains, ∀ p q, WordR X ch.word p q → X ch.sup p q

/-- The least closed role relation. -/
def RC (r : Role) (p q : D) : Prop := ∀ X, U.Closed X → X r p q

theorem RC.induct {X : Role → D → D → Prop} (hX : U.Closed X) {r : Role} {p q : D}
    (h : U.RC r p q) : X r p q := h X hX

theorem rc_closed : U.Closed U.RC where
  edge p r q h X hX := hX.edge p r q h
  sub r s p q h hrs X hX := hX.sub r s p q (h X hX) hrs
  trans r p q z htr h1 h2 X hX := hX.trans r p q z htr (h1 X hX) (h2 X hX)
  chain ch hch p q hw X hX := hX.chain ch hch p q (WordR.mono (fun _ _ _ h => h X hX) hw)

theorem wordR_inv {X : Role → D → D → Prop} (hX : ∀ r p q, X r p q → U.RC r.inverse q p) :
    ∀ {w : List Role} {p q : D}, WordR X w p q → WordR U.RC (w.reverse.map Role.inverse) q p := by
  intro w
  induction w with
  | nil => intro p q h; exact h.symm
  | cons r w ih =>
      rintro p q ⟨m, h1, h2⟩
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact WordR.append.2 ⟨m, ih h2, ⟨p, hX _ _ _ h1, rfl⟩⟩

/-- The role relation is closed under inversion. -/
theorem rc_inv (hinv : T.ChainsInv) {r : Role} {p q : D} (h : U.RC r p q) :
    U.RC r.inverse q p := by
  have hc := U.rc_closed
  refine RC.induct U (X := fun r p q => U.RC r.inverse q p) ⟨?_, ?_, ?_, ?_⟩ h
  · intro p r q h; exact hc.edge _ _ _ (U.symm _ _ _ h)
  · intro r s p q h hrs; exact hc.sub _ _ _ _ h hrs.inverse
  · intro r p q z htr h1 h2; exact hc.trans _ _ _ _ (by simpa using htr) h2 h1
  · intro ch hch p q hw
    have := hc.chain _ (hinv ch hch) q p (U.wordR_inv (fun _ _ _ h => h) hw)
    simpa [Chain.inv] using this

/-! ## Automaton propagation along the role relation -/

def Psi (r : Role) (p q : D) : Prop :=
  ∀ s w c, SubRole T.rias r s → (⟨.allw (s :: w) c, false⟩ : XS) ∈ U.L p →
    (⟨.allw w c, false⟩ : XS) ∈ U.L q ∧
      (s.name ∈ T.trans → (⟨.allw (s :: w) c, false⟩ : XS) ∈ U.L q)

theorem psi_word : ∀ {u : List Role} {p q : D}, WordR U.Psi u p q → ∀ v c,
    (⟨.allw (u ++ v) c, false⟩ : XS) ∈ U.L p → (⟨.allw v c, false⟩ : XS) ∈ U.L q := by
  intro u
  induction u with
  | nil => intro p q h v c hp; subst h; simpa using hp
  | cons r u ih =>
      rintro p q ⟨m, h1, h2⟩ v c hp
      exact ih h2 v c (h1 r (u ++ v) c (.refl _) hp).1

theorem psi_closed : U.Closed U.Psi where
  edge p r q h s w c hrs hp :=
    ⟨U.allwStep p s w c q hp (U.mono _ _ _ _ hrs h),
      fun htr => U.allwTrans p s w c q hp htr (U.mono _ _ _ _ hrs h)⟩
  sub r r' p q h hrr' s w c hs hp := h s w c (hrr'.trans hs) hp
  trans r p q z htr h1 h2 s w c hrs hp := by
    refine ⟨?_, fun hstr => (h2 s w c hrs ((h1 s w c hrs hp).2 hstr)).2 hstr⟩
    have hr := U.allwSub p s w c r hp hrs
    exact (h2 r w c (.refl _) ((h1 r w c (.refl _) hr).2 htr)).1
  chain ch hch p q hw s w c hs hp := by
    obtain ⟨e1, e2⟩ := U.allwChain p s w c hp ch hch hs
    exact ⟨U.psi_word hw w c e1, fun htr => U.psi_word hw (s :: w) c (e2 htr)⟩

theorem allw_prop {w : List Role} {c : XC} {p q : D}
    (hp : (⟨.allw w c, false⟩ : XS) ∈ U.L p) (h : WordR U.RC w p q) :
    (⟨c, false⟩ : XS) ∈ U.L q := by
  apply U.allwNil
  have hw : WordR U.Psi w p q := WordR.mono (fun _ _ _ h => RC.induct U U.psi_closed h) h
  exact U.psi_word hw [] c (by simpa using hp)

/-- On a simple role the relation is the edge relation. -/
theorem rc_simple {r : Role} {p q : D} (h : U.RC r p q) (hs : SimpleC T r) : U.E p r q := by
  have key := RC.induct U (X := fun r p q => ∀ s, SubRole T.rias r s → SimpleC T s → U.E p s q)
    ⟨fun p r q h s hrs _ => U.mono _ _ _ _ hrs h,
     fun r r' p q h hrr' s hs hsc => h s (hrr'.trans hs) hsc,
     fun r p q z htr _ _ s hrs hsc => absurd hrs (hsc.1 r htr),
     fun ch hch p q _ s hs hsc => absurd hs (hsc.2 ch hch)⟩ h
  exact key r (.refl _) hs

theorem rc_domain (hdc : ∀ δ ∈ T.domains, ∀ ch ∈ T.chains, ¬ SubRole T.rias ch.sup δ.role)
    {r : Role} {p q : D} (h : U.RC r p q) :
    ∀ δ ∈ T.domains, SubRole T.rias r δ.role → δ.cons ∈ U.L p := by
  refine RC.induct U (X := fun r p q => ∀ δ ∈ T.domains, SubRole T.rias r δ.role → δ.cons ∈ U.L p)
    ⟨?_, ?_, ?_, ?_⟩ h
  · intro p r q h δ hδ hrs; exact U.domain p δ hδ q (U.mono _ _ _ _ hrs h)
  · intro r r' p q h hrr' δ hδ hs; exact h δ hδ (hrr'.trans hs)
  · intro r p q z _ h1 _ δ hδ hs; exact h1 δ hδ hs
  · intro ch hch p q _ δ hδ hs; exact absurd hs (hdc δ hδ ch hch)

/-! ## The model -/

def interp : XInterp D where
  atom a p := (⟨.atom a, false⟩ : XS) ∈ U.L p
  role n p q := U.RC ⟨n, false⟩ p q
  ind := U.ind

variable (hinv : T.ChainsInv)
include hinv

theorem interp_rel (r : Role) (p q : D) : U.interp.rel r p q ↔ U.RC r p q := by
  rcases r with ⟨n, b⟩
  cases b
  · simp [XInterp.rel, XInterp.toInterp, Interp.rel, interp]
  · simp only [XInterp.rel, XInterp.toInterp, Interp.rel, interp, if_true]
    constructor
    · intro h; simpa [Role.inverse] using U.rc_inv hinv h
    · intro h; simpa [Role.inverse] using U.rc_inv hinv h

theorem interp_word : ∀ (w : List Role) (p q : D), U.interp.wordRel w p q ↔ WordR U.RC w p q := by
  intro w
  induction w with
  | nil => intro p q; rfl
  | cons r w ih =>
      intro p q
      simp only [XInterp.wordRel, WordR, U.interp_rel hinv, ih]

/-- **Truth lemma for tableaux with role chains.** -/
theorem truth (c : XC) : ∀ p : D,
    ((⟨c, false⟩ : XS) ∈ U.L p → U.interp.sat c p) ∧
    ((⟨c, true⟩ : XS) ∈ U.L p → ¬ U.interp.sat c p) := by
  have bound : ∀ (p : D) {s : XS} (hs : s ∈ U.L p) {n : Nat} {r : Role} {c : XC}
      (hp : s.atMostPart = some (n, r, c))
      (ihc : ∀ q, (⟨c, true⟩ : XS) ∈ U.L q → ¬ U.interp.sat c q)
      (l : List D), l.Nodup → (∀ q ∈ l, U.interp.rel r p q ∧ U.interp.sat c q) →
        l.length ≤ n := by
    intro p s hs n r c hp ihc l hl hall
    obtain ⟨hsimp, hb⟩ := U.atMost p s hs n r c hp
    apply hb l hl
    intro q hq
    obtain ⟨hrel, hsat⟩ := hall q hq
    exact ⟨U.rc_simple ((U.interp_rel hinv r p q).1 hrel) hsimp, fun h => ihc q h hsat⟩
  induction c with
  | top => intro p; exact ⟨fun _ => trivial, fun h _ => (U.clash p).2.2.1 h⟩
  | bottom => intro p; exact ⟨fun h => (U.clash p).2.1 h, fun _ h => h⟩
  | atom a => intro p; exact ⟨fun h => h, fun h h' => (U.clash p).1 _ ⟨h', h⟩⟩
  | nom i => intro p; exact ⟨fun h => U.nomPos p i h, fun h => U.nomNeg p i h⟩
  | self r =>
      intro p
      constructor
      · intro h; exact (U.interp_rel hinv r p p).2 (U.rc_closed.edge _ _ _ (U.selfPos p r h))
      · intro h hs
        obtain ⟨hsimp, hne⟩ := U.selfNeg p r h
        exact hne (U.rc_simple ((U.interp_rel hinv r p p).1 hs) hsimp)
  | allw w c ih =>
      intro p
      refine ⟨fun h q hq => (ih q).1 (U.allw_prop h ((U.interp_word hinv w p q).1 hq)),
        fun h => absurd h (U.noNegW p w c)⟩
  | not c ih =>
      intro p
      constructor
      · intro h hs; exact (ih p).2 (U.not p _ h ⟨c, true⟩ rfl) hs
      · intro h hs; exact hs ((ih p).1 (U.not p _ h ⟨c, false⟩ rfl))
  | and c d ihc ihd =>
      intro p
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := U.and p _ h ⟨c, false⟩ ⟨d, false⟩ rfl
        exact ⟨(ihc p).1 h1, (ihd p).1 h2⟩
      · intro h hs
        rcases U.or p _ h ⟨c, true⟩ ⟨d, true⟩ rfl with h1 | h1
        · exact (ihc p).2 h1 hs.1
        · exact (ihd p).2 h1 hs.2
  | or c d ihc ihd =>
      intro p
      constructor
      · intro h
        rcases U.or p _ h ⟨c, false⟩ ⟨d, false⟩ rfl with h1 | h1
        · exact Or.inl ((ihc p).1 h1)
        · exact Or.inr ((ihd p).1 h1)
      · intro h hs
        obtain ⟨h1, h2⟩ := U.and p _ h ⟨c, true⟩ ⟨d, true⟩ rfl
        rcases hs with hs | hs
        · exact (ihc p).2 h1 hs
        · exact (ihd p).2 h2 hs
  | some r c ih =>
      intro p
      constructor
      · intro h
        obtain ⟨q, hq, hfq⟩ := U.ex p _ h r ⟨c, false⟩ rfl
        exact ⟨q, (U.interp_rel hinv r p q).2 (U.rc_closed.edge _ _ _ hq), (ih q).1 hfq⟩
      · rintro h ⟨q, hrel, hq⟩
        have hw := U.allToW p _ h r ⟨c, true⟩ rfl
        have := U.allw_prop hw (q := q) ⟨q, (U.interp_rel hinv r p q).1 hrel, rfl⟩
        exact (ih q).2 (U.not q _ this ⟨c, true⟩ (by simp [XS.toC, XS.notPart])) hq
  | all r c ih =>
      intro p
      constructor
      · intro h q hrel
        have hw := U.allToW p _ h r ⟨c, false⟩ rfl
        exact (ih q).1 (U.allw_prop hw (q := q) ⟨q, (U.interp_rel hinv r p q).1 hrel, rfl⟩)
      · intro h hall
        obtain ⟨q, hq, hfq⟩ := U.ex p _ h r ⟨c, true⟩ rfl
        exact (ih q).2 hfq (hall q ((U.interp_rel hinv r p q).2 (U.rc_closed.edge _ _ _ hq)))
  | atLeast n r c ih =>
      intro p
      constructor
      · intro h
        obtain ⟨l, hl, hll, hallq⟩ := U.atLeast p _ h n r ⟨c, false⟩ rfl
        exact ⟨l, hl, hll, fun q hq => ⟨(U.interp_rel hinv r p q).2
          (U.rc_closed.edge _ _ _ (hallq q hq).1), (ih q).1 (hallq q hq).2⟩⟩
      · intro h hs
        cases n with
        | zero => exact (U.clash p).2.2.2 r c h
        | succ m =>
            obtain ⟨l, hl, hll, hallq⟩ := hs
            have := bound p h (n := m) (r := r) (c := c) rfl (fun q => (ih q).2) l hl hallq
            omega
  | atMost n r c ih =>
      intro p
      constructor
      · intro h l hl hallq
        exact bound p h (n := n) (r := r) (c := c) rfl (fun q => (ih q).2) l hl hallq
      · intro h hs
        obtain ⟨l, hl, hll, hallq⟩ := U.atLeast p _ h (n + 1) r ⟨c, false⟩ rfl
        have := hs l hl (fun q hq => ⟨(U.interp_rel hinv r p q).2
          (U.rc_closed.edge _ _ _ (hallq q hq).1), (ih q).1 (hallq q hq).2⟩)
        omega

theorem truthS (p : D) {s : XS} (hs : s ∈ U.L p) : U.interp.satS s p := by
  rcases s with ⟨c, b⟩
  cases b
  · simpa using (U.truth hinv c p).1 hs
  · simpa using (U.truth hinv c p).2 hs

/-- The canonical model satisfies the terminology, role chains included. -/
theorem modelsPosTerm (hdc : ∀ δ ∈ T.domains, ∀ ch ∈ T.chains, ¬ SubRole T.rias ch.sup δ.role) :
    U.interp.modelsPosTerm T := by
  have hc := U.rc_closed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hpos p htrig
    apply U.truthS hinv p
    apply U.rule p ρ hρ hpos
    intro t ht
    obtain ⟨a, rfl⟩ := hpos t ht
    simpa [interp, XInterp.sat] using htrig _ ht
  · intro δ hδ p q hrel
    exact U.truthS hinv p (U.rc_domain hdc ((U.interp_rel hinv _ p q).1 hrel) δ hδ (.refl _))
  · intro a ha p q hrel
    rw [U.interp_rel hinv] at hrel ⊢
    exact hc.sub _ _ _ _ hrel (.step (.refl _) (Or.inl ha))
  · intro n hn x y z h1 h2
    exact hc.trans ⟨n, false⟩ x y z hn h1 h2
  · intro ch hch x y hw
    rw [U.interp_rel hinv]
    exact hc.chain ch hch x y ((U.interp_word hinv _ x y).1 hw)

end CTab

/-- **Model existence with role chains.**  Every tableau with automaton
states (chains closed under inversion; no chain below a domain role) has a
model of the source TBox — role chains included — satisfying every label;
named classes are read off the labels. -/
theorem ctab_model {T : XTerm} {D : Type} (U : CTab T D) {O : XTBox} (hinv : T.ChainsInv)
    (hdc : ∀ δ ∈ T.domains, ∀ ch ∈ T.chains, ¬ SubRole T.rias ch.sup δ.role)
    (hcomp : ∀ (D : Type) (I : XInterp D), I.modelsPosTerm T → I.modelsTBox O) :
    ∃ I : XInterp D, I.modelsTBox O ∧ (∀ p, ∀ s ∈ U.L p, I.satS s p) ∧
      ∀ a p, I.sat (.atom a) p ↔ (⟨.atom a, false⟩ : XS) ∈ U.L p :=
  ⟨U.interp, hcomp _ _ (U.modelsPosTerm hinv hdc), fun p _ hs => U.truthS hinv p hs,
    fun _ _ => Iff.rfl⟩

end ContextCalculus.KoncludeHT
